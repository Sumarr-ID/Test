// ==UserScript==
// @name         Super Chess - best move on any chess website (no AI)
// @namespace    https://github.com/hhhhhahajnzannzj/chess-helper
// @version      2.9.2
// @description  Reads the board of the page (any chess website), finds the move with Stockfish 19 or Patricia 5.1 (Aggressive) in your browser and draws the boxes and the arrow on the board. Traps and gambits, Human-Like (elo adapts to a higher-rated opponent), opponent prediction, block other squares, Auto move on any page with a free-text delay box (Human, 1s, 0.5s: Human plays with natural varying timing, faster on easy moves and bullet pace on a low clock; a number of seconds is exact), Turn sound, opening name, PC / Mobile layout, Smart Clock (risk), Danger check, Safe-Move mode, opening + top replies and premove hint. The engine search was upgraded (stronger narrow MultiPV search, deeper check of close moves, wider Best/Mid/Worst pass, more hash and think time). The helper window opens by itself.
// @author       Super Chess
// @license      GPL-3.0-or-later
// @match        *://*/*
// @run-at       document-start
// @grant        GM_xmlhttpRequest
// @grant        GM_getValue
// @grant        GM_setValue
// @grant        unsafeWindow
// @connect      cdn.jsdelivr.net
// @connect      unpkg.com
// @connect      raw.githubusercontent.com
// @connect      github.com
// @connect      lichess.org
// @connect      tablebase.lichess.ovh
// @downloadURL  https://raw.githubusercontent.com/hhhhhahajnzannzj/chess-helper/main/userscript/chess-helper.user.js
// @updateURL    https://raw.githubusercontent.com/hhhhhahajnzannzj/chess-helper/main/userscript/chess-helper.user.js
// ==/UserScript==

/*
 * Chess Helper for websites.
 *
 *  - It reads the pieces from the page itself (the web page's own board), so nothing is screenshotted and no AI is used. It works
 *    on chess.com and lichess.org and on other chess websites whose board is made of HTML/SVG pieces (not a canvas picture).
 *  - Stockfish 19 (lite, WebAssembly, one thread, the build Chess.com sponsors) and Patricia 5.1 (built for the browser from
 *    this project's repository) run IN YOUR BROWSER. They are downloaded once and kept in the browser.
 *  - On YOUR turn the blue boxes and the arrow show the move. With Auto move ON the helper also plays the suggested move on the
 *    board by itself, on any page that has a board (the switch is remembered on this browser). After your move it waits for your opponent.
 *  - It sends nothing about you anywhere. On a page without a chess board it does nothing.
 *
 * Use it at your own risk: the big chess sites forbid engine help and auto-play in games against other people, and can close the account.
 * Stockfish.js is GPL-3.0 (c) the Stockfish developers and Chess.com, LLC; Patricia is MIT (c) Adam Kulju.
 */
(function () {
    'use strict';

    // ====================================================================== pure logic (also tested with Node)
    // Board = array of 64 characters, index 0 = a8 ... 63 = h1 (row 0 = rank 8). Upper case = White, lower case = Black, '.' = empty.
    const FILES = 'abcdefgh';
    const START_BOARD = 'rnbqkbnrpppppppp................................PPPPPPPPRNBQKBNR'.split('');
    const PIECE_NAMES = {p: 'Pawn', n: 'Knight', b: 'Bishop', r: 'Rook', q: 'Queen', k: 'King'};

    const idx = (file, rank) => (7 - rank) * 8 + file;                 // file 0..7 (a..h), rank 0..7 (1..8)
    const fileOf = (i) => i % 8;
    const rankOf = (i) => 7 - Math.floor(i / 8);
    const sqName = (i) => FILES[fileOf(i)] + (rankOf(i) + 1);
    const sqFromName = (s) => idx(FILES.indexOf(s[0]), Number(s[1]) - 1);
    const colorOf = (ch) => (ch === '.' ? null : (ch === ch.toUpperCase() ? 'w' : 'b'));
    const other = (c) => (c === 'w' ? 'b' : 'w');
    const sameBoard = (a, b) => !!a && !!b && a.length === b.length && a.every((v, i) => v === b[i]);

    /** Is the king of this colour attacked? (used to find out whose turn it is, and to refuse impossible boards) */
    function kingAttacked(board, color) {
        const king = color === 'w' ? 'K' : 'k';
        const k = board.indexOf(king);
        if (k < 0) return false;
        const kf = fileOf(k), kr = rankOf(k);
        const enemy = (ch, set) => ch !== '.' && colorOf(ch) !== color && set.indexOf(ch.toLowerCase()) >= 0;
        // pawns: a White king is attacked by Black pawns above it (rank + 1), a Black king by White pawns below it
        const pr = color === 'w' ? kr + 1 : kr - 1;
        for (const df of [-1, 1]) {
            const f = kf + df;
            if (f >= 0 && f < 8 && pr >= 0 && pr < 8 && enemy(board[idx(f, pr)], 'p')) return true;
        }
        for (const [df, dr] of [[1, 2], [2, 1], [-1, 2], [-2, 1], [1, -2], [2, -1], [-1, -2], [-2, -1]]) {
            const f = kf + df, r = kr + dr;
            if (f >= 0 && f < 8 && r >= 0 && r < 8 && enemy(board[idx(f, r)], 'n')) return true;
        }
        for (let df = -1; df <= 1; df++) {
            for (let dr = -1; dr <= 1; dr++) {
                if (!df && !dr) continue;
                const f = kf + df, r = kr + dr;
                if (f >= 0 && f < 8 && r >= 0 && r < 8 && enemy(board[idx(f, r)], 'k')) return true;
            }
        }
        const rays = [[1, 0, 'rq'], [-1, 0, 'rq'], [0, 1, 'rq'], [0, -1, 'rq'], [1, 1, 'bq'], [1, -1, 'bq'], [-1, 1, 'bq'], [-1, -1, 'bq']];
        for (const [df, dr, set] of rays) {
            let f = kf + df, r = kr + dr;
            while (f >= 0 && f < 8 && r >= 0 && r < 8) {
                const ch = board[idx(f, r)];
                if (ch !== '.') {
                    if (enemy(ch, set)) return true;
                    break;
                }
                f += df;
                r += dr;
            }
        }
        return false;
    }

    /** The colour of the pieces that ARRIVED on a square between two boards (= the side that just moved), or null when unclear. */
    function moverOf(prev, cur) {
        let w = false, b = false;
        for (let i = 0; i < 64; i++) {
            if (cur[i] !== '.' && cur[i] !== prev[i]) {
                if (colorOf(cur[i]) === 'w') w = true;
                else b = true;
            }
        }
        return w === b ? null : (w ? 'w' : 'b');
    }

    /** The colour that just moved according to the highlighted last-move squares (exactly one of them holds a piece), or null. */
    function moverFromLast(board, last) {
        if (!last || last.length !== 2) return null;
        const occupied = last.filter((i) => board[i] !== '.');
        return occupied.length === 1 ? colorOf(board[occupied[0]]) : null;
    }

    function boardIsSane(board) {
        let wk = 0, bk = 0, n = 0;
        for (const ch of board) {
            if (ch === 'K') wk++;
            else if (ch === 'k') bk++;
            if (ch !== '.') n++;
        }
        if (wk !== 1 || bk !== 1 || n > 32) return false;
        for (let f = 0; f < 8; f++) {
            for (const r of [0, 7]) {
                const ch = board[idx(f, r)];
                if (ch === 'P' || ch === 'p') return false;
            }
        }
        return true;
    }

    /**
     * Follows the game from board to board: whose turn it is, which castlings are still possible, the en passant square.
     * (a page shows pieces only, so this is worked out from what was seen.)
     */
    class PositionTracker {
        constructor() {
            this.reset();
        }

        reset() {
            this.prev = null;
            this.turn = null;
            this.turnGuessed = false;
            this.lost = {K: false, Q: false, k: false, q: false};
            this.ep = '-';
        }

        /**
         * The FEN of a position that is predicted (after `uci` was played from `board`): the same castling and en-passant fields that
         * observe() will produce when the page really shows it. Nothing is changed.
         */
        predictFen(board, uci, turn) {
            const after = applyUci(board, uci);
            const need = {K: [60, 'K', 63, 'R'], Q: [60, 'K', 56, 'R'], k: [4, 'k', 7, 'r'], q: [4, 'k', 0, 'r']};
            let rights = '';
            for (const key of ['K', 'Q', 'k', 'q']) {
                const [ki, kc, ri, rc] = need[key];
                if (!this.lost[key] && after[ki] === kc && after[ri] === rc) rights += key;
            }
            let ep = '-';
            const mv = parseUci(uci);
            if (mv) {
                const pc = after[mv.to];
                if ((pc === 'P' || pc === 'p') && fileOf(mv.from) === fileOf(mv.to) && Math.abs(rankOf(mv.from) - rankOf(mv.to)) === 2) {
                    if ((pc === 'P') === (turn === 'b')) ep = sqName(idx(fileOf(mv.from), (rankOf(mv.from) + rankOf(mv.to)) / 2));
                }
            }
            return {fen: boardToFen(after, turn, rights, ep), board: after};
        }

        /**
         * @param board  the 64 characters
         * @param last   indexes of the squares the page highlights as the last move (may be empty)
         * @param bottom the colour at the bottom of the screen ('w' or 'b')
         * @returns {fen, turn, turnGuessed} or null when the board is impossible
         */
        observe(board, last, bottom) {
            if (!boardIsSane(board)) return null;
            const atStart = sameBoard(board, START_BOARD);
            if (atStart) {
                this.reset();
                this.turn = 'w';
            } else if (this.prev && !sameBoard(this.prev, board)) {
                let changed = 0, before = 0, after = 0;
                for (let i = 0; i < 64; i++) {
                    if (this.prev[i] !== board[i]) changed++;
                    if (this.prev[i] !== '.') before++;
                    if (board[i] !== '.') after++;
                }
                if (changed > 4 || after > before) {            // a jump in the move list, a take-back or another game: forget the old castling memory
                    this.lost = {K: false, Q: false, k: false, q: false};
                    this.ep = '-';
                }
                const mover = moverOf(this.prev, board);
                this.turn = mover ? other(mover) : null;
                this.turnGuessed = false;
            }
            // the page's own "last move" squares are the best clue: the piece that stands on one of them has just moved
            const hint = moverFromLast(board, last);
            if (hint) {
                this.turn = other(hint);
                this.turnGuessed = false;
            }
            if (!this.turn) {
                this.turn = bottom || 'w';                      // no clue at all: assume it is the turn of the side at the bottom
                this.turnGuessed = true;
            }
            if (kingAttacked(board, other(this.turn))) {        // the side that is NOT to move cannot be in check: the turn was wrong
                if (kingAttacked(board, this.turn)) return null;
                this.turn = other(this.turn);
                this.turnGuessed = true;
            }
            // castling rights: gone for good as soon as a king or a rook was seen away from its home square
            const need = {K: [60, 'K', 63, 'R'], Q: [60, 'K', 56, 'R'], k: [4, 'k', 7, 'r'], q: [4, 'k', 0, 'r']};
            let rights = '';
            for (const key of ['K', 'Q', 'k', 'q']) {
                const [ki, kc, ri, rc] = need[key];
                if (board[ki] !== kc || board[ri] !== rc) this.lost[key] = true;
                if (!this.lost[key]) rights += key;
            }
            // en passant: the last move was a pawn that went two squares
            this.ep = '-';
            if (last && last.length === 2) {
                for (const [a, b] of [[last[0], last[1]], [last[1], last[0]]]) {
                    const pc = board[b];
                    if ((pc === 'P' || pc === 'p') && fileOf(a) === fileOf(b) && Math.abs(rankOf(a) - rankOf(b)) === 2 && board[a] === '.') {
                        const mid = idx(fileOf(a), (rankOf(a) + rankOf(b)) / 2);
                        if ((pc === 'P') === (this.turn === 'b')) this.ep = sqName(mid);
                    }
                }
            }
            this.prev = board.slice();
            return {fen: boardToFen(board, this.turn, rights, this.ep), turn: this.turn, turnGuessed: this.turnGuessed};
        }
    }

    /**
     * The move (UCI) that turns `prev` into `cur`, or null when it was not exactly one move (a jump, a take-back, another game).
     */
    function inferMove(prev, cur) {
        const mover = moverOf(prev, cur);
        if (!mover) return null;
        const froms = [], tos = [];
        for (let i = 0; i < 64; i++) {
            if (prev[i] !== '.' && colorOf(prev[i]) === mover && prev[i] !== cur[i]) froms.push(i);
            if (cur[i] !== '.' && colorOf(cur[i]) === mover && cur[i] !== prev[i]) tos.push(i);
        }
        for (const f of froms) {
            for (const t of tos) {
                if (f === t) continue;
                const pc = prev[f];
                let promo = '';
                if ((pc === 'P' || pc === 'p') && (rankOf(t) === 7 || rankOf(t) === 0) && cur[t].toLowerCase() !== 'p') promo = cur[t].toLowerCase();
                const uci = sqName(f) + sqName(t) + promo;
                if (sameBoard(applyUci(prev, uci), cur)) return uci;
            }
        }
        return null;
    }

    const PIECE_POINTS = {p: 1, n: 3, b: 3, r: 5, q: 9, k: 0};
    /** Material of one colour in pawns (for the "brilliant" check of move classification). */
    function materialOf(board, color) {
        let m = 0;
        for (const c of board) if (c !== '.' && colorOf(c) === color) m += PIECE_POINTS[c.toLowerCase()] || 0;
        return m;
    }

    function boardToFen(board, turn, rights, ep) {
        const rows = [];
        for (let r = 0; r < 8; r++) {
            let s = '', empty = 0;
            for (let f = 0; f < 8; f++) {
                const ch = board[r * 8 + f];
                if (ch === '.') {
                    empty++;
                } else {
                    if (empty) s += empty;
                    empty = 0;
                    s += ch;
                }
            }
            if (empty) s += empty;
            rows.push(s);
        }
        return rows.join('/') + ' ' + turn + ' ' + (rights || '-') + ' ' + (ep || '-') + ' 0 1';
    }

    /** "e2e4" / "e7e8q" -> {from, to, promo} */
    function parseUci(m) {
        if (!m || m.length < 4 || m === '(none)' || m === '0000') return null;
        return {from: sqFromName(m.slice(0, 2)), to: sqFromName(m.slice(2, 4)), promo: m[4] || ''};
    }

    function describeMove(board, mv) {
        const pc = board[mv.from];
        const name = PIECE_NAMES[(pc || 'p').toLowerCase()] || 'Piece';
        const take = board[mv.to] !== '.' ? ' takes' : ' to';
        return 'Move the ' + name + ' ' + sqName(mv.from) + take + ' ' + sqName(mv.to) + (mv.promo ? ' (becomes ' + (PIECE_NAMES[mv.promo] || mv.promo) + ')' : '');
    }

    function evalText(cp, mate, turn) {
        if (mate !== null && mate !== undefined) {
            const m = Math.abs(mate);
            return (mate > 0 ? 'Checkmate in ' : 'You get mated in ') + m + (m === 1 ? ' move' : ' moves');
        }
        if (cp === null || cp === undefined) return '';
        const v = cp / 100;
        return 'Eval ' + (v >= 0 ? '+' : '') + v.toFixed(2) + ' for the side to move';
    }

    /** Parses one UCI "info" line: {cp, mate, pv[]} or null */
    function parseInfo(line) {
        if (line.indexOf('info ') !== 0 || line.indexOf(' score ') < 0) return null;
        const t = line.split(/\s+/);
        const out = {cp: null, mate: null, pv: [], multipv: 1};
        for (let i = 0; i < t.length; i++) {
            if (t[i] === 'multipv') out.multipv = Number(t[i + 1]);
            else if (t[i] === 'cp') out.cp = Number(t[i + 1]);
            else if (t[i] === 'mate') out.mate = Number(t[i + 1]);
            else if (t[i] === 'pv') {
                out.pv = t.slice(i + 1);
                break;
            }
        }
        return out;
    }

    /** A move on a board: returns the new board (castling and en passant are handled). Used to rate moves, never to play them. */
    function applyUci(board, uci) {
        const mv = parseUci(uci);
        if (!mv) return board.slice();
        const b = board.slice();
        const pc = b[mv.from];
        const isPawn = pc === 'P' || pc === 'p', isKing = pc === 'K' || pc === 'k';
        if (isPawn && fileOf(mv.from) !== fileOf(mv.to) && b[mv.to] === '.') b[idx(fileOf(mv.to), rankOf(mv.from))] = '.';      // en passant
        if (isKing && Math.abs(fileOf(mv.to) - fileOf(mv.from)) === 2) {                                                         // castling: the rook jumps too
            const rank = rankOf(mv.from), kingSide = fileOf(mv.to) > fileOf(mv.from);
            b[idx(kingSide ? 5 : 3, rank)] = b[idx(kingSide ? 7 : 0, rank)];
            b[idx(kingSide ? 7 : 0, rank)] = '.';
        }
        b[mv.to] = mv.promo ? (colorOf(pc) === 'w' ? mv.promo.toUpperCase() : mv.promo.toLowerCase()) : pc;
        b[mv.from] = '.';
        return b;
    }

    /** How "natural" a move looks to a person: captures, castling, promotions and checks are a little more likely (see HumanLike). */
    function naturalness(board, uci) {
        let p = 1.0;
        try {
            const mv = parseUci(uci);
            if (!mv) return p;
            const pc = board[mv.from];
            const isPawn = pc === 'P' || pc === 'p';
            if (board[mv.to] !== '.' || (isPawn && fileOf(mv.from) !== fileOf(mv.to))) p *= 1.35;
            if ((pc === 'K' || pc === 'k') && Math.abs(fileOf(mv.to) - fileOf(mv.from)) === 2) p *= 1.2;
            if (mv.promo) p *= 1.3;
            if (kingAttacked(applyUci(board, uci), other(colorOf(pc)))) p *= 1.25;
        } catch (e) { /* a damaged move: no preference */ }
        return p;
    }


    // ====================================================================== Human-Like and "Type your elo" (a port of the app's HumanLike / Strength)
    const Rng = {
        gauss(rnd) {
            let u = 0, v = 0;
            while (u === 0) u = rnd();
            while (v === 0) v = rnd();
            return Math.sqrt(-2.0 * Math.log(u)) * Math.cos(2.0 * Math.PI * v);
        }
    };
    const MATE_SCORE = 30000;
    const ACC = {TARGET: 77.5, LOW: 70, HIGH: 85, DEFAULT_ELO: 1500, ELO_MIN: 100, ELO_MAX: 3000, ELO_FULL: 2700};

    /** The score of an engine line in centipawns from the mover's view; a mate counts as +-(30000 - moves). */
    function lineScore(l) {
        if (l.mate !== null && l.mate !== undefined) return l.mate > 0 ? MATE_SCORE - l.mate : -MATE_SCORE + Math.abs(l.mate);
        return l.cp === null || l.cp === undefined ? 0 : l.cp;
    }

    /** Lichess win chance (0..100) of a score in centipawns. */
    function winPct(cp) {
        const c = Math.max(-1000, Math.min(1000, cp));
        return 50 + 50 * (2 / (1 + Math.exp(-0.00368208 * c)) - 1);
    }

    /** Lichess accuracy (0..100) of a move that lost this many points of win chance. */
    function moveAccuracy(winLoss) {
        const a = 103.1668 * Math.exp(-0.04354 * Math.max(0, winLoss)) - 3.1669;
        return Math.max(0, Math.min(100, a));
    }

    /**
     * How much a Human-Like slip may cost. The accuracy is only given away when the game is already clearly won: in an equal or a worse
     * position every move is played (almost) as well as it can be, so a piece is never thrown away. Win chances are in percent points.
     */
    function safeLimits(elo, bestWin, bestCp) {
        const k = elo <= 1000 ? 1.0 : elo >= 2400 ? 0.7 : 1.0 - 0.3 * (elo - 1000) / 1400;      // a stronger rating slips a little less
        let cap, floor;
        if (bestWin >= 85) { cap = 16; floor = 72; }
        else if (bestWin >= 75) { cap = 14; floor = 64; }
        else if (bestWin >= 60) { cap = 12; floor = 0; }
        else if (bestWin >= 45) { cap = 10; floor = 0; }
        else { cap = 4; floor = 0; }
        return {cap: Math.min(cap * k, 16), floor, cp: bestCp > 300 ? 260 : 160};          // never a blunder: a slip costs at most 16 win-chance points (a mistake, move accuracy about 48 %), and only in a position that can take it
    }

    function clampElo(e) {
        return Math.max(ACC.ELO_MIN, Math.min(ACC.ELO_MAX, e));
    }

    /**
     * The rating Human-Like plays like. When the opponent's rating (read from the page) is higher than mine, it plays just below
     * the opponent's (enemy 2500, me 2000 -> 2450); otherwise like my own rating. 0 = not known.
     */
    function humanEloFor(me, opp) {
        const m = Number(me) >= ACC.ELO_MIN ? clampElo(Number(me)) : 0;
        const o = Number(opp) >= ACC.ELO_MIN ? clampElo(Number(opp)) : 0;
        if (o > 0 && (m === 0 || o > m)) return clampElo(Math.max(m, o - 50));
        return m;
    }

    /** The rating the helper plays like: a rating picked by hand wins; otherwise (auto) the page's ratings, adapted to the opponent. */
    function effectiveElo(me, opp, ratingSetting) {
        if (ratingSetting && ratingSetting !== 'auto') {
            const n = parseInt(ratingSetting, 10);
            return Number.isFinite(n) && n >= ACC.ELO_MIN ? Math.min(n, ACC.ELO_MAX) : 0;
        }
        return humanEloFor(me, opp);
    }

    /** The noise (centipawns) the typed elo adds to every move's score. */
    function sigmaOf(elo) {
        if (elo >= ACC.ELO_FULL) return 0;
        return 12 + 380 * Math.exp(-(elo - 400) / 520.0);
    }

    function randomChance(elo) {
        if (elo >= 1000) return 0;
        return Math.max(0, (1000 - elo) / 600.0 * 0.30);
    }

    function lossCap(elo) {
        if (elo <= 600) return 75;
        if (elo >= 2600) return 24;
        const t = [[600, 75], [1000, 62], [1400, 48], [1800, 38], [2200, 30], [2600, 24]];
        for (let i = 1; i < t.length; i++) {
            if (elo <= t[i][0]) {
                const f = (elo - t[i - 1][0]) / (t[i][0] - t[i - 1][0]);
                return t[i - 1][1] + f * (t[i][1] - t[i - 1][1]);
            }
        }
        return 24;
    }

    function blurOf(elo) {
        return Math.max(0.5, sigmaOf(Math.min(elo, ACC.ELO_FULL)) / 22.0);
    }

    /** Remembers the accuracy of the moves chosen so far in this game. */
    class Meter {
        constructor() {
            this.reset();
        }

        reset() {
            this.sum = 0;
            this.n = 0;
            this.last = 100;
            this.target = ACC.LOW + 2 + Math.random() * 6;                            // every game has its own form (71..77 % aimed; what is reached is a little higher), so it does not always end at the same number
        }

        add(a) {
            this.sum += a;
            this.last = a;
            this.n++;
        }

        mean() {
            return this.n === 0 ? (this.target || ACC.TARGET) : this.sum / this.n;
        }
    }

    /**
     * "Type your elo" alone (Human-Like OFF): a noisy pick, the lower the elo the bigger the noise.
     * @param cands [{move, cp, mate}] best first
     * @returns index into cands
     */
    function strengthPick(cands, elo, rnd) {
        const n = cands.length;
        if (n <= 1 || elo >= ACC.ELO_FULL) return 0;
        const sc = cands.map(lineScore);
        if (sc[0] >= MATE_SCORE - 1) return 0;                          // a mate in one is always played
        const rc = randomChance(elo);
        if (rc > 0 && rnd() < rc) {
            const i = Math.floor(rnd() * n);
            if (sc[i] > -MATE_SCORE + 200) return i;
        }
        const sg = sigmaOf(elo), cap = elo < 1600 ? 1500 : 3000;
        let best = 0, bestV = -1e18;
        for (let i = 0; i < n; i++) {
            const s = Math.max(-cap, Math.min(cap, sc[i]));
            const v = s + Rng.gauss(rnd) * sg;
            if (v > bestV) {
                bestV = v;
                best = i;
            }
        }
        return best;
    }

    /** The expected accuracy when a move is picked with the weight prior * exp(-slip * beta) (a negative beta even prefers the bigger slips). */
    function expectedAcc(ok, seen, prior, acc, beta) {
        let s = 0, a = 0;
        for (let i = 0; i < ok.length; i++) {
            if (!ok[i]) continue;
            const w = prior[i] * Math.exp(-seen[i] * beta);
            s += w;
            a += w * acc[i];
        }
        return s <= 0 ? 100 : a / s;
    }

    /**
     * Human-Like: picks a move that a person of this elo could play, and keeps the accuracy of the whole game between 70 and 85 %.
     * @param board  the 64-character board (to know captures and checks)
     * @param cands  [{move, cp, mate}] best first (the engine's MultiPV lines)
     * @param elo    the typed elo (0 = none typed: the default profile is used)
     * @param meter  accuracy of this game so far (read only here)
     * @param boost  optional function(move) -> factor that makes a move more likely (Aggressive uses it)
     * @returns {index, accuracy}
     */
    function humanPick(board, cands, elo, meter, rnd, boost) {
        const n = cands.length;
        if (n <= 1) return {index: 0, accuracy: 100};
        const e = elo <= 0 ? ACC.DEFAULT_ELO : clampElo(elo);
        const sc = cands.map(lineScore);
        if (sc[0] >= MATE_SCORE - 1) return {index: 0, accuracy: 100};
        const best = winPct(sc[0]);
        const loss = [], acc = [], seen = [], prior = [], ok = [];
        const bl = Math.min(4, blurOf(e));                                    // the rating changes the slips a little, it does not make the play dumber
        const safe = safeLimits(e, best, sc[0]);
        if (meter.last < 62) safe.cap = Math.min(safe.cap, 2.5);                // after a slip the next move is near the best: slips are spread out, like a person's
        let okCount = 0;
        for (let i = 0; i < n; i++) {
            loss[i] = Math.max(0, best - winPct(sc[i]));
            acc[i] = moveAccuracy(loss[i]);
            // a slip is allowed only when it keeps the game: small win-chance loss, no real material loss, never a mate against us
            ok[i] = i === 0 || (loss[i] <= safe.cap && winPct(sc[i]) >= safe.floor && sc[0] - sc[i] <= safe.cp && sc[i] > -MATE_SCORE + 200);
            if (ok[i]) okCount++;
            seen[i] = Math.max(0, loss[i] + (i === 0 ? 0 : Rng.gauss(rnd) * bl));
            prior[i] = naturalness(board, cands[i].move) * (boost ? boost(cands[i].move) : 1);
        }
        if (okCount < 2) return {index: 0, accuracy: acc[0]};
        const gain = Math.min(8.0, 0.15 * meter.n);
        const tgt = meter.target || ACC.TARGET;
        let steer = tgt + gain * (tgt - meter.mean());                        // behind the target: play more accurately
        steer = Math.max(60, Math.min(99.5, steer));                         // only a short correction goes low: the target of the game itself is 74-81 %
        // find the weight that gives the wanted accuracy (the accuracy grows with beta)
        const BMIN = -0.8, BMAX = 4;
        let beta;
        if (steer >= expectedAcc(ok, seen, prior, acc, BMAX)) beta = BMAX;
        else if (steer <= expectedAcc(ok, seen, prior, acc, BMIN)) beta = BMIN;
        else {
            let lo = BMIN, hi = BMAX;
            for (let k = 0; k < 45; k++) {
                const mid = (lo + hi) / 2;
                if (expectedAcc(ok, seen, prior, acc, mid) < steer) lo = mid;
                else hi = mid;
            }
            beta = (lo + hi) / 2;
        }
        let total = 0;
        const w = [];
        for (let i = 0; i < n; i++) {
            w[i] = ok[i] ? prior[i] * Math.exp(-seen[i] * beta) : 0;
            total += w[i];
        }
        let pick = 0;
        if (total > 0) {
            let x = rnd() * total;
            for (let i = 0; i < n; i++) {
                x -= w[i];
                if (x <= 0 && w[i] > 0) {
                    pick = i;
                    break;
                }
            }
        }
        return {index: pick, accuracy: acc[pick]};
    }


    // ====================================================================== 2.7 features: pure helpers (also tested with Node)
    // 1) 7-piece Lichess tablebase: exact result as "TB win in N / TB draw / TB loss in N"
    const TB_URL = 'https://tablebase.lichess.ovh/standard';
    const TB_MAX_PIECES = 7;
    function pieceCount(board) {
        let n = 0;
        for (const ch of board || []) if (ch !== '.' && ch !== ' ') n++;
        return n;
    }
    /** Lichess tablebase JSON -> "TB win in N" / "TB loss in N" / "TB draw" (category is for the side to move). */
    function tablebaseText(json) {
        if (!json || !json.category) return '';
        const cat = String(json.category).toLowerCase();
        if (cat === 'draw' || cat === 'cursed-win' || cat === 'blessed-loss' || cat === 'unknown') return 'TB draw';
        const win = cat === 'win';
        if (!win && cat !== 'loss') return 'TB draw';
        const plies = Number.isFinite(Number(json.dtz)) ? Math.abs(Number(json.dtz)) : (Number.isFinite(Number(json.dtm)) ? Math.abs(Number(json.dtm)) : 0);
        const n = Math.max(1, Math.ceil(plies / 2));
        return win ? 'TB win in ' + n : 'TB loss in ' + n;
    }
    /** Asks the Lichess tablebase for a FEN (only 7 pieces or fewer). getText is injectable for tests. */
    async function tablebaseLookup(fen, getText) {
        if (pieceCount(boardFromFen(fen)) > TB_MAX_PIECES) return {text: '', json: null};
        const get = getText || ((url) => gmGet(url, 'text'));
        const raw = await get(TB_URL + '?fen=' + encodeURIComponent(fen));
        const json = typeof raw === 'string' ? JSON.parse(raw) : raw;
        return {text: tablebaseText(json), json};
    }
    /** A FEN's first field as a 64-square board (for the piece count and tests). */
    function boardFromFen(fen) {
        const b = [];
        for (const ch of String(fen || '').split(' ')[0]) {
            if (ch === '/') continue;
            if (/\d/.test(ch)) { for (let i = 0; i < +ch; i++) b.push('.'); }
            else b.push(ch);
        }
        return b;
    }

    // 2) Danger check: hanging piece, fork, pin or mate in 2 (red "Danger" tag)
    const PIECE_VALUE = {p: 1, n: 3, b: 3, r: 5, q: 9, k: 100};
    /** Does the piece on square `from` attack square `to` (ignoring legality/own king)? */
    function attacksSquare(board, from, to) {
        if (from === to || from < 0 || from > 63 || to < 0 || to > 63) return false;
        const pc = board[from];
        if (!pc || pc === '.') return false;
        const kind = pc.toLowerCase(), color = colorOf(pc);
        const ff = fileOf(from), fr = rankOf(from), tf = fileOf(to), tr = rankOf(to);
        const df = tf - ff, dr = tr - fr;
        if (kind === 'p') return tr === fr + (color === 'w' ? 1 : -1) && Math.abs(df) === 1;
        if (kind === 'n') return (Math.abs(df) === 1 && Math.abs(dr) === 2) || (Math.abs(df) === 2 && Math.abs(dr) === 1);
        if (kind === 'k') return Math.max(Math.abs(df), Math.abs(dr)) === 1;
        const slide = (sf, sr) => {
            let f = ff + sf, r = fr + sr;
            while (f >= 0 && f < 8 && r >= 0 && r < 8) {
                if (f === tf && r === tr) return true;
                if (board[idx(f, r)] !== '.') return false;
                f += sf;
                r += sr;
            }
            return false;
        };
        if ((kind === 'b' || kind === 'q') && Math.abs(df) === Math.abs(dr) && df !== 0) return slide(Math.sign(df), Math.sign(dr));
        if ((kind === 'r' || kind === 'q') && ((df === 0) !== (dr === 0))) return slide(Math.sign(df), Math.sign(dr));
        return false;
    }
    function attackersOf(board, sq, color) {
        const out = [];
        for (let i = 0; i < 64; i++) {
            const ch = board[i];
            if (ch !== '.' && colorOf(ch) === color && attacksSquare(board, i, sq)) out.push(i);
        }
        return out;
    }
    /** Is this piece pinned to its own king (taking it away would expose the king to check)? */
    function pinnedToKing(board, sq, color) {
        const pc = board[sq];
        if (!pc || pc === '.' || pc.toLowerCase() === 'k') return false;
        const b = board.slice();
        b[sq] = '.';
        return kingAttacked(b, color);
    }
    /**
     * Flags dangers for the side to move: a hanging piece, a fork, a pin, or mate in 2 (from the engine lines/mate when given).
     * @returns {danger, tags, text}
     */
    function dangerTags(board, turn, opts) {
        const o = opts || {};
        const opp = other(turn), tags = [];
        let worstHang = null;
        for (let i = 0; i < 64; i++) {
            const pc = board[i];
            if (!pc || pc === '.' || colorOf(pc) !== turn || pc.toLowerCase() === 'k') continue;
            const att = attackersOf(board, i, opp);
            if (!att.length) continue;
            const def = attackersOf(board, i, turn);
            const val = PIECE_VALUE[pc.toLowerCase()] || 0;
            const lowestAtt = Math.min(...att.map((a) => PIECE_VALUE[board[a].toLowerCase()] || 0));
            if ((!def.length || lowestAtt < val) && (!worstHang || val > worstHang.val)) worstHang = {sq: i, pc, val};
        }
        if (worstHang) tags.push('hanging ' + (PIECE_NAMES[worstHang.pc.toLowerCase()] || 'piece') + ' on ' + sqName(worstHang.sq));
        for (let i = 0; i < 64; i++) {
            const pc = board[i];
            if (!pc || pc === '.' || colorOf(pc) !== opp || pc.toLowerCase() === 'k') continue;
            const hits = [];
            for (let j = 0; j < 64; j++) {
                const q = board[j];
                if (!q || q === '.' || colorOf(q) !== turn || q.toLowerCase() === 'k') continue;
                if (attacksSquare(board, i, j)) hits.push({j, v: PIECE_VALUE[q.toLowerCase()] || 0});
            }
            if (hits.length >= 2 && hits.filter((h) => h.v >= 3).length >= 2) tags.push('fork: ' + sqName(i) + ' attacks ' + hits.map((h) => sqName(h.j)).join(', '));
        }
        for (let i = 0; i < 64; i++) {
            const pc = board[i];
            if (!pc || pc === '.' || colorOf(pc) !== turn || pc.toLowerCase() === 'k') continue;
            if (pinnedToKing(board, i, turn)) tags.push('pinned ' + (PIECE_NAMES[pc.toLowerCase()] || 'piece') + ' on ' + sqName(i));
        }
        let mateThreat = o.mate !== undefined && o.mate !== null ? o.mate : null;
        const lines = o.lines || [];
        if (mateThreat === null && lines.length) {
            const mates = lines.map((l) => l && l.mate).filter((m) => m !== null && m !== undefined);
            if (mates.length && mates.every((m) => m < 0 && Math.abs(m) <= 2)) mateThreat = -Math.max(...mates.map((m) => Math.abs(m)));
        }
        if (mateThreat !== null && mateThreat < 0 && Math.abs(mateThreat) <= 2) tags.push('mate in ' + Math.abs(mateThreat));
        return {danger: tags.length > 0, tags, text: tags.length ? 'Danger: ' + tags.slice(0, 3).join('; ') : ''};
    }

    // 3) Safe-Move mode: when ahead pick the lowest-risk move, never a trick/gambit
    function safePick(lines, bookCands, opts) {
        const o = opts || {};
        if (!lines || !lines.length) return null;
        const top = lineScore(lines[0]);
        const ahead = (lines[0].mate !== null && lines[0].mate !== undefined && lines[0].mate > 0) || top >= (o.minCp === undefined ? 150 : o.minCp);
        if (!ahead) return null;
        const book = new Set((bookCands || []).map((c) => c && c.move));
        const ok = lines.filter((l) => l && l.move && !book.has(l.move) && lineScore(l) >= top - 30);
        const pick = ok[0] || lines.find((l) => l && l.move && !book.has(l.move) && lineScore(l) > -MATE_SCORE + 200) || null;
        if (!pick) return null;
        return {move: pick.move, line: pick, cp: pick.cp, mate: pick.mate,
            note: 'Safe-Move: the lowest-risk move (you are ahead' + (pick.move === lines[0].move ? '' : ', not a trick') + ')'};
    }

    // 4) Opening name plus the top opponent replies
    /** Short notation of a move ("Nf3", "exd5", "O-O"): an approximation for display and tests. */
    function shortMove(board, uci) {
        const mv = parseUci(uci);
        if (!mv) return '';
        const pc = board[mv.from];
        if (!pc || pc === '.') return '';
        const kind = pc.toLowerCase();
        const cap = board[mv.to] !== '.' || (kind === 'p' && fileOf(mv.from) !== fileOf(mv.to));
        let t;
        if (kind === 'k' && Math.abs(fileOf(mv.to) - fileOf(mv.from)) === 2) t = fileOf(mv.to) > fileOf(mv.from) ? 'O-O' : 'O-O-O';
        else t = (kind === 'p' ? (cap ? FILES[fileOf(mv.from)] : '') : kind.toUpperCase()) + (cap ? 'x' : '') + sqName(mv.to) + (mv.promo ? '=' + mv.promo.toUpperCase() : '');
        if (kingAttacked(applyUci(board, uci), other(colorOf(pc)))) t += '+';
        return t;
    }
    function topReplies(board, lines, n) {
        const out = [];
        for (const l of (lines || [])) {
            if (out.length >= (n || 3)) break;
            if (!l || !l.move) continue;
            out.push(shortMove(board, l.move) || l.move);
        }
        return out;
    }
    function openingLineText(board, turn, lines, name) {
        const nm = name !== undefined ? name : (typeof gambits !== 'undefined' && gambits.openingName ? gambits.openingName(board, turn) : '');
        const reps = topReplies(board, lines, 2);
        const parts = [];
        if (nm) { const eco = openingEco(nm); parts.push('Opening: ' + nm + (eco ? ' (ECO ' + eco + ')' : '')); }
        if (reps.length) parts.push('Opponent top replies: ' + reps.join(', '));
        return parts.join(' · ');
    }

    // 5) Opponent profile: move speed and blunder rate this game -> traps or solid moves
    function opponentProfile(plies, times) {
        const list = (plies || []).filter((p) => p);
        const n = list.length;
        const bad = list.filter((p) => p.cls === 'blunder' || p.cls === 'mistake' || p.cls === 'miss' || (p.loss !== undefined && p.loss >= 10)).length;
        const rate = n ? Math.round(100 * bad / n) : 0;
        const ts = (times || []).filter((t) => Number.isFinite(t) && t >= 0);
        const avg = ts.length ? Math.round((ts.reduce((a, b) => a + b, 0) / ts.length) * 10) / 10 : null;
        const fast = avg !== null && avg <= 5;
        const style = (rate >= 20 || fast) ? 'traps' : 'solid';
        return {moves: n, blunders: bad, blunderRate: rate, avgMoveSec: avg, style,
            text: 'Opponent profile: ' + (avg === null ? 'speed not seen yet' : avg.toFixed(1) + ' s/move') + ' · blunder rate ' + rate + '% (' + bad + '/' + n + ') → ' + (style === 'traps' ? 'traps' : 'solid moves')};
    }

    // 6) Smart clock: more time on critical moves, instant under 10 s, anti-flag in bullet
    function smartClockMs(baseMs, timeLeft, opts) {
        const o = opts || {};
        const b = Math.max(40, Math.round(Number(baseMs) || 200));
        const tl = timeLeft === null || timeLeft === undefined ? null : Number(timeLeft);
        if (tl === null || !Number.isFinite(tl) || tl < 0) return b;
        if (tl < 10) return Math.max(30, Math.min(80, Math.floor(tl * 1000 / 6)));          // under 10 s: instant
        if (tl <= 60 || o.bullet) return Math.max(40, Math.min(b, Math.floor(tl * 1000 / 45) - 60));   // bullet: anti-flag
        if (o.critical) return Math.min(30000, Math.round(b * 1.8));                       // critical: more time
        if (o.easy) return Math.max(60, Math.round(b * 0.5));
        return b;
    }

    /**
     * Smart Clock for the Auto move delay: the less time is left on YOUR clock, the shorter the wait, like a premove.
     * 15 s or more: the delay you typed. Under 15 s: 40 % (0.5 s -> 0.2 s). Under 10 s: 20 % (0.1 s). 5 s or less: 4 % (0.02 s).
     * Unknown clock: the delay you typed. Never longer than the typed delay, never below 10 ms.
     */
    function smartDelayMs(baseMs, secLeft) {
        const b = Math.max(0, Number(baseMs) || 0);
        if (!b || secLeft === null || secLeft === undefined || !Number.isFinite(Number(secLeft)) || secLeft < 0) return b;
        const f = secLeft <= 5 ? 0.04 : secLeft < 10 ? 0.2 : secLeft < 15 ? 0.4 : 1;
        return f === 1 ? b : Math.max(10, Math.round(b * f));
    }

    /**
     * Brilliant Mode: the engine's best line that is a real Brilliant move. The same test as the game review: the move gives up material
     * (the mover is at least 2 pawns down after the opponent's answer in the engine's own line), costs at most 2 win-chance points against
     * the best move, still leaves a 50 %+ position, and the position was not already won (under 90 %). Returns {move, line, gave} or null.
     * @param lines [{move, cp, mate, pv}] best first (MultiPV)
     */
    function brilliantPick(board, turn, lines) {
        if (!lines || lines.length < 2) return null;
        const w0 = winPct(lineScore(lines[0]));
        if (w0 >= 90 || w0 < 40) return null;                                                // already won, or too bad for a sacrifice
        const opp = other(turn);
        let best = null;
        for (const l of lines) {
            if (l.mate !== null && l.mate !== undefined) continue;
            const w = winPct(lineScore(l));
            if (w < 50 || w0 - w > 2) continue;
            const pv = l.pv && l.pv.length >= 2 ? l.pv : null;
            if (!pv) continue;
            try {
                const b2 = applyUci(applyUci(board, pv[0]), pv[1]);
                const gave = (materialOf(board, turn) - materialOf(board, opp)) - (materialOf(b2, turn) - materialOf(b2, opp));
                if (gave >= 2 && (!best || gave > best.gave || (gave === best.gave && w > best.w))) best = {move: l.move || pv[0], line: l, gave, w};
            } catch (e) { /* a damaged line: skip it */ }
        }
        return best;
    }

    // 6b) Auto move delay: a free text box ("1s", "0.5s", "0.05s")
    /**
     * Parses the Auto move delay text: "1s" / "0.5s" / "0.05s" / "300ms" is an exact time in seconds (or milliseconds; a bare number
     * is seconds), "0"/blank/"off" is no delay. Returns {ms}, or null for text that is not a delay (the box then keeps the old value).
     */
    function parseAutoDelay(text) {
        const raw = String(text === null || text === undefined ? '' : text).trim().toLowerCase().replace(/,/g, '.');
        if (!raw || raw === '0' || raw === '0s' || raw === 'none' || raw === 'off' || raw === 'no') return {ms: 0};
        const m = /^(\d+(?:\.\d+)?)\s*(ms|msec|s|sec|secs|second|seconds)?$/.exec(raw);
        if (!m) return null;
        const v = parseFloat(m[1]);
        if (!Number.isFinite(v)) return null;
        const ms = (m[2] === 'ms' || m[2] === 'msec') ? v : v * 1000;
        return {ms: Math.max(0, Math.min(60000, Math.round(ms)))};
    }
    /** The text the Auto move delay box shows for a saved setting: "0.5s", "1s", "0.01s", "0s". */
    function autoDelayText(ms) {
        const sec = Math.max(0, Number(ms) || 0) / 1000;
        if (!sec) return '0s';
        return (Math.round(sec * 1000) / 1000) + 's';
    }
    /** The saved Auto move delay as {ms}. An old version stored only the milliseconds (a number). */
    function autoDelayModel() {
        const n = Number(settings.autoDelay);
        return {ms: Number.isFinite(n) && n > 0 ? Math.min(60000, Math.round(n)) : 0};
    }
    // 7) Live eval bar with a mate counter (always White's perspective; non-linear win% scaling; 100% only for forced mate)
    function evalBarModel(cp, mate, turn) {
        let whitePct = 50, label = '0.0';
        if (mate !== null && mate !== undefined) {
            const whiteMate = turn === 'w' ? mate : -mate;
            whitePct = whiteMate > 0 ? 100 : 0;
            label = (whiteMate > 0 ? 'M' : '-M') + Math.abs(whiteMate);
        } else if (cp !== null && cp !== undefined) {
            const whiteCp = turn === 'w' ? cp : -cp;
            whitePct = Math.max(2, Math.min(98, Math.round(winPct(whiteCp))));                 // non-linear; +10 pawns saturates below 100%, only mate reaches 100
            const pawns = whiteCp / 100;
            label = Math.abs(pawns) < 0.05 ? '0.0' : ((pawns > 0 ? '+' : '') + pawns.toFixed(1));
        }
        return {whitePct, blackPct: 100 - whitePct, label, mate: mate === null || mate === undefined ? null : mate};
    }

    // 8) Premove hint: same best reply for the opponent's top 2 moves
    function sameBestReply(answers) {
        return !!(answers && answers.length >= 2 && answers[0] && answers[0] === answers[1]);
    }
    function premoveHintText(replies, answerText) {
        if (!replies || replies.length < 2 || !answerText) return '';
        return 'Premove hint: ' + answerText + ' works against both ' + replies[0] + ' and ' + replies[1];
    }

    // Analysis game extras: plain-words coach notes and engine-line text (our own wording, no copied chess.com text)
    function coachNote(ply) {
        if (!ply) return '';
        const mv = ply.board && ply.move ? describeMove(ply.board, parseUci(ply.move)) : 'This move';
        const best = ply.best && ply.best !== ply.move && ply.board ? describeMove(ply.board, parseUci(ply.best)) : '';
        const hadMate = ply.hadMate !== null && ply.hadMate !== undefined && ply.hadMate > 0 ? ply.hadMate : null;
        const oppMate = ply.oppMate !== null && ply.oppMate !== undefined && ply.oppMate > 0 ? ply.oppMate : null;
        switch (ply.cls) {
            case 'brilliant': return 'A standout move. Replay the best reply to see why it works.' + (ply.sacrifice ? ' It gives up material, but the sacrifice works.' : '');
            case 'great': return 'You found a key move in a tricky position.';
            case 'tricky': return 'A tricky move: it leaves the opponent only one good reply.';
            case 'best': return 'You found the best move. ' + mv + ' was Stockfish\'s top choice.';
            case 'excellent': return 'Almost as strong as the engine\'s top choice.' + (best ? ' ' + best + ' does a little more.' : '');
            case 'good': return 'A solid move, though the engine found a stronger option.' + (best ? ' Instead of this move, ' + best + ' would have been stronger.' : '');
            case 'book': return mv + ' follows a known opening line.';
            case 'inaccuracy': return 'A small slip.' + (best ? ' ' + best + ' would have kept a better position.' : '');
            case 'mistake': return 'This makes your position noticeably worse.' + (best ? ' Compare it with ' + best + '.' : '');
            case 'miss': {
                if (hadMate) return 'You had a forced mate in ' + hadMate + (best ? ', starting with ' + best : '') + '.';
                return 'A missed chance: this move fails to punish the opponent\'s mistake.' + (best ? ' ' + best + ' kept the advantage.' : '');
            }
            case 'blunder': {
                if (oppMate) return 'This allows your opponent to force mate in ' + oppMate + '.';
                if (hadMate) return 'You had a forced mate in ' + hadMate + (best ? ', starting with ' + best : '') + '.';
                return 'This sharply worsens your position.' + (best ? ' Try ' + best + ' and compare what happens next.' : '');
            }
            default: return ((typeof REVIEW_LABELS !== 'undefined' && REVIEW_LABELS[ply.cls]) || 'Move rated') + '.';
        }
    }
    /** The first moves of an engine line in short notation: "Nf3 Nc6 Bb5". */
    function pvLineText(board, pv, n) {
        let b = board.slice(), out = [];
        for (const u of (pv || []).slice(0, n || 6)) {
            const s = shortMove(b, u);
            if (!s) break;
            out.push(s);
            b = applyUci(b, u);
        }
        return out.join(' ');
    }

    // Opening ECO codes (approximate public ECO assignments for the book's openings; used only for display)
    const OPENING_ECO = [
        [/albin/i, 'D08'], [/benko/i, 'A57'], [/blackburne/i, 'C41'], [/blackmar/i, 'D00'], [/budapest/i, 'A52'],
        [/center game/i, 'C21'], [/danish/i, 'C21'], [/staunton/i, 'A82'], [/elephant/i, 'C40'], [/englund/i, 'A40'],
        [/evans/i, 'C51'], [/falkbeer/i, 'C31'], [/fishing pole/i, 'C41'], [/fried liver/i, 'C57'], [/goring/i, 'C44'],
        [/icelandic/i, 'B01'], [/italian/i, 'C50'], [/kieseritzky/i, 'C39'], [/muzio/i, 'C37'], [/lasker/i, 'D08'],
        [/latvian/i, 'C40'], [/legal/i, 'C41'], [/marshall/i, 'C89'], [/max lange/i, 'C56'], [/siberian/i, 'B21'],
        [/smith-morra/i, 'B21'], [/morra/i, 'B21'], [/poisoned pawn/i, 'B97'], [/ponziani/i, 'C44'], [/queen\'s gambit/i, 'D20'],
        [/scandinavian/i, 'B01'], [/schliemann/i, 'C63'], [/scotch/i, 'C45'], [/stafford/i, 'C40'], [/traxler/i, 'C57'],
        [/frankenstein/i, 'C27'], [/vienna/i, 'C27'], [/wing gambit/i, 'B20']
    ];
    function openingEco(name) {
        const s = String(name || '');
        if (!s) return '';
        for (const [re, eco] of OPENING_ECO) if (re.test(s)) return eco;
        return '';
    }
    // ====================================================================== per-site adapter: chess.com
    function visible(rect) {
        return rect.width >= 120 && rect.height >= 120 && rect.bottom > 0 && rect.right > 0;
    }

    function readChessCom() {
        const el = document.querySelector('wc-chess-board, chess-board');
        if (!el) return null;
        const rect = el.getBoundingClientRect();
        if (!visible(rect)) return null;
        const flipped = el.classList.contains('flipped');
        const board = new Array(64).fill('.');
        const cw = rect.width / 8, chh = rect.height / 8;
        let count = 0;
        for (const p of el.querySelectorAll('.piece')) {
            let code = null, sq = null;
            for (const c of p.classList) {
                if (/^[wb][pnbrqk]$/.test(c)) code = c;
                else {
                    const m = /^square-([1-8])([1-8])$/.exec(c);
                    if (m) sq = [Number(m[1]) - 1, Number(m[2]) - 1];
                }
            }
            const ds = p.getAttribute('data-square') || p.getAttribute('data-sq');
            if (!sq && ds && /^[a-h][1-8]$/.test(ds)) sq = [FILES.indexOf(ds[0]), Number(ds[1]) - 1];
            if (!code) {
                const dp = p.getAttribute('data-piece');
                if (dp && /^[wb][pnbrqk]$/i.test(dp)) code = dp.toLowerCase();
            }
            if (!sq && cw > 0 && chh > 0) {                                  // no square class (newer board layout): read it from the piece position
                const r = p.getBoundingClientRect();
                const col = Math.floor((r.left + r.width / 2 - rect.left) / cw), row = Math.floor((r.top + r.height / 2 - rect.top) / chh);
                if (col >= 0 && col < 8 && row >= 0 && row < 8) sq = [flipped ? 7 - col : col, flipped ? 7 - row : row];
            }
            if (!code || !sq) continue;
            board[idx(sq[0], sq[1])] = code[0] === 'w' ? code[1].toUpperCase() : code[1];
            count++;
        }
        if (count < 2) return null;
        const last = [];
        for (const h of el.querySelectorAll('.highlight')) {
            for (const c of h.classList) {
                const m = /^square-([1-8])([1-8])$/.exec(c);
                if (m) last.push(idx(Number(m[1]) - 1, Number(m[2]) - 1));
            }
        }
        return {board, last: last.length === 2 ? last : [], bottom: flipped ? 'b' : 'w', flipped, el, rect, kind: 'chess.com'};
    }

    const chessComAdapter = {
        id: 'chess.com',
        match(host) { return /(^|\.)chess\.com$/.test(String(host || '').toLowerCase()); },
        read: readChessCom
    };
    // ====================================================================== per-site adapter: lichess.org
    function readLichess() {
        let cb = document.querySelector('.main-board cg-board');
        if (!cb) {
            let best = null, bw = 0;
            for (const c of document.querySelectorAll('cg-board')) {
                const w = c.getBoundingClientRect().width;
                if (w > bw) {
                    bw = w;
                    best = c;
                }
            }
            cb = best;
        }
        if (!cb) return null;
        const rect = cb.getBoundingClientRect();
        if (!visible(rect)) return null;
        const wrap = cb.closest('.cg-wrap');
        const flipped = !!(wrap && wrap.classList.contains('orientation-black'));
        const cw = rect.width / 8, chh = rect.height / 8;
        const toIdx = (el) => {
            const r = el.getBoundingClientRect();
            const c = Math.floor((r.left + r.width / 2 - rect.left) / cw);
            const rw = Math.floor((r.top + r.height / 2 - rect.top) / chh);
            if (c < 0 || c > 7 || rw < 0 || rw > 7) return -1;
            return flipped ? (7 - rw) * 8 + (7 - c) : rw * 8 + c;
        };
        const board = new Array(64).fill('.');
        const roles = {pawn: 'p', knight: 'n', bishop: 'b', rook: 'r', queen: 'q', king: 'k'};
        let count = 0;
        for (const p of cb.querySelectorAll('piece')) {
            const cl = p.classList;
            if (cl.contains('ghost') || cl.contains('dragging')) return null;           // a piece is being carried: wait
            if (cl.contains('fading')) continue;                                         // a captured piece fading out is already gone from the position
            let sliding = -1;
            if (cl.contains('anim')) {                                                   // Lichess slides the piece for about 0.25 s: its own element already knows the square it is going to
                const k = p.cgKey;                                                       // (Chessground's key; not visible from an isolated script sandbox, then the old wait applies)
                if (typeof k !== 'string' || !/^[a-h][1-8]$/.test(k)) return null;
                sliding = sqFromName(k);
            }
            const white = cl.contains('white'), black = cl.contains('black');
            let role = null;
            for (const c of cl) if (roles[c]) role = roles[c];
            if (!role || white === black) continue;
            const i = sliding >= 0 ? sliding : toIdx(p);
            if (i < 0) continue;
            board[i] = white ? role.toUpperCase() : role;
            count++;
        }
        if (count < 2) return null;
        const last = [];
        for (const s of cb.querySelectorAll('square.last-move')) {
            const i = toIdx(s);
            if (i >= 0) last.push(i);
        }
        return {board, last: last.length === 2 ? last : [], bottom: flipped ? 'b' : 'w', flipped, el: cb, rect, kind: 'lichess'};
    }

    const lichessAdapter = {
        id: 'lichess.org',
        match(host) { return /(^|\.)lichess\.org$/.test(String(host || '').toLowerCase()); },
        read: readLichess
    };
    // ====================================================================== per-site adapter: generic (any other chess website)
    // Find the pieces by what the page says about them, then lay them on an 8 x 8 grid
    const PIECE_SELECTOR = [
        '[data-piece]', '[data-pc]', '[data-figure]', '[data-chess-piece]', '[data-role]', 'piece', 'chess-piece', 'img[alt]', 'img[src]',
        '[class*="piece" i]', '[class*="figure" i]', '[class*="chessman" i]', '[class*="pawn" i]', '[class*="knight" i]',
        '[class*="bishop" i]', '[class*="rook" i]', '[class*="queen" i]', '[class*="king" i]',
        '.wp,.wn,.wb,.wr,.wq,.wk,.bp,.bn,.bb,.br,.bq,.bk', 'svg[aria-label]', '[aria-label*="pawn" i],[aria-label*="knight" i],[aria-label*="bishop" i],[aria-label*="rook" i],[aria-label*="queen" i],[aria-label*="king" i]'
    ].join(',');
    const GLYPHS = {'♔': 'K', '♕': 'Q', '♖': 'R', '♗': 'B', '♘': 'N', '♙': 'P', '♚': 'k', '♛': 'q', '♜': 'r', '♝': 'b', '♞': 'n', '♟': 'p'};
    const WORD_TYPE = {pawn: 'p', knight: 'n', bishop: 'b', rook: 'r', queen: 'q', king: 'k', horse: 'n'};

    /** "wP", "white-knight", "Chess_qdt45.svg", "bk", "P" ... -> 'P' (White pawn) / 'n' (Black knight), or null */
    function pieceFromText(str) {
        if (!str) return null;
        const s = String(str);
        if (s.length > 160) return null;
        let m = /(^|[\s\/_.\-:])(white|black|light|dark)[\s_\-]?(pawn|knight|bishop|rook|queen|king)(?![a-z])/i.exec(s)
            || /(^|[\s\/_.\-:])(pawn|knight|bishop|rook|queen|king)[\s_\-]?(white|black)(?![a-z])/i.exec(s);
        if (m) {
            const a = m[2].toLowerCase(), b = m[3].toLowerCase();
            const colorWord = WORD_TYPE[a] ? b : a, typeWord = WORD_TYPE[a] ? a : b;
            const white = colorWord === 'white' || colorWord === 'light';
            const t = WORD_TYPE[typeWord];
            return white ? t.toUpperCase() : t;
        }
        m = /Chess_([kqrbnp])([ld])t\d*/i.exec(s);                                                  // the Wikipedia piece set
        if (m) return m[2].toLowerCase() === 'l' ? m[1].toUpperCase() : m[1].toLowerCase();
        m = /(^|[\s\/_.\-:])([wb])[\s_\-]?([pnbrqk])(?![a-z])/i.exec(s);                          // wP, w-p, bK, piece-wn
        if (m && (m[2] === m[2].toLowerCase() || m[3] === m[3].toUpperCase() || /^[WB][PNBRQK]$/.test(m[2] + m[3]))) {
            return m[2].toLowerCase() === 'w' ? m[3].toUpperCase() : m[3].toLowerCase();
        }
        m = /^[\s]*([pnbrqkPNBRQK])[\s]*$/.exec(s);                                                  // a FEN letter on its own
        if (m) return m[1];
        return null;
    }

    function pieceOfElement(el) {
        const attrs = ['data-piece', 'data-pc', 'data-figure', 'data-chess-piece', 'data-role', 'aria-label', 'alt', 'title'];
        const role = el.getAttribute && el.getAttribute('data-role');
        const colorAttr = el.getAttribute && (el.getAttribute('data-color') || el.getAttribute('data-side') || el.getAttribute('data-player'));
        if (role && colorAttr) {
            const t = WORD_TYPE[String(role).toLowerCase()] || (/^[pnbrqk]$/i.test(role) ? role.toLowerCase() : null);
            const c = String(colorAttr).toLowerCase();
            if (t && (c === 'white' || c === 'w' || c === 'black' || c === 'b')) return c[0] === 'w' ? t.toUpperCase() : t;
        }
        for (const a of attrs) {
            const v = el.getAttribute && el.getAttribute(a);
            const p = v ? pieceFromText(v) : null;
            if (p) return p;
        }
        let cls = '';
        if (typeof el.className === 'string') cls = el.className;
        else if (el.className && typeof el.className.baseVal === 'string') cls = el.className.baseVal;
        if (cls) {
            for (const tok of cls.split(/\s+/)) {
                const p = pieceFromText(tok);
                if (p && tok.length > 1) return p;
            }
            const p2 = pieceFromText(cls.replace(/\s+/g, ' '));
            if (p2 && /piece|figure|chessman/i.test(cls)) return p2;
        }
        const src = el.currentSrc || (el.getAttribute && (el.getAttribute('src') || el.getAttribute('href') || el.getAttribute('xlink:href')));
        if (src) {
            const file = String(src).split('?')[0].split('#')[0].split('/').slice(-2).join('/');
            const p = pieceFromText(file);
            if (p) return p;
        }
        try {
            const bg = getComputedStyle(el).backgroundImage;
            if (bg && bg !== 'none') {
                const mm = /url\(["']?([^"')]+)/.exec(bg);
                if (mm) {
                    const p = pieceFromText(mm[1].split('?')[0].split('/').slice(-2).join('/'));
                    if (p) return p;
                }
            }
        } catch (e) { /* ignore */ }
        const txt = el.children && el.children.length === 0 ? (el.textContent || '').trim() : '';
        if (txt.length === 1 && GLYPHS[txt]) return GLYPHS[txt];
        return null;
    }

    const genericState = {container: null, flipMemory: null};

    function squareish(r) {
        return r.width >= 120 && Math.abs(r.width - r.height) <= Math.max(6, r.width * 0.04);
    }

    function genericCandidates(root) {
        const out = [];
        let list;
        try {
            list = root.querySelectorAll(PIECE_SELECTOR);
        } catch (e) {
            return out;
        }
        let looked = 0;
        for (const el of list) {
            if (++looked > 700) break;                                              // a huge page: look at the first few hundred matches only
            const r = el.getBoundingClientRect();
            if (r.width < 12 || r.height < 12 || r.width > 260 || r.height > 260) continue;
            const ratio = r.width / r.height;
            if (ratio < 0.6 || ratio > 1.6) continue;
            if (r.bottom <= 0 || r.right <= 0) continue;
            const pc = pieceOfElement(el);
            if (!pc) continue;
            out.push({el, rect: r, pc});
        }
        // text glyph boards (a table of unicode pieces) when nothing else was found
        if (out.length < 4) {
            try {
                const walker = document.createTreeWalker(root === document ? document.body : root, NodeFilter.SHOW_TEXT);
                let n, seen = 0;
                while ((n = walker.nextNode()) && seen < 400) {
                    const t = n.nodeValue && n.nodeValue.trim();
                    if (t && t.length === 1 && GLYPHS[t] && n.parentElement) {
                        const el = n.parentElement, r = el.getBoundingClientRect();
                        if (r.width >= 12 && r.height >= 12) out.push({el, rect: r, pc: GLYPHS[t]});
                        seen++;
                    }
                }
            } catch (e) { /* ignore */ }
        }
        return out;
    }

    /** The smallest near-square element that holds most of the pieces = the board. */
    function findBoardContainer(cands) {
        const score = new Map();
        for (const c of cands) {
            let a = c.el.parentElement, depth = 0;
            while (a && depth < 8) {
                const r = a.getBoundingClientRect();
                if (squareish(r) && r.width <= 1400) score.set(a, (score.get(a) || 0) + 1);
                a = a.parentElement;
                depth++;
            }
        }
        let best = null, bestCount = 0;
        for (const [el, n] of score) {
            if (n > bestCount || (n === bestCount && best && el.getBoundingClientRect().width < best.getBoundingClientRect().width)) {
                best = el;
                bestCount = n;
            }
        }
        return bestCount >= 2 ? best : null;
    }

    const FLIP_RE = /(^|[\s_\-])(flipped|is-flipped|flip|reversed|rotated|orientation[\s_\-]?black|black[\s_\-]?(bottom|side|orientation|perspective)|bottom[\s_\-]?black|player[\s_\-]?black|view[\s_\-]?black)($|[\s_\-])/i;

    function orientationHints(container) {
        let a = container, d = 0;
        while (a && d < 5) {
            const cls = typeof a.className === 'string' ? a.className : '';
            if (FLIP_RE.test(cls)) return true;
            for (const name of ['data-orientation', 'orientation', 'data-flipped', 'data-flip', 'data-side', 'data-perspective', 'data-color']) {
                const v = a.getAttribute && a.getAttribute(name);
                if (v !== null && v !== undefined && /^(black|b|true|1|flipped|reversed)$/i.test(String(v))) return true;
            }
            a = a.parentElement;
            d++;
        }
        return false;
    }

    /** true when the files run h..a / ranks 1..8 downwards (from the coordinate labels), false for the normal view, null when there are none */
    function orientationFromLabels(container, rect) {
        const found = {};
        const pad = rect.width * 0.12;
        const area = container.parentElement || container;
        let list;
        try {
            list = area.querySelectorAll('*');
        } catch (e) {
            return null;
        }
        let n = 0;
        for (const el of list) {
            if (++n > 700) break;
            if (el.children.length > 0) continue;
            const t = (el.textContent || '').trim();
            if (!/^([1-8]|[a-h])$/.test(t)) continue;
            const r = el.getBoundingClientRect();
            if (r.left < rect.left - pad || r.right > rect.right + pad || r.top < rect.top - pad || r.bottom > rect.bottom + pad) continue;
            if (!(t in found)) found[t] = {x: r.left + r.width / 2, y: r.top + r.height / 2};
        }
        if (found['1'] && found['8'] && Math.abs(found['1'].y - found['8'].y) > rect.height * 0.4) return found['1'].y < found['8'].y;
        if (found['a'] && found['h'] && Math.abs(found['a'].x - found['h'].x) > rect.width * 0.4) return found['a'].x > found['h'].x;
        return null;
    }

    function lastMoveCells(container, rect, cell, toIdx, exclude) {
        const cells = new Set();
        let list;
        try {
            list = container.querySelectorAll('[class*="last" i],[class*="highlight" i],[class*="hl" i],[class*="from" i],[class*="move" i],[class*="mark" i]');
        } catch (e) {
            return [];
        }
        let n = 0;
        for (const el of list) {
            if (++n > 300) break;
            if (exclude.has(el)) continue;
            const r = el.getBoundingClientRect();
            if (r.width < cell * 0.8 || r.width > cell * 1.25 || r.height < cell * 0.8 || r.height > cell * 1.25) continue;
            const cls = typeof el.className === 'string' ? el.className : '';
            if (!/(last|high|hl|from|to\b|move|mark)/i.test(cls)) continue;
            const i = toIdx(r);
            if (i >= 0) cells.add(i);
        }
        return cells.size === 2 ? Array.from(cells) : [];
    }

    function readGeneric() {
        let cands;
        const cached = genericState.container;
        if (cached && cached.isConnected) {
            cands = genericCandidates(cached);
            if (cands.length < 2) {
                genericState.container = null;
                return null;
            }
        } else {
            genericState.container = null;
            cands = genericCandidates(document);
            if (cands.length < 4) return null;
        }
        const container = cached && cached.isConnected ? cached : findBoardContainer(cands);
        if (!container) return null;
        const rect = container.getBoundingClientRect();
        if (!squareish(rect)) {
            genericState.container = null;
            return null;
        }
        genericState.container = container;
        const cell = rect.width / 8;
        // 1) place every piece on a cell; refuse while one is between two cells (a move animation) or two pieces share a cell
        const grid = new Array(64).fill(null);
        let count = 0, wSum = 0, wN = 0, bSum = 0, bN = 0;
        const pieceEls = new Set();
        for (const c of cands) {
            if (!container.contains(c.el)) continue;
            const cx = c.rect.left + c.rect.width / 2, cy = c.rect.top + c.rect.height / 2;
            const col = Math.floor((cx - rect.left) / cell), row = Math.floor((cy - rect.top) / cell);
            if (col < 0 || col > 7 || row < 0 || row > 7) continue;
            const dx = (cx - rect.left) / cell - col - 0.5, dy = (cy - rect.top) / cell - row - 0.5;
            if (Math.abs(dx) > 0.3 || Math.abs(dy) > 0.3) return null;               // still moving
            const at = row * 8 + col;
            if (grid[at] && grid[at] !== c.pc) return null;                           // two different pieces on one square: a ghost or an animation
            if (!grid[at]) {
                grid[at] = c.pc;
                count++;
                if (c.pc === c.pc.toUpperCase()) { wSum += row; wN++; } else { bSum += row; bN++; }
            }
            pieceEls.add(c.el);
        }
        if (count < 2) return null;
        // 2) which colour is at the bottom?
        let flipped = orientationFromLabels(container, rect);
        if (flipped === null) {
            if (orientationHints(container)) flipped = true;
            else if (wN && bN) {
                const diff = wSum / wN - bSum / bN;                                       // White pieces sit lower on the screen (bigger row number) in the normal view
                if (Math.abs(diff) >= 1.0 || genericState.flipMemory === null) {
                    genericState.flipMemory = diff < 0;
                }
                flipped = genericState.flipMemory;
            } else {
                flipped = genericState.flipMemory === null ? false : genericState.flipMemory;
            }
        } else {
            genericState.flipMemory = flipped;
        }
        const board = new Array(64).fill('.');
        for (let at = 0; at < 64; at++) {
            if (!grid[at]) continue;
            board[flipped ? 63 - at : at] = grid[at];
        }
        const toIdx = (r) => {
            const col = Math.floor((r.left + r.width / 2 - rect.left) / cell), row = Math.floor((r.top + r.height / 2 - rect.top) / cell);
            if (col < 0 || col > 7 || row < 0 || row > 7) return -1;
            return flipped ? 63 - (row * 8 + col) : row * 8 + col;
        };
        const last = lastMoveCells(container, rect, cell, toIdx, pieceEls);
        return {board, last, bottom: flipped ? 'b' : 'w', flipped, el: container, rect, kind: 'generic'};
    }

    const genericAdapter = {
        id: 'generic',
        match() { return true; },
        read: readGeneric
    };
    // ====================================================================== board reader registry (isolated per-site adapters)
    // Each site lives in its own adapter module (30a chess.com, 30b lichess.org, 30c generic). A change or an error in one
    // adapter cannot break another: every adapter call is wrapped, and the next matching adapter answers instead.
    const SITE_ADAPTERS = [chessComAdapter, lichessAdapter, genericAdapter];
    let SITE_ADAPTER_ERRORS = [];
    function runAdapters(adapters, host, opts) {
        const o = opts || {};
        const errors = [];
        const list = o.siteAdapters === false ? adapters.filter((a) => a.id === 'generic') : adapters;
        for (const a of list) {
            let matched = false;
            try { matched = a.match ? !!(a.match(host)) : true; } catch (e) { errors.push(a.id + ' match: ' + errText(e)); continue; }
            if (!matched) continue;
            try {
                const rd = a.read();
                if (rd) { rd.adapter = a.id; return {rd, adapter: a.id, errors}; }
            } catch (e) { errors.push(a.id + ': ' + errText(e)); }
        }
        return {rd: null, adapter: null, errors};
    }
    function readBoard() {
        let host = '';
        try { host = location.hostname; } catch (e) { /* no location */ }
        const r = runAdapters(SITE_ADAPTERS, host, {siteAdapters: settings.siteAdapters !== false});
        SITE_ADAPTER_ERRORS = r.errors;
        return r.rd;
    }
    // ====================================================================== what the page shows besides the board: ratings, clocks, the result of the game
    /** "8:02" / "0:09.4" / "1:02:03" / "09.4" -> seconds, or null. */
    function parseClockText(text) {
        const t = String(text || '').trim();
        let m = /^(\d{1,2}):(\d{2}):(\d{2})(?:[.,](\d))?$/.exec(t);
        if (m) return +m[1] * 3600 + +m[2] * 60 + +m[3] + (m[4] ? +m[4] / 10 : 0);
        m = /^(\d{1,3}):(\d{2})(?:[.,](\d{1,2}))?$/.exec(t);
        if (m) return +m[1] * 60 + +m[2] + (m[3] ? +('0.' + m[3]) : 0);
        m = /^(\d{1,2})[.,](\d)$/.exec(t);
        if (m) return +m[1] + +m[2] / 10;
        return null;
    }

    /** "(1319)" / "1319" / "1319?" / "1319 ▲" -> 1319, or null (only 100..3500 counts as a rating). */
    function parseRatingText(text) {
        const t = String(text || '').trim();
        if (t.length > 14) return null;
        const m = /^\(?\s*(\d{3,4})\s*\)?[?+*\s▲▼↑↓+-]*\d{0,3}$/.exec(t);
        if (!m) return null;
        const n = +m[1];
        return n >= 100 && n <= 3500 ? n : null;
    }

    /**
     * The result of the game from the text of a "game over" box (English and Indonesian words).
     * @returns {how, winner} or null. winner: 'me' | 'opp' | 'w' | 'b' | 'draw' | null (unknown); how: checkmate | resign | timeout | draw | abandon | over
     */
    function classifyResultText(text) {
        const t = String(text || '').replace(/\s+/g, ' ').trim().toLowerCase();
        if (!t || t.length > 600) return null;
        if (/(offer|offered|tawar|tawaran)/.test(t) && !/(drawn|game (is )?a draw|agreed|disepakati|berakhir seri)/.test(t)) return null;
        let how = null, winner = null;
        const has = (re) => re.test(t);
        if (has(/checkmate|skakmat|skak mat|mated/)) how = 'checkmate';
        if (has(/ran out of time|on time|time ?out|out of time|waktu habis|kehabisan waktu|habis waktu/)) how = how || 'timeout';
        if (has(/resign|menyerah|gave up/)) how = 'resign';
        if (has(/abandon|aborted|ditinggalkan|dibatalkan/)) how = how || 'abandon';
        if (has(/\bdraw(n)?\b|stalemate|repetition|insufficient|\bseri\b|remis|kebuntuan|fifty|50[- ]move/)) {
            how = how && how !== 'abandon' ? how : 'draw';
            if (how === 'draw') winner = 'draw';
        }
        if (winner !== 'draw') {
            if (has(/opponent (has )?resigned|lawan (telah )?menyerah|your opponent (has )?(left|abandon)/)) winner = 'me';
            else if (has(/you (have )?resigned|anda (telah )?menyerah|kamu (telah )?menyerah/)) winner = 'opp';
            else if (has(/you (won|win)\b|you are victorious|you have won|anda menang|kamu menang|anda memenangkan/)) winner = 'me';
            else if (has(/you (lost|lose)\b|you were checkmated|anda kalah|kamu kalah|you ran out of time|you have lost/)) winner = 'opp';
            else if (has(/white (is )?victorious|white (won|wins)|putih menang|1-0/)) winner = 'w';
            else if (has(/black (is )?victorious|black (won|wins)|hitam menang|0-1/)) winner = 'b';
            else if (has(/white resigned|putih menyerah|white ran out|white left/)) winner = 'b';
            else if (has(/black resigned|hitam menyerah|black ran out|black left/)) winner = 'w';
            else if (has(/\bwon\b|\bwins\b|victor|menang/)) winner = null;
        }
        if (!how && !winner) return null;
        return {how: how || 'over', winner};
    }

    const _visible = (e) => {
        const r = e.getBoundingClientRect();
        if (r.width <= 0 || r.height <= 0) return null;
        try {
            const cs = getComputedStyle(e);
            if (cs.display === 'none' || cs.visibility === 'hidden') return null;
        } catch (err) { /* keep it */ }
        return r;
    };

    /**
     * Numbers next to the board. `rd.el` is the board element. Returns the value of the player at the bottom and the one at the top
     * (null when not found). `pick` turns an element's text into a number or null.
     */
    function _pagePair(rd, selector, pick) {
        const b = rd.el.getBoundingClientRect();
        const cy = (b.top + b.bottom) / 2;
        let bottom = null, top = null, bd = 1e9, td = 1e9;
        let nodes;
        try { nodes = document.querySelectorAll(selector); } catch (e) { return {bottom: null, top: null}; }
        for (const e of nodes) {
            if (e.children.length > 4) continue;
            const text = e.textContent;
            if (!text || text.length > 16) continue;
            const v = pick(text);
            if (v === null) continue;
            const r = _visible(e);
            if (!r) continue;
            const x = (r.left + r.right) / 2, y = (r.top + r.bottom) / 2;
            if (x < b.left - 120 || x > b.right + 520) continue;
            if (y >= cy) {
                const d = Math.abs(y - b.bottom);
                if (y <= b.bottom + 200 && d < bd) { bd = d; bottom = v; }
            } else {
                const d = Math.abs(y - b.top);
                if (y >= b.top - 200 && d < td) { td = d; top = v; }
            }
        }
        return {bottom, top};
    }

    /** {me, opp}: the ratings of the two players; "me" is the side the helper plays. */
    function readRatings(rd, meAtBottom) {
        const p = _pagePair(rd, '[class*="rating" i], [data-cy*="rating" i], rating, [class*="tagline" i] span, [class*="user-link" i] + *', parseRatingText);
        return meAtBottom ? {me: p.bottom, opp: p.top} : {me: p.top, opp: p.bottom};
    }

    /** {me, opp}: the seconds left on the two clocks (null when the page shows no clock). */
    function readClocks(rd, meAtBottom) {
        const p = _pagePair(rd, '[class*="clock" i], [data-cy*="clock" i], [class*="timer" i], time, [class*="time" i]', parseClockText);
        return meAtBottom ? {me: p.bottom, opp: p.top} : {me: p.top, opp: p.bottom};
    }

    /** The result box of the page, when the game is over: {how, winner, text} or null. */
    function readResult() {
        let nodes;
        try {
            nodes = document.querySelectorAll('[class*="game-over" i], [class*="gameover" i], [class*="game-result" i], [data-cy*="game-over" i], [class*="board-modal" i], [class*="result" i], .status, [role="dialog"], [class*="modal" i]');
        } catch (e) { return null; }
        let n = 0;
        for (const e of nodes) {
            if (++n > 80) break;
            const text = e.innerText;
            if (!text || text.length > 500) continue;
            if (!_visible(e)) continue;
            const c = classifyResultText(text);
            if (c) return Object.assign({text: text.replace(/\s+/g, ' ').trim().slice(0, 120)}, c);
        }
        return null;
    }

    // ====================================================================== chess variants (the engine only knows normal chess)
    const VARIANT_WORDS = [[/crazyhouse|bughouse|chess ?house/i, 'Crazyhouse'], [/chess ?960|fischer ?random|freestyle chess/i, 'Chess960'], [/king of the hill/i, 'King of the Hill'],
        [/three[- ]check|3[- ]check/i, 'Three-check'], [/anti-?chess|losing chess|suicide chess/i, 'Antichess'], [/\batomic\b/i, 'Atomic'], [/\bhorde\b/i, 'Horde'], [/racing kings/i, 'Racing Kings']];
    /** The variant named in a page title, an address or a game headline, or null. */
    function variantFromText(text) {
        const t = String(text || '');
        for (const [re, name] of VARIANT_WORDS) if (re.test(t)) return name;
        return null;
    }
    /** The variant a board position gives away, or null: a Horde board (more than 8 white pawns) or a Chess960 start (the usual pieces on the first rows, but not in the usual order). */
    function variantFromBoard(board) {
        let wp = 0;
        for (const c of board) if (c === 'P') wp++;
        if (wp > 8) return 'Horde';
        const row = (r) => board.slice(r * 8, r * 8 + 8).join('');
        if (row(1) === 'pppppppp' && row(6) === 'PPPPPPPP' && board.slice(16, 48).every((c) => c === '.')) {
            const black = row(0), white = row(7);
            const sorted = (x) => x.split('').sort().join('');
            if (white === black.toUpperCase() && sorted(white) === sorted('RNBQKBNR') && white !== 'RNBQKBNR' && white.indexOf('R') < white.indexOf('K') && white.lastIndexOf('R') > white.indexOf('K')) return 'Chess960';
        }
        return null;
    }
    // ====================================================================== traps and gambits (the trap book)
    /**
     * Every line: [side that plays the gambit, name, moves]. Our moves carry a letter: t = at most 0.30 pawns worse than the engine's best
     * move when the book was made, g = at most 0.70, x = at most 1.10. The opponent's moves are plain. Made with the real Stockfish 19 by
     * engines/build-gambit-book.js; every move is checked again with the live engine before it is played.
     */
    // <book>
    const GAMBIT_DATA = [
        ["w","Albin Counter trap","d2d4:t c7c6"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t c7c6"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t d5c4"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t d5c4 d1d8:t e8d8 g1f3:t b8c6 c1f4:t c6b4 b1a3:t a7a6 e1c1:t"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t d5c4 d1d8:t e8d8 g1f3:t b8c6 c1f4:t c8e6"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t d5c4 d1d8:t e8d8 g1f3:t c8e6"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t d5d4 e2e3:g b8c6 e3d4:g d8d4 d1d4:t c6d4 f1d3:t d4c6 c1f4:t c6b4 d3e4:t f7f5"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t d5d4 e2e3:g b8c6 e3d4:g f8b4 b1c3:t d8d4 d1d4:t c6d4 f1d3:t c8e6 c1e3:t e8c8"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t d5d4 e2e3:g f8b4 c1d2:t b4c5 g1f3:t b8c6 e3d4:t c5d4 f3d4:g d8d4 d2c3:t d4d1"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t d5d4 e2e3:g f8b4 c1d2:t b4c5 g1f3:t d4e3 f2e3:t g8h6 b2b4:t c5e7 f1e2:t b8d7"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t d5d4 e2e3:g f8b4 c1d2:t d4e3"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t f8b4"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t g8e7"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e6"],
        ["w","Albin Counter trap","d2d4:t e7e6"],
        ["w","Albin Counter trap","d2d4:t g8f6"],
        ["b","Albin Countergambit","d2d4 d7d5:t c1f4"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g b1c3"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g c4d5"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t a2a3"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t b1d2"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g1f3 b8c6:t b1d2 g8e7:t a2a3 e7g6:t"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g1f3 b8c6:t b1d2 g8e7:t d2b3 e7f5:t e2e4 d4e3:t d1d8 c6d8:t f2e3 d8c6:t"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g1f3 b8c6:t e2e3"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g1f3 b8c6:t g2g3 c8e6:x b1d2 d8d7:t a2a3 g8e7:t b2b4 e7g6:t c1b2 f8e7:t"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g1f3 b8c6:t g2g3 c8e6:x b1d2 d8d7:t f1g2 e8c8:t e1g1 e6h3:t g2h3 d7h3:t"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g1f3 b8c6:t g2g3 c8e6:x b2b3 f7f6:t e5f6 f8b4:g c1d2 d8f6:t a2a3 b4d6:t"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g1f3 b8c6:t g2g3 c8e6:x f1g2 f7f6:t e1g1 f6e5:t d1b3 e6c8:t e2e3 f8e7:t"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g e2e3"],
        ["b","Albin Countergambit","d2d4 d7d5:t e2e3"],
        ["b","Albin Countergambit","d2d4 d7d5:t g1f3"],
        ["b","Albin Countergambit","e2e3"],
        ["b","Albin Countergambit","e2e4"],
        ["b","Albin Countergambit","g1f3"],
        ["b","Benko Gambit","c2c4"],
        ["b","Benko Gambit","d2d4 g8f6:t c1f4"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4c5"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c1g5"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c4b5 a7a6:t b5a6 c8a6:t b1c3 g7g6:t a2a4 d8a5:t c1d2 f8g7:t e2e4 a6f1:t"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c4b5 a7a6:t b5a6 c8a6:t b1c3 g7g6:t e2e4 a6f1:t e1f1 d7d6:t g2g3 f8g7:t"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c4b5 a7a6:t b5a6 c8a6:t b1c3 g7g6:t e2e4 a6f1:t e1f1 d7d6:t h2h3 b8d7:t"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c4b5 a7a6:t b5a6 c8a6:t e2e3 a6f1:t e1f1 e7e6:t b1c3 f6d5:t c3d5 e6d5:t"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c4b5 a7a6:t b5a6 c8a6:t g2g3 g7g6:t b1c3 f8g7:t g1h3 d8b6:t f1g2 e8g8:t"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c4b5 a7a6:t b5b6 c8b7:t a2a4"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c4b5 a7a6:t b5b6 c8b7:t b1c3 e7e6:t e2e4 e6d5:t e4d5 d7d6:t g2g4 h7h6:t"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c4b5 a7a6:t e2e3"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t g2g4"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g e2e3"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g g1f3"],
        ["b","Benko Gambit","d2d4 g8f6:t e2e3"],
        ["b","Benko Gambit","d2d4 g8f6:t g1f3"],
        ["b","Benko Gambit","e2e4"],
        ["b","Benko Gambit","g1f3"],
        ["b","Blackburne Shilling Gambit","d2d4"],
        ["b","Blackburne Shilling Gambit","e2e3"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t b1c3"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t d1h5"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t d2d4"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t d2d4"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t f1c4 c6d4:x e1g1"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t f1c4 c6d4:x f3d4 e5d4:t d1e2 g7g6:t d2d3 f8g7:t e1g1 g8e7:t"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t f1c4 c6d4:x f3d4 e5d4:t d1e2 g7g6:t e1g1 f8g7:t f2f4 g8e7:t f4f5 d7d5:t c4b3 g6f5:t"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t f1c4 c6d4:x f3d4 e5d4:t e1g1 g8f6:t d2d3 d7d5:t e4d5 c8g4:t f2f3 g4d7:t f1e1 f8e7:t"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t f1c4 c6d4:x f3d4 e5d4:t e1g1 g8f6:t f1e1 d7d6:t c2c3 f8e7:t c3d4 d6d5:t e4d5 f6d5:t"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t f1c4 c6d4:x f3e5 d8g5:t c4f7 e8d8:t e1g1 g5e5:t d2d3 g8h6:t f7d5 c7c6:t c2c3 d4f3:t"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t f1c4 c6d4:x f3e5 d8g5:t e5f7"],
        ["b","Blackburne Shilling Gambit","g1f3"],
        ["w","Blackmar-Diemer Gambit","d2d4:t c7c6"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t c8f5"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t e7e5"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t f7f5"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t c7c6"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t c8f5"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t e4f3 g1f3:t c7c6 f1d3:t c8g4 h2h3:t g4f3 d1f3:t d8d4 c1e3:t"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t e4f3 g1f3:t c7c6 f1d3:t g7g6"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t e4f3 g1f3:t e7e6 f1d3:t b8c6 a2a3:t a7a6 c1e3:t f8e7 h2h3:t e8g8"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t e4f3 g1f3:t e7e6 f1d3:t c7c5 c1g5:t c5d4 g5f6:x d8f6 c3e4:t f6e7"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t e4f3 g1f3:t e7e6 f1d3:t f8e7 a2a3:t e8g8 d1e2:t b8c6 c1e3:t f6d5"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t e4f3 g1f3:t g7g6 f1c4:t b8c6 d4d5:t c6a5 c4e2:t b7b6 c1f4:t f8g7"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t e4f3 g1f3:t g7g6 f1c4:t f8g7 c1g5:t e8g8 e1g1:t c8g4 d1d3:t b8c6"],
        ["w","Blackmar-Diemer Gambit","d2d4:t e7e6"],
        ["w","Blackmar-Diemer Gambit","d2d4:t g8f6"],
        ["b","Budapest Gambit","c2c4"],
        ["b","Budapest Gambit","d2d4 g8f6:t c1f4"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t c1f4 b8c6:t b1c3 g7g5:t f4c1"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t c1f4 b8c6:t b1c3 g7g5:t f4g3 g4e5:t e2e3 d7d6:t h2h4 g5g4:t"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t c1f4 b8c6:t e2e3"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t c1f4 b8c6:t g1f3 f8b4:t b1c3 b4c3:t b2c3 d8e7:t d1d5 f7f6:t e5f6 g4f6:t"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t c1f4 b8c6:t g1f3 f8b4:t b1d2 d8e7:t a2a3 b4d2:g d1d2 e8g8:t d2d5 f8e8:t"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t c1f4 b8c6:t g1f3 f8b4:t b1d2 d8e7:t e2e3 g4e5:t f1e2 e5f3:t e2f3 c6e5:t"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t c1f4 b8c6:t g1f3 f8b4:t b1d2 d8e7:t e2e3 g4e5:t f3e5 c6e5:t f1e2 d7d6:t"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t c1f4 b8c6:t g1f3 f8b4:t f4d2 b4c5:t e2e3 e8g8:t b1c3 f8e8:t c3d5 c6e5:t"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t e2e3"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t g1f3"],
        ["b","Budapest Gambit","d2d4 g8f6:t e2e3"],
        ["b","Budapest Gambit","d2d4 g8f6:t g1f3"],
        ["b","Budapest Gambit","e2e4"],
        ["b","Budapest Gambit","g1f3"],
        ["w","Center Game Gambit","e2e4:t c7c5"],
        ["w","Center Game Gambit","e2e4:t c7c6"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t b8c6"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t d7d6"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t d8h4"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t d7d5 d1d5:g d8d5 e4d5:t b8d7 g1f3:t d7b6 c4b5:t c8d7"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t d7d5 d1d5:g f8b4 b1d2:t d8d5 e4d5:t g8f6 b2f6:t g7f6"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t f8b4 b1c3:t b8c6 d1b3:t d8e7 e1c1:t c6a5 c4f7:t e8f8"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t f8b4 b1c3:t d8e7 g1e2:t g8f6 e4e5:t e7e5 e1g1:t e8g8"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t f8b4 b1c3:t g8f6"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t g8f6 e4e5:t d7d5 e5f6:t f8b4 b2c3:t b4c3 b1c3:t"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t g8f6 e4e5:t f8b4 e1f1:x d7d5 e5f6:t d5c4 d1e2:g c8e6"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g d7d5"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g f8b4"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d7d5"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d8e7"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t g8f6"],
        ["w","Center Game Gambit","e2e4:t e7e6"],
        ["w","Danish Gambit","e2e4:t c7c5"],
        ["w","Danish Gambit","e2e4:t c7c6"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t d7d6"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t d8e7"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t f8b4 b1c3:t b8c6 d1b3:t d8e7 e1c1:t g8f6 c3d5:t f6d5"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t f8b4 b1c3:t g8f6 e4e5:t d7d5 e5f6:t d8f6 c4b5:t c7c6"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t g8f6 e4e5:t f6e4 b1c3:t e4c3 d1f3:g d8e7 b2c3:t b8c6"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t g8f6 e4e5:t f8b4 b2c3:t b4c3 b1c3:t d7d5 e5f6:t d5c4"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g d7d5 d1d5:g c8e6"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g d7d5 d1d5:g d8d5 e4d5:t c3b2 c1b2:t g8f6 b2f6:t g7f6 g1f3:t c8g4"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g d7d5 d1d5:g d8d5 e4d5:t c3c2 b1c3:t c8f5 g1f3:t"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g f8c5"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d7d5"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d8e7"],
        ["w","Danish Gambit","e2e4:t e7e6"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g c2c4"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t b1c3 g8f6:t c1f4"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t b1c3 g8f6:t c1g5 e7e6:g c3e4 f8e7:t e4f6 e7f6:t g5e3 b8c6:t c2c3 e6e5:t d4e5 c6e5:t"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t b1c3 g8f6:t c1g5 e7e6:g c3e4 f8e7:t e4g3 e8g8:t g1f3 c7c5:t d4c5 h7h6:t g5f6 e7f6:t"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t b1c3 g8f6:t c1g5 e7e6:g c3e4 f8e7:t g5f6 e7f6:t d1h5 g7g6:t h5h6 b7b6:t g1f3 c8b7:t"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t b1c3 g8f6:t c1g5 e7e6:g c3e4 f8e7:t g5f6 e7f6:t g1f3 e8g8:t d1d2 d7d5:t e4f6 d8f6:t"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t b1c3 g8f6:t c1g5 e7e6:g f2f3 h7h6:t g5f6 d8f6:t f3e4 f8b4:t g1f3 c7c5:t a2a3 b4c3:g"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t b1c3 g8f6:t c1g5 e7e6:g g5f6 d8f6:t"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t b1c3 g8f6:t f2f3"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t c1f4"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t c1g5"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t f2f3"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g g1f3"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g g2g3"],
        ["b","Dutch Staunton trap","e2e3"],
        ["b","Dutch Staunton trap","e2e4"],
        ["b","Dutch Staunton trap","g1f3"],
        ["b","Elephant Gambit","c2c4"],
        ["b","Elephant Gambit","d2d4"],
        ["b","Elephant Gambit","e2e4 e7e5:t b1c3"],
        ["b","Elephant Gambit","e2e4 e7e5:t d2d4"],
        ["b","Elephant Gambit","e2e4 e7e5:t f1e2"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g d2d4"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g e4d5 e5e4:t d1e2 g8f6:t b1c3 f8e7:t c3e4 f6d5:t c2c4 d5f4:t e2e3 f4e6:t d2d4 f7f5:t"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g e4d5 e5e4:t d1e2 g8f6:t b1c3 f8e7:t d5d6 e4f3:x d6e7 d8e7:t e2e7 e8e7:t d2d3 b8c6:t"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g e4d5 e5e4:t d1e2 g8f6:t d2d3 f8b4:x c2c3 e8g8:t d3e4 b4c5:t c1g5 c7c6:t d5c6 b8c6:t"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g e4d5 e5e4:t d1e2 g8f6:t f3g5 d8d5:g d2d3 f8b4:t c2c3 e8g8:t c3b4 e4d3:t e2d3 f8e8:t"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g e4d5 e5e4:t d1e2 g8f6:t f3g5 d8d5:g h2h4 b8c6:t b1c3 d5e5:t g5e4 c6d4:t"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g e4d5 e5e4:t f3d4"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g e4d5 e5e4:t f3e5"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g f3e5"],
        ["b","Elephant Gambit","g1f3"],
        ["w","Elephant Trap watcher","d2d4:t c7c6"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t c7c6"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t d5c4"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t a7a6"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t c7c6"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t f8b4"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t b8d7 c4d5:t d7b6 g5f6:x d8f6 d5e6:t"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t b8d7 c4d5:t e6d5 e2e3:t c7c6 f1d3:t f8d6 d1c2:t h7h6 g5f6:x d7f6"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t b8d7 c4d5:t e6d5 e2e3:t c7c6 f1d3:t f8e7 h2h3:t f6e4 g5e7:t d8e7"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t b8d7 c4d5:t e6d5 e2e3:t f8e7 g5f4:t a7a6 g1f3:t b7b5 a2a3:t e8g8"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t b8d7 c4d5:t e6d5 e2e3:t h7h6 g5f6:g d7f6 g1f3:t f8d6 f1d3:t c7c6"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t b8d7 c4d5:t h7h6 g5f6:t d7f6 d5e6:t c8e6 g1f3:t c7c6 d1c2:t f8d6"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t b8d7 c4d5:t h7h6 g5f6:t d8f6 d5e6:t f6e6 g1f3:t f8b4 e2e3:t e8g8"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t d5c4"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t f8e7"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t g8f6"],
        ["w","Elephant Trap watcher","d2d4:t e7e6"],
        ["w","Elephant Trap watcher","d2d4:t g8f6"],
        ["b","Elephant Trap","c2c4"],
        ["b","Elephant Trap","d2d4 d7d5:t c1f4"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t c1g5 b8d7:t c4d5 e6d5:t c3d5"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t c1g5 b8d7:t c4d5 e6d5:t d1c2 h7h6:t c3d5 c7c6:t g5f6 d7f6:t d5f6 d8f6:t"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t c1g5 b8d7:t c4d5 e6d5:t e2e3 h7h6:t g5f4 c7c6:t f1d3 f8b4:t h2h3 e8g8:t"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t c1g5 b8d7:t e2e3 c7c6:t a2a3 h7h6:t g5h4 f8e7:t d1c2 b7b6:t c4d5 f6d5:g"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t c1g5 b8d7:t e2e3 c7c6:t c4d5 e6d5:t f1d3 h7h6:t g5f4 f8b4:t h2h3 e8g8:t"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t c1g5 b8d7:t g1f3 h7h6:t g5f6"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t c1g5 b8d7:t g1f3 h7h6:t g5h4 d5c4:t e2e3 a7a6:t a2a4 f8e7:t"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t c4d5"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t g1f3"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t c4d5"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t g1f3"],
        ["b","Elephant Trap","d2d4 d7d5:t e2e3"],
        ["b","Elephant Trap","d2d4 d7d5:t g1f3"],
        ["b","Elephant Trap","e2e4"],
        ["b","Elephant Trap","g1f3"],
        ["b","Englund Gambit","c2c4"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t b1c3"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t c1f4"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t e2e4"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t g1f3 d8e7:g b1c3 c6e5:t c1f4"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t g1f3 d8e7:g b1c3 c6e5:t e2e4 c7c6:t c1e3 e5g4:t"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t g1f3 d8e7:g b1c3 c6e5:t e2e4 c7c6:t f3e5 e7e5:t f2f4 e5e7:t f1e2 f7f5:t e4e5 d7d6:t"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t g1f3 d8e7:g c1f4 e7b4:t f4d2 b4b2:t b1c3 f8b4:t a1b1 b2c3:x d2c3 b4c3:t f3d2 d7d6:t"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t g1f3 d8e7:g c1f4 e7b4:t f4d2 b4b2:t d2c3"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t g1f3 d8e7:g c1g5 f7f6:t e5f6 g7f6:x g5e3 b7b6:t b1c3 c8b7:t c3d5 e7d6:t e3f4 c6e5:t"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t g1f3 d8e7:g c1g5 f7f6:t e5f6 g7f6:x g5f4 e7b4:t f4d2 b4b2:t b1c3 f8b4:t a1b1 b2a3:t"],
        ["b","Englund Gambit","e2e4"],
        ["b","Englund Gambit","g1f3"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t c1f4"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t e5d6 f8d6:t b1c3 d8e7:t c3d5 e7d8:t g1f3 c7c6:t d5e3 g8f6:t"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t e5d6 f8d6:t b1c3 d8e7:t c3d5 e7d8:t g2g3"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t e5d6 f8d6:t b1c3 d8e7:t g1f3"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t e5d6 f8d6:t e2e4"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t e5d6 f8d6:t g1f3 g8f6:t b1c3 b8c6:t c1g5 h7h6:t g5h4 c8e6:t e2e3 g7g5:t h4g3 d6g3:g"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t e5d6 f8d6:t g1f3 g8f6:t b1c3 b8c6:t c3b5 e8g8:t b5d6 c7d6:t e2e3 f8e8:t f1e2 d6d5:t"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t e5d6 f8d6:t g1f3 g8f6:t c1g5 h7h6:t g5f6 d8f6:t d1d4 f6d4:t f3d4 c7c5:t d4b3 c8f5:t"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t e5d6 f8d6:t g1f3 g8f6:t c1g5 h7h6:t g5h4 d8e7:t e2e3 b8c6:t f1b5 g7g5:t h4g3 d6g3:t"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t f2f4"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t g1f3"],
        ["b","Englund, Hartlaub","e2e3"],
        ["b","Englund, Hartlaub","e2e4"],
        ["b","Englund, Hartlaub","g1f3"],
        ["w","Evans Gambit","e2e4:t c7c5"],
        ["w","Evans Gambit","e2e4:t c7c6"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t d7d6"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5b4 c2c3:t b4a5 d2d4:t a5b6 f3e5:t c6e5 d4e5:t g8e7 d1h5:t d7d5"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5b4 c2c3:t b4a5 d2d4:t b7b5 c4b5:t c6d4 f3d4:t e5d4 d1d4:t d8f6"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5b4 c2c3:t b4a5 d2d4:t e5d4 e1g1:t d7d6 d1b3:t d8e7 e4e5:t d6e5"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5b4 c2c3:t b4a5 d2d4:t e5d4 e1g1:t g8f6 e4e5:t d7d5 e5f6:t d5c4"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5b4 c2c3:t b4d6 d2d4:t g8f6 f3g5:t"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5b4 c2c3:t b4d6 d2d4:t h7h6"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5b4 c2c3:t b4e7 d2d4:t c6a5 c4e2:t d7d6 d1a4:t c7c6 d4e5:t d6e5"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5b4 c2c3:t b4e7 d2d4:t e5d4 d1b3:t c6a5 c4f7:t e8f8 b3a4:t f8f7"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5e7"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c6b4"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8e7"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t d7d5"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t d7d6"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t g8f6"],
        ["w","Evans Gambit","e2e4:t e7e6"],
        ["b","Falkbeer Countergambit","d2d4"],
        ["b","Falkbeer Countergambit","e2e3"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t b1c3"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t d2d4"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g d2d3"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g b1c3"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g d2d3 g8f6:t b1c3"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g d2d3 g8f6:t d1e2 c8g4:t e2e3 f6d5:t"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g d2d3 g8f6:t d1e2 c8g4:t g1f3 d8e7:g d3e4 f6e4:t b1d2 e4d2:t e2e7 f8e7:t"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g d2d3 g8f6:t d3e4 f6e4:t c1e3 d8h4:t g2g3 e4g3:t g1f3 h4h5:t h2g3 h5h1:t"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g d2d3 g8f6:t d3e4 f6e4:t d1e2 d8d5:t b1d2 f7f5:t d2e4 f5e4:t c1e3 c8e6:t"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g d2d3 g8f6:t d3e4 f6e4:t g1f3 f8c5:t d1e2 c8f5:t b1c3 d8e7:t c1e3 c5e3:t"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g d2d3 g8f6:t d3e4 f6e4:t g1f3 f8c5:t f1d3 e4f2:t d1e2 d8e7:t e2e7 e8e7:t"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g f1c4"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g g1f3"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t g1f3"],
        ["b","Falkbeer Countergambit","g1f3"],
        ["b","Fishing Pole Trap","d2d4"],
        ["b","Fishing Pole Trap","e2e3"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t b1c3"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t d1h5"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t d2d4"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t d2d4"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1b5 g8f6:t b5c6 d7c6:t b1c3"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1b5 g8f6:t b5c6 d7c6:t d2d3 f8b4:t b1c3"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1b5 g8f6:t b5c6 d7c6:t d2d3 f8b4:t b1d2 f6d7:t a2a3 b4d6:t"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1b5 g8f6:t d2d3 f8c5:t b5c6 d7c6:t a2a4 e8g8:t e1g1 f8e8:t b1a3 f6d7:t a3c4 b7b6:t"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1b5 g8f6:t d2d3 f8c5:t b5c6 d7c6:t c1g5 d8d6:t g5d2 c8e6:t e1g1 e8c8:t d1e1 e6g4:t"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1b5 g8f6:t d2d3 f8c5:t c2c3 e8g8:t b1d2 f8e8:t a2a4 a7a6:t b5c4 d7d5:t e4d5 f6d5:t"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1b5 g8f6:t d2d3 f8c5:t c2c3 e8g8:t e1g1 d7d5:t e4d5 d8d5:t b5c4 d5d6:t b2b4 c5b6:t"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1b5 g8f6:t e1g1"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1c4"],
        ["b","Fishing Pole Trap","g1f3"],
        ["w","Fried Liver Attack","e2e4:t c7c5"],
        ["w","Fried Liver Attack","e2e4:t c7c6"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t d7d6"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8e7 d2d4:t d7d6 d4d5:t c6b4"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8e7 d2d4:t d7d6 d4d5:t c6b8 c4d3:t a7a5"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8e7 d2d4:t d7d6 d4d5:t c6b8 c4d3:t b8d7 c2c4:t"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8e7 d2d4:t e5d4"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 f3g5:t d7d5 e4d5:t b7b5 c4b5:t d8d5 b5c6:t d5c6 d1f3:t c6c2 f3a8:t c2c1"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 f3g5:t d7d5 e4d5:t c6d4 c2c3:t b7b5 c3d4:t b5c4 d4e5:t d8d5 e5f6:g d5g5"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 f3g5:t d7d5 e4d5:t c6d4 c2c3:t h7h6 g5f7:t e8f7 c3d4:t e5d4 d5d6:g f7g6"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 f3g5:t d7d5 e4d5:t f6d5 g5f7:t e8f7 d1f3:t f7e6 b1c3:t c6b4"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 f3g5:t d7d5 e4d5:t f6d5 g5f7:t e8f7 d1f3:t f7e6 b1c3:t c6d4 c4d5:t e6d7"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 f3g5:t d7d5 e4d5:t f6d5 g5f7:t e8f7 d1f3:t f7e8 c4d5:t d8f6 d5c6:t f6c6"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t d7d5"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t d7d6"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t g8f6"],
        ["w","Fried Liver Attack","e2e4:t e7e6"],
        ["w","Goring Gambit","e2e4:t c7c5"],
        ["w","Goring Gambit","e2e4:t c7c6"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t c6d4"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t d7d5"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 c2c3:g d4c3 f1c4:t c3b2 c1b2:t f8b4 b1c3:t g8f6 e1g1:t b4c3 b2c3:t e8g8"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 c2c3:g d4c3 f1c4:t c3b2 c1b2:t g8f6 e1g1:t f8e7 f3g5:g e8g8 e4e5:t d7d5"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 c2c3:g d4c3 f1c4:t c3c2 d1c2:t d7d6 e1g1:t c8e6 c4e6:t f7e6 f3g5:t"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 c2c3:g d4c3 f1c4:t c3c2 d1c2:t g8f6 e4e5:t d7d5 c4b5:t f6d7 b5c6:t b7c6"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 c2c3:g d4c3 f1c4:t f8b4 e1g1:t c3b2 c1b2:t g8f6 f3g5:t e8g8 e4e5:t c6e5"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 c2c3:g d4c3 f1c4:t f8b4 e1g1:t g8f6 e4e5:t c3b2 c1b2:t f6h5 d1d5:t e8g8"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 c2c3:g d7d5"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 c2c3:g g8f6"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t d7d5"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t d7d6"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t g8f6"],
        ["w","Goring Gambit","e2e4:t e7e6"],
        ["b","Icelandic Gambit","c2c4"],
        ["b","Icelandic Gambit","d2d4"],
        ["b","Icelandic Gambit","e2e4 d7d5:g d2d3"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t c2c4 e7e6:g b1c3"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t c2c4 e7e6:g d5e6 c8e6:t b1c3 f8b4:t d2d3 b8c6:t g1f3 b4c3:g b2c3 d8e7:t c1e3 f6g4:t"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t c2c4 e7e6:g d5e6 c8e6:t b1c3 f8b4:t f1e2 d8e7:t g1f3 b4c3:g b2c3 e6c4:t d2d3 c4a6:t"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t c2c4 e7e6:g d5e6 c8e6:t b1c3 f8b4:t g1f3 e8g8:g f1e2 c7c5:t e1g1 b8c6:t a2a3 b4c3:t"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t c2c4 e7e6:g d5e6 c8e6:t f1e2"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t c2c4 e7e6:g d5e6 c8e6:t g1f3 c7c5:t b1c3 b8c6:t f1e2 d8d7:t d2d3 h7h6:t c1e3 f6g4:t"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t c2c4 e7e6:g d5e6 c8e6:t g1f3 c7c5:t f1e2 b8c6:t b1c3 d8d7:t d2d3 h7h6:t c1e3 f6g4:t"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t c2c4 e7e6:g g1f3"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t f1b5"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t g1f3"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4e5"],
        ["b","Icelandic Gambit","g1f3"],
        ["w","Italian Rousseau","e2e4:t c7c5"],
        ["w","Italian Rousseau","e2e4:t c7c6"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t d7d6"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f5e4 d3e4:t d7d6 f3g5:t d8e7"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f5e4 d3e4:t d7d6 f3g5:t g8h6 e1g1:t c8g4 f2f3:t f8e7 f3g4:t e7g5"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f5e4 d3e4:t d8f6 e1g1:t f6d6 c1d2:t f8e7 b1c3:t d6g6 c3d5:t e7d8"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f5e4 d3e4:t d8f6 e1g1:t h7h6 b1c3:t g8e7 c3d5:t e7d5 e4d5:t c6e7"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f5e4 d3e4:t g8f6 f3g5:t d7d5 e4d5:t c6a5 c4b5:g c7c6 d5c6:t d8d1"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f5e4 d3e4:t g8f6 f3g5:t d7d5 e4d5:t f6d5"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f5e4 d3e4:t g8f6 f3g5:t f8c5 g5f7:g c5f2 e1f2:t f6e4 f2e3:t d8h4"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f8e7 a2a4:t a7a6"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f8e7 a2a4:t d7d6 a4a5:t a7a6 b1c3:t"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f8e7 a2a4:t d7d6 a4a5:t f5f4"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t g8f6"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t d7d5"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t d7d6"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t g8f6"],
        ["w","Italian Rousseau","e2e4:t e7e6"],
        ["w","King's Gambit, Kieseritzky","e2e4:t c7c5"],
        ["w","King's Gambit, Kieseritzky","e2e4:t c7c6"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g b8c6"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g d7d5"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g d7d6"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t d7d5"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t f8e7"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g d7d5"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g g5g4 f3e5:t d8e7 d2d4:t d7d6 e5g4:t e7e4 d1e2:t e4e2 f1e2:t h7h5"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g g5g4 f3e5:t d8e7 d2d4:t g8f6 f1c4:t d7d5 e4d5:t b8d7 c1f4:t d7e5"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g g5g4 f3e5:t f8g7 d2d4:t d7d6 e5f7:g e8f7 f1c4:g f7e8 b1c3:t"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g g5g4 f3e5:t f8g7 d2d4:t g8f6"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g g5g4 f3e5:t g8f6 f1c4:t b8c6 d2d4:t d7d5 e4d5:t c6e5 d4e5:t d8e7"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g g5g4 f3e5:t g8f6 f1c4:t d7d5 e4d5:t f8d6 d2d4:t e8g8 c1f4:t f6h5"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g g5g4 f3e5:t g8f6 f1c4:t d7d5 e4d5:t f8d6 d2d4:t f6h5 e1g1:t e8g8"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g g5g4 f3e5:t g8f6 f1c4:t d7d5 e4d5:t f8g7 d2d4:t e8g8 c1f4:t f6d5"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g8f6"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e6"],
        ["w","King's Gambit, Muzio","e2e4:t c7c5"],
        ["w","King's Gambit, Muzio","e2e4:t c7c6"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x b8c6"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x d7d5"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x d7d6"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t d7d5"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t d7d6"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t f8e7"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t g7g5 f1c4:x b8c6 d2d4:t f8g7 h2h4:t h7h6 h4g5:g h6g5 h1h8:t g7h8 e4e5:t d7d5"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t g7g5 f1c4:x b8c6 d2d4:t g5g4 c1f4:g g4f3 d1f3:t d8h4 f4g3:x h4f6 f3f6:t g8f6"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t g7g5 f1c4:x f8g7 b1c3:t"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t g7g5 f1c4:x g5g4 e1g1:t d7d5 e4d5:t f8g7 d1e2:t g8e7 f3e5:t e8g8 b1c3:t c7c6"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t g7g5 f1c4:x g5g4 e1g1:t d7d5 e4d5:t g4f3 d1f3:t f8d6 d2d4:t g8e7 c1f4:t d6f4"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t g7g5 f1c4:x g5g4 e1g1:t g4f3 d1f3:t d8f6 d2d3:t b8c6 c1f4:t d7d6 b1c3:t f6g7"],
        ["w","King's Gambit, Muzio","e2e4:t e7e6"],
        ["b","Lasker Trap","c2c4"],
        ["b","Lasker Trap","d2d4 d7d5:t c1f4"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g b1c3"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g c4d5"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t b1d2"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t e2e3 f8b4:t b1d2 d4e3:t f2e3 d8h4:t g2g3 h4e4:t g1f3 b8c6:t a2a3 b4d2:t"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t e2e3 f8b4:t c1d2 d4e3:t d2b4"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t e2e3 f8b4:t c1d2 d4e3:t f2e3 b4d2:t d1d2 d8d2:t b1d2 b8c6:t g1f3 c8d7:t"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t e2e3 f8b4:t e1e2 c8e6:t b2b3 c7c5:t a2a3 b4a5:t b3b4 e6c4:x e2e1 c4f1:t"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t e2e3 f8b4:t e1e2 c8e6:t d1d3 b8c6:t g1f3 d4e3:t c1e3 d8d3:t e2d3 e8c8:t"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g2g3 b8c6:t b1d2"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g2g3 b8c6:t g1f3 f8b4:g b1d2 a7a5:t"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g2g3 b8c6:t g1f3 f8b4:g c1d2"],
        ["b","Lasker Trap","d2d4 d7d5:t e2e3"],
        ["b","Lasker Trap","d2d4 d7d5:t g1f3"],
        ["b","Lasker Trap","e2e4"],
        ["b","Lasker Trap","g1f3"],
        ["b","Latvian Gambit","d2d4"],
        ["b","Latvian Gambit","e2e3"],
        ["b","Latvian Gambit","e2e4 e7e5:t b1c3 g8f6:t d2d4"],
        ["b","Latvian Gambit","e2e4 e7e5:t b1c3 g8f6:t f1c4"],
        ["b","Latvian Gambit","e2e4 e7e5:t b1c3 g8f6:t g1f3 b8c6:t d2d4 e5d4:t c3d5"],
        ["b","Latvian Gambit","e2e4 e7e5:t b1c3 g8f6:t g1f3 b8c6:t d2d4 e5d4:t f3d4 f8b4:t d4c6 b4c3:x b2c3 b7c6:t f1d3 e8g8:t e1g1 f8e8:t"],
        ["b","Latvian Gambit","e2e4 e7e5:t b1c3 g8f6:t g1f3 b8c6:t d2d4 e5d4:t f3d4 f8b4:t f2f3 e8g8:t d4c6 b4c3:t"],
        ["b","Latvian Gambit","e2e4 e7e5:t b1c3 g8f6:t g1f3 b8c6:t f1b5 c6d4:t f3d4 e5d4:t c3d5 f6d5:t e4d5 d8e7:t d1e2 a7a6:t b5d3 e7e2:t"],
        ["b","Latvian Gambit","e2e4 e7e5:t b1c3 g8f6:t g1f3 b8c6:t f1b5 c6d4:t f3d4 e5d4:t e4e5 d4c3:t e5f6 c3d2:g c1d2 d8f6:t e1g1 f6d6:t"],
        ["b","Latvian Gambit","e2e4 e7e5:t b1c3 g8f6:t g1f3 b8c6:t f1b5 c6d4:t f3e5 d8e7:t e5f3 d4b5:t c3b5 e7e4:t e1f1 e4c4:t d1e2 c4e2:t"],
        ["b","Latvian Gambit","e2e4 e7e5:t d1h5"],
        ["b","Latvian Gambit","e2e4 e7e5:t d2d4"],
        ["b","Latvian Gambit","e2e4 e7e5:t g1f3"],
        ["b","Latvian Gambit","g1f3"],
        ["w","Legal Trap","e2e4:t c7c5"],
        ["w","Legal Trap","e2e4:t c7c6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t b8c6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d5"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t b8c6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t b8c6 h2h3:t g4e6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t b8c6 h2h3:t g4f3 d1f3:t d8d7 c3e2:t g8f6 e1g1:t"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t b8c6 h2h3:t g4f3 d1f3:t g8f6 c3d5:t c6d4 d5f6:t d8f6 f3f6:t g7f6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t g7g6 f3e5:t d6e5 d1g4:t b8c6 d2d3:t c6d4 g4g3:t f8d6 e1d1:t g8f6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t g7g6 f3e5:t d6e5 d1g4:t g8f6 g4f3:t d8e7 c3d5:t f6d5 c4d5:t c7c6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t g7g6 f3e5:t g4d1"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t g7g6 f3e5:t g4e6 c4e6:t d6e5 e6d5:t c7c6 d5b3:t g8f6 f2f4:t f6h5"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t g7g6 f3e5:t g4e6 c4e6:t f7e6 e5f3:t g8f6 d2d4:t f8g7 f3g5:t d8e7"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t g8f6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t f8e7"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t g8f6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t g8f6"],
        ["w","Legal Trap","e2e4:t e7e6"],
        ["b","Marshall Attack","d2d4"],
        ["b","Marshall Attack","e2e3"],
        ["b","Marshall Attack","e2e4 e7e5:t b1c3"],
        ["b","Marshall Attack","e2e4 e7e5:t d1h5"],
        ["b","Marshall Attack","e2e4 e7e5:t d2d4"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t d2d4"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5a4 g8f6:t b1c3"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5a4 g8f6:t d2d4 c6d4:t f3d4 e5d4:t e4e5 f6e4:t d1d4 e4c5:t b1c3 b7b5:t"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5a4 g8f6:t d2d4 c6d4:t f3e5 d8e7:t"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5a4 g8f6:t e1g1 f8e7:t b1c3 b7b5:t a4b3 d7d6:t c3d5 c6a5:t d5e7 d8e7:t"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5a4 g8f6:t e1g1 f8e7:t d2d4 c6d4:t f3d4 e5d4:t e4e5 f6e4:t d1g4 e4g5:t"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5a4 g8f6:t e1g1 f8e7:t f1e1 b7b5:t a4b3 e8g8:t c2c3 d7d5:t d2d4 d5e4:t"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5a4 g8f6:t e1g1 f8e7:t f1e1 b7b5:t a4b3 e8g8:t c2c3 d7d5:t e4d5 f6d5:t"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5a4 g8f6:t e1g1 f8e7:t f1e1 b7b5:t a4b3 e8g8:t d2d4 c6d4:t f3d4 e5d4:t"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5c4"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5c6"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1c4"],
        ["b","Marshall Attack","g1f3"],
        ["w","Max Lange Attack","e2e4:t c7c5"],
        ["w","Max Lange Attack","e2e4:t c7c6"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t d7d6"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8e7"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 d2d4:g d7d6 f3g5:t d6d5 e4d5:t"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 d2d4:g e5d4 e1g1:t f6e4 f1e1:t d7d5 c4d5:t d8d5 b1c3:t d5c4 f3d2:t c4a6"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 d2d4:g e5d4 e1g1:t f8c5 e4e5:t d7d5 e5f6:t d5c4 f1e1:t c8e6 f3g5:t d8d5"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 d2d4:g e5d4 e1g1:t f8c5 e4e5:t d7d5 e5f6:t d5c4 f1e1:t c8e6 f3g5:t g7g6"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 d2d4:g e5d4 e1g1:t f8c5 e4e5:t d7d5 e5f6:t d5c4 f1e1:t e8f8 c1g5:t g7f6"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 d2d4:g e5d4 e1g1:t f8c5 e4e5:t f6g4 c2c3:t d4d3 c1f4:t d7d6 f4g5:g d8d7"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 d2d4:g e5d4 e1g1:t f8e7 f3d4:t c6d4 d1d4:t d7d6 c1f4:t e8g8 b1c3:t f6d7"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 d2d4:g e5d4 e1g1:t f8e7 f3d4:t d7d6 d4c6:t b7c6 b1c3:t a7a5 b2b3:t a5a4"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t d7d5"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t d7d6"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t g8f6"],
        ["w","Max Lange Attack","e2e4:t e7e6"],
        ["b","Morra Siberian line","d2d4"],
        ["b","Morra Siberian line","e2e3"],
        ["b","Morra Siberian line","e2e4 c7c5:t b1c3"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t f1c4 e7e6:t d1e2"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t f1c4 e7e6:t g1f3 d7d6:t d1e2 f8e7:t e1g1 g8f6:t"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t f1e2"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t d1b3 e7e6:t c1f4 g8f6:t e1c1 f6h5:t f4e3 c8d7:t"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t f1b5 e7e5:t d1d5 g8f6:t b5c6 b7c6:t d5c6 c8d7:t"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t f1c4 e7e6:t d1e2 f8e7:t e1g1 g8f6:t f1d1 e6e5:t"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t f1c4 e7e6:t e1g1 g8f6:t d1e2 f8e7:t f1d1 e6e5:t"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t f1c4 e7e6:t e1g1 g8f6:t h2h3 f8e7:t d1e2 e8g8:t"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t g1f3"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t d1d4"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t g1e2"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t g1f3"],
        ["b","Morra Siberian line","e2e4 c7c5:t f1e2"],
        ["b","Morra Siberian line","e2e4 c7c5:t g1f3"],
        ["b","Morra Siberian line","g1f3"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t a7a6 e1g1:t e7e6 d1e2:t f8e7 f1d1:t c8d7"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t e7e6 d1e2:t f8e7 e1g1:t g8f6 f1d1:t e6e5"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t g8f6 e1g1:g c8g4 d1b3:t g4e6 c4e6:t f7e6"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t g8f6 e1g1:g e7e6 d1e2:t f8e7 f1d1:t e6e5"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t b8c6 g1f3:t e7e6 f1e2:t d7d6 e1g1:t f8e7 d1b3:t g8f6 f1d1:t d8c7"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t b8c6 g1f3:t e7e6 f1e2:t f8e7 d1a4:t d7d6 e4e5:t d6e5 f3e5:t c8d7"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t b8c6 g1f3:t g8f6 e4e5:t f6g4 d1e2:t"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t d7d6"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t e7e6"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d7d5"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g g8f6"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t e7e6"],
        ["w","Morra, Siberian trap","e2e4:t c7c6"],
        ["w","Morra, Siberian trap","e2e4:t e7e5"],
        ["w","Morra, Siberian trap","e2e4:t e7e6"],
        ["b","Poisoned Pawn Najdorf","c2c4"],
        ["b","Poisoned Pawn Najdorf","d2d4"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t b1c3"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t f1e2"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1e2"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t a2a4"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t b1a3"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t b1c3"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t d1d4"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f1b5"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f3d4 g8f6:t b1c3 a7a6:t c1e3 e7e5:t d4b3 f6g4:t f1c4 g4e3:t f2e3 f8e7:t"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f3d4 g8f6:t b1c3 a7a6:t c1g5 e7e6:t d1d2 b7b5:t f2f3 h7h6:t g5e3 c8b7:t"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f3d4 g8f6:t b1c3 a7a6:t c1g5 e7e6:t f2f4 d8b6:t d1d2 b6b2:t a1b1 b2a3:t"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f3d4 g8f6:t b1c3 a7a6:t c1g5 e7e6:t f2f4 d8b6:t g5f6 g7f6:t d1d2 b6b2:t"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f3d4 g8f6:t b1c3 a7a6:t f1e2 e7e5:t d4b3 f8e7:t c1e3 c8e6:t c3d5 f6d5:t"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f3d4 g8f6:t f1b5"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f3d4 g8f6:t f1d3 b8c6:t c1e3"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f3d4 g8f6:t f1d3 b8c6:t d4c6 b7c6:t e1g1 g7g6:t b2b3 f8g7:t"],
        ["b","Poisoned Pawn Najdorf","g1f3"],
        ["w","Ponziani trap","e2e4:t c7c5"],
        ["w","Ponziani trap","e2e4:t c7c6"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g d7d5 d1a4:t c8d7 e4d5:t c6d4 a4d1:t d4f3 d1f3:t g8f6 f1c4:t e5e4 f3e2:t f8d6"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g d7d5 d1a4:t f7f6"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g d7d5 d1a4:t g8f6 f3e5:t f6e4 e5c6:t b7c6 a4c6:t c8d7 c6d5:t e4f6 d5f3:t f8d6"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g d7d5 d1a4:t g8f6 f3e5:t f6e4 e5c6:t d8d7 d2d3:t e4f6 g2g3:t f8d6 f1g2:t e8g8"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g d7d5 d1a4:t g8f6 f3e5:t f8d6 e5c6:t b7c6 d2d4:t f6e4 a4c6:t c8d7 c6d5:t e8g8"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g f7f5"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g g8e7"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g g8f6 d2d4:t e5d4"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g g8f6 d2d4:t f6e4 f1d3:t d7d5 f3e5:t c6e5"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g g8f6 d2d4:t f6e4 f1d3:t d7d5 f3e5:t d8f6 d3e4:g d5e4 e5c6:t"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g g8f6 d2d4:t f6e4 f1d3:t f7f5"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t d7d5"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t d7d6"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t g8f6"],
        ["w","Ponziani trap","e2e4:t e7e6"],
        ["w","Queen's Gambit trap","d2d4:t c7c6"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t c7c5"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t c7c6"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t b7b5 a2a4:t a7a6"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t b7b5 a2a4:t b5b4 d1f3:t c7c6 f1c4:t e7e6 g1e2:t g8f6 e1g1:t f8e7 e3e4:t e8g8"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t b7b5 a2a4:t b5b4 d1f3:t c7c6 f1c4:t g8f6 g1e2:t e7e6 e3e4:t"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t b7b5 a2a4:t c7c6 a4b5:t c6b5"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t b7b5 a2a4:t c7c6 a4b5:t e7e6 f1c4:t f8e7 g1f3:t g8f6 d1e2:t c8b7 c1d2:t e8g8"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t b7b5 a2a4:t c7c6 a4b5:t e7e6 f1c4:t g8f6 g1f3:t f8e7 d1e2:t c8b7 c1d2:t e8g8"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t b7b5 a2a4:t c7c6 a4b5:t g8f6 f1c4:t c8d7 b5c6:t d7c6 g1f3:t e7e6 e1g1:t b8d7"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t b7b5 a2a4:t c7c6 a4b5:t g8f6 f1c4:t e7e6 g1f3:t f8e7 e1g1:t c8b7 d1e2:t e8g8"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t c7c5"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t e7e6"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t g8f6"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t e7e6"],
        ["w","Queen's Gambit trap","d2d4:t e7e6"],
        ["w","Queen's Gambit trap","d2d4:t g8f6"],
        ["b","Scandinavian Gambit","c2c4"],
        ["b","Scandinavian Gambit","d2d4"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g d2d3"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4 f6d5:t c2c4"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4 f6d5:t f1e2"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4 f6d5:t g1f3 g7g6:t c2c4 d5b6:t b1c3 f8g7:t h2h3 c7c5:t d4d5 e7e6:t c1e3 e8g8:t"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4 f6d5:t g1f3 g7g6:t c2c4 d5b6:t c4c5 b6d5:t f1c4 f8g7:t b1c3 c7c6:t e1g1 c8e6:t"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4 f6d5:t g1f3 g7g6:t f1c4 d5b6:t c4b3 f8g7:t a2a4 a7a5:t e1g1 c7c5:t d4c5 d8d1:t"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4 f6d5:t g1f3 g7g6:t f1c4 d5b6:t c4b5 c7c6:t b5e2 f8g7:t e1g1 e8g8:t a2a4 c8f5:t"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4 f6d5:t g1f3 g7g6:t f1c4 d5b6:t c4d3 f8g7:t e1g1 b8c6:t c2c3 e8g8:t a2a4 e7e5:t"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4 f6d5:t g1f3 g7g6:t h2h3"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t f1b5"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t f1e2"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t g1f3"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4e5"],
        ["b","Scandinavian Gambit","g1f3"],
        ["b","Schliemann Gambit","c2c4"],
        ["b","Schliemann Gambit","d2d4"],
        ["b","Schliemann Gambit","e2e4 e7e5:t b1c3"],
        ["b","Schliemann Gambit","e2e4 e7e5:t d2d4"],
        ["b","Schliemann Gambit","e2e4 e7e5:t f1e2"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t b1c3"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t d2d4"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5 f7f5:t b1c3 f5e4:t b5c6 d7c6:g c3e4 c8f5:t e4g3 f5g4:t d1e2 f8d6:t h2h3 g4f3:t"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5 f7f5:t b1c3 f5e4:t c3e4 d7d5:t e4c3 c8g4:t h2h3 g4f3:t d1f3 g8f6:t e1g1 f8e7:t"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5 f7f5:t b1c3 f5e4:t c3e4 d7d5:t e4g3 e5e4:t f3e5 d8d6:t b5c6 b7c6:t d2d4 g8f6:t"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5 f7f5:t b1c3 f5e4:t c3e4 d7d5:t f3e5 d5e4:t e5c6 d8g5:t c6d4 c7c6:t b5f1 g5e5:t"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5 f7f5:t b1c3 f5e4:t c3e4 d7d5:t f3e5 d5e4:t e5c6 d8g5:t d1e2 g8f6:t f2f4 g5h4:g"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5 f7f5:t b5c6"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5 f7f5:t d2d4 f5e4:t b5c6"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5 f7f5:t d2d4 f5e4:t f3e5 c6e5:t"],
        ["b","Schliemann Gambit","g1f3"],
        ["w","Scotch Gambit","e2e4:t c7c5"],
        ["w","Scotch Gambit","e2e4:t c7c6"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t c6d4"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t d7d5"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t d7d6"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t d7d6"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t f8b4"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t g8f6 e4e5:t d7d5 c4b5:t f6d7 e1g1:t f8e7 b5c6:t b7c6 f3d4:t d7e5"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t g8f6 e4e5:t d7d5 c4b5:t f6e4 f3d4:t c8d7 b5c6:t b7c6 b1d2:g e4f2"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t g8f6 e4e5:t d7d5 c4b5:t f6e4 f3d4:t f8c5 d4c6:t c5f2 e1f1:t d8h4"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t g8f6 e4e5:t d7d5 c4b5:t f6g8 f3d4:t g8e7 c1g5:t c8d7 b5c6:t b7c6"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t g8f6 e4e5:t f6e4 c4d5:t e4c5 e1g1:t f8e7 f3d4:t e8g8 d5c6:g d7c6"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t g8f6 e4e5:t f6e4 c4d5:t f8b4 c2c3:t d4c3 e1g1:t c3b2 c1b2:t e4c5"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t g8f6 e4e5:t f6g4 e1g1:t d7d6 c1g5:t"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t g8f6 e4e5:t f6g4 e1g1:t f8b4"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t d7d5"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t d7d6"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t g8f6"],
        ["w","Scotch Gambit","e2e4:t e7e6"],
        ["b","Siberian Trap","d2d4"],
        ["b","Siberian Trap","e2e3"],
        ["b","Siberian Trap","e2e4 c7c5:t b1c3"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t f1c4 e7e6:t d1e2 g8e7:t c1e3 a7a6:t a2a4 e7g6:t f2f4 d8a5:t"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t f1c4 e7e6:t g1f3 d7d6:t d1e2 f8e7:t e1g1 g8f6:t f1d1 e6e5:t"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t f1e2"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t d1b3 e7e6:t c1f4 g8f6:t e1c1 f6h5:t f4e3 c8d7:t"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t f1b5 e7e5:t d1d5 g8f6:t b5c6 b7c6:t d5c6 c8d7:t"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t f1c4 g8f6:t e1g1"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t f1c4 g8f6:t e4e5 d6e5:g d1d8 e8d8:t f3g5 d8e8:x"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t g1f3"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t d1d4"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t g1e2"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t g1f3"],
        ["b","Siberian Trap","e2e4 c7c5:t f1e2"],
        ["b","Siberian Trap","e2e4 c7c5:t g1f3"],
        ["b","Siberian Trap","g1f3"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t a7a6 e1g1:t g8f6 c4d5:t c8d7 c1f4:t e7e6"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t e7e6 e1g1:t f8e7 d1e2:t g8f6 f1d1:t e6e5"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t e7e6 e1g1:t g8f6 d1e2:t f8e7 f1d1:t c8d7"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t e7e6 e1g1:t g8f6 d1e2:t f8e7 f1d1:t e6e5"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t e7e6 e1g1:t g8f6 d1e2:t h7h6 f1d1:t c8d7"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t g8f6 e4e5:t f6g4 e5e6:t c8e6 c4e6:t f7e6"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t e7e6 f1e2:t d7d6 b2b4:t a7a6 a1b1:t f8e7 a2a4:t g8f6"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t e7e6 f1e2:t f8e7 c1f4:t d7d6 e4e5:t d6e5 f3e5:t g8f6"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t g8f6 e4e5:t"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t d7d6"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t e7e6"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d7d5"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t e7e5"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t g8f6"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t d7d5"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t e7e6"],
        ["w","Smith-Morra Gambit","e2e4:t c7c6"],
        ["w","Smith-Morra Gambit","e2e4:t e7e6"],
        ["b","Stafford Gambit","c2c4"],
        ["b","Stafford Gambit","d2d4"],
        ["b","Stafford Gambit","e2e4 e7e5:t b1c3"],
        ["b","Stafford Gambit","e2e4 e7e5:t d2d4"],
        ["b","Stafford Gambit","e2e4 e7e5:t f1e2"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t b1c3"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t d2d4 e5d4:t e4e5 f6e4:t d1d4 d7d5:t c1e3 c7c5:t f1b5 b8c6:t d4d3 a7a6:t b5c6 b7c6:t"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t d2d4 e5d4:t e4e5 f6e4:t d1d4 d7d5:t e5d6 e4d6:t d4f4 b8c6:t b1c3 c8f5:t f1b5 d8e7:t"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t d2d4 e5d4:t e4e5 f6e4:t f3d4 f8c5:t c1e3 d7d6:t d1d3 d6e5:t d4b5 c5e3:t d3e3 f7f5:t"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t d2d4 e5d4:t e4e5 f6e4:t f3d4 f8c5:t d1g4 e4f2:x g4g7 h8f8:t b1c3 d8h4:t d4f3 h4g4:g"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t d2d4 e5d4:t f1d3 f8b4:g b1d2 d7d5:t e1g1 b4d2:t f3d2 d5e4:g"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t d2d4 e5d4:t f1d3 f8b4:g b1d2 d7d5:t e4e5"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t d2d4 e5d4:t f1d3 f8b4:g c1d2"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t f1e2"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t f3e5"],
        ["b","Stafford Gambit","g1f3"],
        ["b","Traxler Counterattack","d2d4"],
        ["b","Traxler Counterattack","e2e3"],
        ["b","Traxler Counterattack","e2e4 e7e5:t b1c3"],
        ["b","Traxler Counterattack","e2e4 e7e5:t d1h5"],
        ["b","Traxler Counterattack","e2e4 e7e5:t d2d4"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t d2d4"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1b5"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t d2d3"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t d2d4"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t f3g5 f8c5:x c4f7 e8e7:t f7b3 d8e8:t d2d3 d7d6:t g5f3 a7a5:t b3a4 e8g6:t"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t f3g5 f8c5:x c4f7 e8e7:t f7c4 d8e8:t c2c3 h7h6:t g5f3 f6e4:t d2d4 e5d4:t"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t f3g5 f8c5:x d2d4 d7d5:t c4d5 f6d5:g d4c5 d5b4:t a2a3 b4a6:t"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t f3g5 f8c5:x d2d4 d7d5:t d4c5"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t f3g5 f8c5:x g5f7 c5f2:t e1f1 d8e7:t f7h8 d7d5:t e4d5 c8g4:g c4e2 g4e2:t"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t f3g5 f8c5:x g5f7 c5f2:t e1f2 f6e4:t f2e1"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t f3g5 f8c5:x g5f7 c5f2:t e1f2 f6e4:t f2g1 d8h4:t g2g3 h4f6:x d1e1 c6d4:t"],
        ["b","Traxler Counterattack","g1f3"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t c7c5"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t c7c6"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t d7d6"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t f8c5"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t b8c6 d2d3:t c6a5 a2a3:t a5c4 d3c4:t d7d6 f2f4:t c8e6 d1e2:t e5f4 c1f4:t g7g6"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t b8c6 d2d3:t c6a5 a2a3:t a5c4 d3c4:t f8c5 f2f4:t d7d6 g1f3:t c8g4 f4e5:t d6e5"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t b8c6 d2d3:t c6a5 a2a3:t d7d6 c4a2:t a5c6 f2f4:t c8e6 a2e6:t f7e6 f4e5:t d6e5"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t b8c6 d2d3:t c6a5 a2a3:t d7d6 c4a2:t c8e6 c3d5:t a5c6 f2f4:t e5f4 c1f4:t c6e5"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t b8c6 d2d3:t f8b4 g1e2:t c6a5 a2a3:t"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t b8c6 d2d3:t f8b4 g1e2:t d7d5 e4d5:t f6d5 c4d5:t d8d5 e1g1:t d5d7 a2a3:t b4d6"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t f6e4 d1h5:t e4d6"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t f8b4"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t f8c5"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e6"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g b7b6"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t d8d5 g1f3:t d5a5 c1b2:t b8c6 a3b4:t a5b4 b2c3:t b4b6 b1a3:t"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t d8d5 g1f3:t d5a5 c1b2:t g8f6"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t d8d5 g1f3:t e7e5 c1b2:t b8c6 c2c4:t d5e6 f1d3:t g8f6 e1g1:t f8c5"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t d8d5 g1f3:t e7e5 c1b2:t c8g4 f1e2:t b8c6 h2h3:t g4f5 e1g1:t g8f6"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t d8d5 g1f3:t e7e5 c1b2:t g8f6 a3b4:t f8b4 b1c3:g b4c3 d2c3:t d5d1"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t d8d5 g1f3:t e7e6 c1b2:t b8c6 a3b4:t d5e4 f1e2:t e4b4 b2c3:t b4f4"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t d8d5 g1f3:t e7e6 c1b2:t g8f6 f1e2:t d5d8 e1g1:t b8c6 d2d4:t f8d6"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t e7e5"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t g8f6"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t e7e5"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t e7e6"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t g8f6"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g d7d5"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g e7e5"],
        ["w","Wing Gambit","e2e4:t c7c6"],
        ["w","Wing Gambit","e2e4:t e7e6"]
    ];
    // </book>

    const gambits = (() => {
        let built = null;
        const KEY = (board, turn) => board.join('') + turn;
        /** "e2e4:t c7c5" -> [{uci: 'e2e4', kind: 't'}, {uci: 'c7c5', kind: ''}] */
        function parseMoves(moves) {
            const out = [];
            for (const tok of String(moves || '').split(' ')) {
                if (!tok) continue;
                const i = tok.indexOf(':');
                out.push({uci: i >= 0 ? tok.slice(0, i) : tok, kind: i >= 0 ? tok.slice(i + 1) : ''});
            }
            return out;
        }
        /** Adds one line to the book. It fills the positions, the opening name and the moves of the side that plays it. */
        function addLine(st, side, name, moves) {
            st.lines++;
            const toks = parseMoves(moves);
            const li = st.parsed.length;
            let board = START_BOARD.slice(), turn = 'w';
            for (let i = 0; i < toks.length; i++) {
                const tk = toks[i];
                const k = KEY(board, turn);
                st.posSet.add(k);
                if (!st.nameAt.has(k)) st.nameAt.set(k, name);
                let lst = st.pass.get(k);
                if (!lst) st.pass.set(k, lst = []);
                lst.push({line: li, at: i});
                if (tk.kind && turn === side) {
                    let arr = st.map.get(k);
                    if (!arr) st.map.set(k, arr = []);
                    if (!arr.some((x) => x.move === tk.uci && x.name === name)) {      // the same move can belong to several openings: one entry for each
                        arr.push({move: tk.uci, name, kind: tk.kind});
                        st.entries++;
                    }
                }
                board = applyUci(board, tk.uci);
                turn = other(turn);
            }
            const end = KEY(board, turn);
            st.posSet.add(end);
            if (!st.nameAt.has(end)) st.nameAt.set(end, name);
            let lst = st.pass.get(end);
            if (!lst) st.pass.set(end, lst = []);
            lst.push({line: li, at: toks.length});
            st.parsed.push({side, name, toks});
        }
        function build() {
            const st = {map: new Map(), posSet: new Set(), nameAt: new Map(), pass: new Map(), parsed: [], lines: 0, entries: 0};
            for (const [side, name, moves] of GAMBIT_DATA) addLine(st, side, name, moves);
            built = st;
        }
        const ensure = () => { if (!built) build(); };
        const unique = (arr) => {
            const seen = new Set();
            const out = [];
            for (const x of arr) {
                if (seen.has(x.move)) continue;
                seen.add(x.move);
                out.push(x);
            }
            return out;
        };
        return {
            /** The book moves for the side to move; mode 1 (Traps) uses only the moves that cost next to nothing, mode 2 all of them.
             *  `pick` = one opening name from names(): only the lines of that opening are used (empty = the whole book). */
            candidates(board, turn, mode, pick) {
                if (!mode) return [];
                ensure();
                let arr = built.map.get(KEY(board, turn)) || [];
                arr = unique(pick ? arr.filter((x) => x.name === pick) : arr);
                return mode >= 2 ? arr : arr.filter((x) => x.kind === 't');
            },
            /** Every curated opening in the book with the side that plays it, sorted by name: [{name, side: 'w' | 'b'}]. */
            names() {
                ensure();
                const seen = new Set(), out = [];
                for (const [side, name] of GAMBIT_DATA) {
                    if (seen.has(name)) continue;
                    seen.add(name);
                    out.push({name, side});
                }
                return out.sort((a, b) => a.name.localeCompare(b.name));
            },
            /** The curated opening name of this position, or '' when no opening line passes through it. */
            openingName(board, turn) {
                ensure();
                const k = KEY(board, turn);
                const passes = built.pass.get(k);
                if (passes && passes.length > 1) {                       // several book lines pass through here: the most common opening name wins
                    const counts = new Map();
                    for (const p of passes) {
                        const nm = built.parsed[p.line] && built.parsed[p.line].name;
                        if (nm) counts.set(nm, (counts.get(nm) || 0) + 1);
                    }
                    let best = '', bestN = 0;
                    for (const [nm, c] of counts) if (c > bestN || (c === bestN && nm.length > best.length)) { best = nm; bestN = c; }
                    if (best) return best;
                }
                return built.nameAt.get(k) || '';
            },
            isBook(board, turn) {
                ensure();
                return built.posSet.has(KEY(board, turn));
            },
            stats() {
                ensure();
                const b = built;
                return {
                    lines: GAMBIT_DATA.length,
                    entries: b ? b.entries : 0,
                    positions: b ? b.posSet.size : 0
                };
            }
        };
    })();

    /**
     * Picks a book move when the live engine agrees that it is safe: it must be in the engine's list of lines, at most `tol` worse than
     * the best line, and the position must not be lost. Never when the game is already won or lost, or when the clock is low.
     * @param lines the engine's lines (best first) of this position
     * @returns {move, line, name, kind} or null
     */
    function gambitChoice(board, turn, mode, lines, rnd, pick) {
        const cands = gambits.candidates(board, turn, mode, pick);
        if (!cands.length || !lines || !lines.length) return null;
        const top = lineScore(lines[0]);
        if (top >= 400 || top <= -200) return null;
        const tol = mode >= 2 ? 110 : 30, floor = mode >= 2 ? -120 : -60;
        const ok = [];
        for (const c of cands) {
            const l = lines.find((x) => x.move === c.move);
            if (!l) continue;
            const sc = lineScore(l);
            if (top - sc <= tol && sc >= floor) ok.push({move: c.move, line: l, name: c.name, kind: c.kind, sc});
        }
        if (!ok.length) return null;
        return ok[Math.floor((rnd || Math.random)() * ok.length)];
    }

    // ====================================================================== Patricia 5.1 host (WebAssembly "reactor" module)
    /**
     * Runs the Patricia WebAssembly module (built by userscript/engines/build-patricia-wasm.sh). Self-contained on purpose: its text is
     * also put into a Web Worker, so it must not use anything from the outside.
     * @param bytes ArrayBuffer of patricia-5.1.wasm
     * @param emit  called with every line the engine prints
     * @returns Promise of {send(lines)}: gives the engine UCI lines and returns after it has answered them (a "go" is answered
     *          completely before send() returns, the search runs inside it)
     */
    function makePatricia(bytes, emit) {
        let mem = null;
        const stdin = [];
        let cur = null, curPos = 0;
        let outBuf = '';
        const te = new TextEncoder(), td = new TextDecoder();
        const view = () => new DataView(mem.buffer);
        const wasi = {
            environ_sizes_get(a, b) { const v = view(); v.setUint32(a, 0, true); v.setUint32(b, 0, true); return 0; },
            environ_get() { return 0; },
            clock_time_get(id, prec, out) { const t = BigInt(Math.round((typeof performance !== 'undefined' ? performance.timeOrigin + performance.now() : Date.now()) * 1e6)); view().setBigUint64(out, t, true); return 0; },
            fd_close() { return 0; },
            fd_fdstat_get(fd, out) { const v = view(); v.setUint8(out, fd <= 2 ? 2 : 4); v.setUint16(out + 2, 0, true); v.setBigUint64(out + 8, 0n, true); v.setBigUint64(out + 16, 0n, true); return 0; },
            fd_seek() { return 70; },
            fd_read(fd, iovs, n, nread) {
                const v = view(); let total = 0;
                if (fd !== 0) { v.setUint32(nread, 0, true); return 0; }
                for (let i = 0; i < n; i++) {
                    const ptr = v.getUint32(iovs + i * 8, true), len = v.getUint32(iovs + i * 8 + 4, true);
                    let got = 0;
                    while (got < len) {
                        if (!cur || curPos >= cur.length) { cur = stdin.length ? stdin.shift() : null; curPos = 0; if (!cur) break; }
                        const k = Math.min(len - got, cur.length - curPos);
                        new Uint8Array(mem.buffer, ptr + got, k).set(cur.subarray(curPos, curPos + k));
                        got += k; curPos += k;
                    }
                    total += got;
                    if (got < len) break;
                }
                v.setUint32(nread, total, true);
                return 0;                                   // 0 bytes = end of input: the UCI loop returns
            },
            fd_write(fd, iovs, n, nwritten) {
                const v = view(); let total = 0;
                for (let i = 0; i < n; i++) {
                    const ptr = v.getUint32(iovs + i * 8, true), len = v.getUint32(iovs + i * 8 + 4, true);
                    if (fd === 1 || fd === 2) outBuf += td.decode(new Uint8Array(mem.buffer, ptr, len));
                    total += len;
                }
                v.setUint32(nwritten, total, true);
                let p;
                while ((p = outBuf.indexOf('\n')) >= 0) { const line = outBuf.slice(0, p).replace(/\r$/, ''); outBuf = outBuf.slice(p + 1); if (line) emit(line); }
                return 0;
            },
            proc_exit(code) { throw new Error('the engine stopped (' + code + ')'); },
            random_get(ptr, len) { const a = new Uint8Array(mem.buffer, ptr, len); for (let i = 0; i < len; i++) a[i] = (Math.random() * 256) | 0; return 0; }
        };
        return WebAssembly.instantiate(bytes, {wasi_snapshot_preview1: wasi}).then((r) => {
            const ex = r.instance.exports;
            mem = ex.memory;
            if (ex._initialize) ex._initialize();
            ex.patricia_init();
            return {
                send(lines) {
                    for (const l of lines) stdin.push(te.encode(l + '\n'));
                    ex.patricia_run();
                    if (outBuf) { emit(outBuf); outBuf = ''; }
                }
            };
        });
    }


    // ====================================================================== settings
    const DEFAULTS = {
        enabled: true, side: 'auto', thinkLevel: 2, rating: 'auto', human: false, aggressive: false, fastMate: true, avoidDraws: false, three: true, block: 0, lineShown: true, automove: false,
        autoDelay: 500,
        gambit: 1, gambitName: '', predict: true, hideArrows: true, deviceMode: 'auto',
        sound: false, opening: false,
        // hidden features: off by default and their buttons are not shown in the window
        tablebase: false, danger: false, safeMode: false, openingReplies: false, oppProfile: false, smartClock: false, brilliantMode: false, evalBar: false, premoveHint: false,
        siteAdapters: false, coachNotes: false,
        hideDebug: true, x: null, y: 60, collapsed: false, features: true, shown: {}
    };
    const THINK_MS = [250, 1000, 3000, 8000];
    const THINK_NAMES = ['Instant', 'Fast', 'Normal', 'Deep'];
    const BLOCK_NAMES = ['OFF', 'On', 'Black'];
    const GAMBIT_NAMES = ['OFF', 'Traps'];
    const RATING_CYCLE = ['auto', '800', '1200', '1600', '2000', '2400'];
    const DEVICE_MODES = ['auto', 'pc', 'mobile'];
    const SF_NAME = 'Stockfish 19', SF_FULL_NAME = 'Stockfish 19 (full)', PAT_NAME = 'Patricia 5.1';
    const SF_FILES = [                                                 // unpkg first: jsDelivr refuses the npm stockfish package (over its 150 MB package size limit)
        ['https://unpkg.com/stockfish@19.0.2/bin/stockfish-19-lite-single.js', 'https://unpkg.com/stockfish@19.0.2/bin/stockfish-19-lite-single.wasm'],
        ['https://cdn.jsdelivr.net/npm/stockfish@19.0.2/bin/stockfish-19-lite-single.js', 'https://cdn.jsdelivr.net/npm/stockfish@19.0.2/bin/stockfish-19-lite-single.wasm'],
        ['https://raw.githubusercontent.com/hhhhhahajnzannzj/chess-helper/main/userscript/engines/stockfish-19-lite-single.js', 'https://raw.githubusercontent.com/hhhhhahajnzannzj/chess-helper/main/userscript/engines/stockfish-19-lite-single.wasm']
    ];
    const SF_FULL_FILES = [                                            // the same full Stockfish 19 build chess.com offers (about 95 MB)
        ['https://unpkg.com/stockfish@19.0.2/bin/stockfish-19-single.js', 'https://unpkg.com/stockfish@19.0.2/bin/stockfish-19-single.wasm'],
        ['https://cdn.jsdelivr.net/npm/stockfish@19.0.2/bin/stockfish-19-single.js', 'https://cdn.jsdelivr.net/npm/stockfish@19.0.2/bin/stockfish-19-single.wasm']
    ];
    const REPO = 'hhhhhahajnzannzj/chess-helper';

    const PAT_FILES = [
        'https://raw.githubusercontent.com/' + REPO + '/main/userscript/engines/patricia-5.1.wasm',
        'https://cdn.jsdelivr.net/gh/' + REPO + '@main/userscript/engines/patricia-5.1.wasm',
        'https://raw.githubusercontent.com/' + REPO + '/human-like/userscript/engines/patricia-5.1.wasm',
        'https://cdn.jsdelivr.net/gh/' + REPO + '@human-like/userscript/engines/patricia-5.1.wasm'
    ];
    const CLOUD_EVAL = 'https://lichess.org/api/cloud-eval';

    const store = {
        get(k, d) {
            try {
                if (typeof GM_getValue === 'function') return GM_getValue(k, d);
            } catch (e) { /* use the page storage */ }
            try {
                const v = localStorage.getItem('chess-helper-' + k);
                return v === null ? d : JSON.parse(v);
            } catch (e) {
                return d;
            }
        },
        set(k, v) {
            try {
                if (typeof GM_setValue === 'function') {
                    GM_setValue(k, v);
                    return;
                }
            } catch (e) { /* use the page storage */ }
            try {
                localStorage.setItem('chess-helper-' + k, JSON.stringify(v));
            } catch (e) { /* nothing to do */ }
        }
    };
    const settings = {};
    for (const k of Object.keys(DEFAULTS)) {
        let v = store.get(k, DEFAULTS[k]);
        if (typeof v !== typeof DEFAULTS[k] && DEFAULTS[k] !== null) v = DEFAULTS[k];
        settings[k] = v;
    }
    if (store.get('thinkLevel', null) === null) {                       // from version 2.1 and older: Fast/Normal/Deep were 0/1/2, Instant is new at 0
        const old = store.get('think', null);
        if (typeof old === 'number' && old >= 0 && old <= 2) settings.thinkLevel = old + 1;
    }
    // Auto move is remembered like every other switch; it starts OFF only on the very first run.
    // Auto move delay: an older version stored only milliseconds (a number); that still works, and the box shows it as seconds.
    const save = (k, v) => {
        settings[k] = v;
        store.set(k, v);
    };
    if (!store.get('autoDelayV291', false)) {                           // 2.9.1: the "Human" delay is gone and the default is 0.5 s
        if (store.get('autoDelayHuman', false) || settings.autoDelay === 300) save('autoDelay', 500);
        save('autoDelayHuman', false);
        save('autoDelayV291', true);
    }

    /** The chess website of this page: 'chess.com', 'lichess.org' or 'other' (from the address, or the board's own elements). */
    function detectSiteKind(host, chessComDom, lichessDom) {
        const h = String(host || '').toLowerCase();
        if (/(^|\.)chess\.com$/.test(h) || chessComDom) return 'chess.com';
        if (/(^|\.)lichess\.org$/.test(h) || lichessDom) return 'lichess.org';
        return 'other';
    }
    function siteKind() {
        let cc = false, li = false;
        try { cc = !!document.querySelector('wc-chess-board, chess-board'); } catch (e) { /* no document */ }
        try { li = !!document.querySelector('cg-board, .cg-wrap'); } catch (e) { /* no document */ }
        return detectSiteKind((typeof location !== 'undefined' && location.hostname) || '', cc, li);
    }

    /** "mobile" or "pc": phones and tablets get the mobile layout, computers the PC one. */
    function detectDevice(ua, coarse) {
        const s = String(ua || '');
        if (/Android|iPhone|iPad|iPod|Mobile|Opera Mini|IEMobile|Silk|Kindle|Windows Phone/i.test(s)) return 'mobile';
        if (coarse) return 'mobile';
        return 'pc';
    }
    function deviceKind() {
        if (settings.deviceMode === 'pc' || settings.deviceMode === 'mobile') return settings.deviceMode;
        let coarse = false;
        try {
            coarse = !!(window.matchMedia && window.matchMedia('(pointer: coarse)').matches) ||
                ((navigator.maxTouchPoints || 0) > 1 && /Macintosh/i.test(navigator.userAgent || ''));
        } catch (e) { /* no media query */ }
        return detectDevice((typeof navigator !== 'undefined' && navigator.userAgent) || '', coarse);
    }

    // ====================================================================== the engines (Stockfish 19 and Patricia 5.1 in WebAssembly)
    const unsafeWin = () => (typeof unsafeWindow !== 'undefined' && unsafeWindow) || window;
    const delay = (ms) => new Promise((r) => setTimeout(r, ms));
    const errText = (e) => String((e && (e.message || e.reason || e.type)) || e || 'unknown error').slice(0, 160);

    function gmGet(url, type, onProgress) {
        return new Promise((resolve, reject) => {
            const gm = typeof GM_xmlhttpRequest === 'function' ? GM_xmlhttpRequest
                : (typeof GM !== 'undefined' && GM && typeof GM.xmlHttpRequest === 'function' ? GM.xmlHttpRequest : null);
            if (gm) {
                try {
                    gm({
                        method: 'GET', url, responseType: type === 'text' ? 'text' : 'arraybuffer', timeout: 120000,
                        onprogress: (p) => { if (onProgress && p && p.lengthComputable) onProgress(p.loaded / p.total); },
                        onload: (r) => (r.status >= 200 && r.status < 300 && r.response ? resolve(r.response) : reject(new Error('HTTP ' + r.status + ' from ' + new URL(url).host))),
                        onerror: () => reject(new Error('network error (' + new URL(url).host + ')')),
                        ontimeout: () => reject(new Error('timeout (' + new URL(url).host + ')'))
                    });
                    return;
                } catch (e) { /* fall through to fetch */ }
            }
            fetch(url).then((r) => (r.ok ? (type === 'text' ? r.text() : r.arrayBuffer()) : Promise.reject(new Error('HTTP ' + r.status)))).then(resolve, reject);
        });
    }

    // the downloaded engine files are kept in the browser (IndexedDB of this site) so they are fetched only once per site
    const idbCache = {
        open() {
            return new Promise((resolve, reject) => {
                try {
                    const rq = indexedDB.open('chess-helper-cache', 1);
                    rq.onupgradeneeded = () => rq.result.createObjectStore('f');
                    rq.onsuccess = () => resolve(rq.result);
                    rq.onerror = () => reject(rq.error);
                } catch (e) { reject(e); }
            });
        },
        async get(key) {
            try {
                const db = await this.open();
                return await new Promise((resolve) => {
                    const rq = db.transaction('f').objectStore('f').get(key);
                    rq.onsuccess = () => resolve(rq.result || null);
                    rq.onerror = () => resolve(null);
                });
            } catch (e) { return null; }
        },
        async put(key, val) {
            try {
                const db = await this.open();
                await new Promise((resolve) => {
                    const tx = db.transaction('f', 'readwrite');
                    tx.objectStore('f').put(val, key);
                    tx.oncomplete = () => resolve();
                    tx.onerror = () => resolve();
                });
            } catch (e) { /* the cache is optional */ }
        },
        async del(key) {
            try {
                const db = await this.open();
                await new Promise((resolve) => {
                    const tx = db.transaction('f', 'readwrite');
                    tx.objectStore('f').delete(key);
                    tx.oncomplete = () => resolve();
                    tx.onerror = () => resolve();
                });
            } catch (e) { /* the cache is optional */ }
        }
    };
    try { if (navigator.storage && navigator.storage.persist) navigator.storage.persist(); } catch (e) { /* the browser decides */ }      // keep the engine files for good: the browser may not clear them to free space

    /**
     * Engine auto-update. At most every 6 hours it asks (1) engines/manifest.json of this project for a newer Patricia / Stockfish and
     * (2) the npm registry for a newer Stockfish. A newer engine is downloaded in the background and saved in the cache under the same keys
     * the normal download uses, so it starts from the next engine start on. A new Stockfish that fails to start is deleted again.
     */
    async function updateEngines() {
        try {
            if (Date.now() - Number(store.get('engCheck', 0)) < 6 * 3600 * 1000) return;
            store.set('engCheck', Date.now());
            const have = store.get('engVer', {}) || {};
            const jobs = [];
            try {
                const m = JSON.parse(await gmGet('https://raw.githubusercontent.com/' + REPO + '/main/userscript/engines/manifest.json', 'text'));
                if (m.pat && m.pat.version && m.pat.version !== (have.pat || '5.1')) jobs.push({k: 'pat', ver: m.pat.version, files: [['patricia-5.1.wasm', m.pat.wasm]]});
                if (m.sf && m.sf.version && m.sf.version !== (have.sf || '19.0.2')) jobs.push({k: 'sf', ver: m.sf.version, files: [['sf19.js', m.sf.js, 'text'], ['sf19.wasm', m.sf.wasm]]});
            } catch (e) { /* no manifest: npm below */ }
            if (!jobs.some((j) => j.k === 'sf')) {
                try {
                    const v = JSON.parse(await gmGet('https://registry.npmjs.org/stockfish/latest', 'text')).version;
                    const base = 'https://unpkg.com/stockfish@' + v + '/bin/stockfish-' + String(v).split('.')[0] + '-lite-single.';
                    if (v && v !== (have.sf || '19.0.2') && Number(String(v).split('.')[0]) >= 19) jobs.push({k: 'sf', ver: v, files: [['sf19.js', [base + 'js'], 'text'], ['sf19.wasm', [base + 'wasm']]]});
                } catch (e) { /* offline */ }
            }
            for (const j of jobs) {
                const got = [];
                for (const [key, urls, type] of j.files) {
                    let data = null;
                    for (const u of urls || []) {
                        try { data = await gmGet(u, type || 'bin'); if (data && (type === 'text' ? data.length > 1000 : data.byteLength > 100000)) break; data = null; } catch (e) { data = null; }
                    }
                    if (!data) break;
                    got.push([key, data]);
                }
                if (got.length !== j.files.length) continue;                       // a half update is never saved
                for (const [key, data] of got) await idbCache.put(key, data);
                have[j.k] = j.ver;
                store.set('engVer', have);
                if (j.k === 'sf') store.set('engSfNew', true);
            }
        } catch (e) { /* updates are a bonus */ }
    }

    /** Downloads one file from the first host that answers (with a cache). */
    async function fetchFile(key, urls, type, onProgress) {
        const hit = await idbCache.get(key);
        if (hit && (type === 'text' ? typeof hit === 'string' && hit.length > 1000 : hit.byteLength > 100000)) return hit;
        const errors = [];
        for (const u of urls) {
            try {
                const data = await gmGet(u, type, onProgress);
                if (type !== 'text' && !(data && data.byteLength > 100000)) throw new Error('empty answer from ' + new URL(u).host);
                idbCache.put(key, data);
                return data;
            } catch (e) {
                errors.push(errText(e));
            }
        }
        throw new Error('download failed: ' + errors.join('; '));
    }

    /** A UCI engine behind a "transport" {post(line), terminate(), onLine}. Analyses run one after the other. */
    class UciEngine {
        constructor(label, transport) {
            this.label = label;
            this.t = transport;
            this.waiters = [];
            this.cur = null;
            this.chain = Promise.resolve();
            this.opts = {};
            this.t.onLine = (l) => this._line(String(l));
        }

        _line(l) {
            if (l.indexOf('id name ') === 0 && !this.idName) this.idName = l.slice(8).trim();        // what the engine calls itself: shown in the debug as proof of what runs
            if (this.cur) this.cur(l);
            for (const w of this.waiters.slice()) {
                if (w.pred(l)) {
                    this.waiters.splice(this.waiters.indexOf(w), 1);
                    clearTimeout(w.timer);
                    w.resolve(l);
                }
            }
        }

        waitFor(pred, ms, what) {
            return new Promise((resolve, reject) => {
                const w = {pred, resolve};
                w.timer = setTimeout(() => {
                    this.waiters.splice(this.waiters.indexOf(w), 1);
                    reject(new Error('no answer to "' + what + '" within ' + Math.round(ms / 1000) + ' s'));
                }, ms);
                this.waiters.push(w);
            });
        }

        async init() {
            const ok = this.waitFor((l) => l === 'uciok', 20000, 'uci');
            this.t.post('uci');
            await ok;
            await this.setOption('Hash', 128);
            const ready = this.waitFor((l) => l === 'readyok', 20000, 'isready');
            this.t.post('isready');
            await ready;
        }

        async setOption(name, value) {
            if (this.opts[name] === value) return;
            this.opts[name] = value;
            this.t.post('setoption name ' + name + ' value ' + value);
        }

        get crashed() {
            return !!this.t.crashed;
        }

        abort() {
            if (this.cur) this.t.post('stop');
        }

        /** @param req {fen, movetime, depth, multipv, mate} -> {best, lines:[{multipv, cp, mate, pv, depth}], label} */
        analyze(req) {
            const run = () => {
                if (req.cancelled && req.cancelled()) {                       // the position is no longer the one that was asked about: nothing is started
                    const e = new Error('cancelled');
                    e.cancelled = true;
                    return Promise.reject(e);
                }
                return this._analyze(req);
            };
            this.chain = this.chain.then(run, run);
            return this.chain;
        }

        async _analyze(req) {
            const lines = new Map();
            let depthSeen = 0, nodes = 0, nps = 0;
            const t0 = Date.now();
            let lastInfo = 0;
            const done = new Promise((resolve) => {
                this.cur = (l) => {
                    if (l.indexOf('info ') === 0) {
                        const info = parseInfo(l);
                        if (!info || !info.pv.length) return;
                        const bound = / (lowerbound|upperbound)( |$)/.test(l);
                        const m = /\bdepth (\d+)/.exec(l);
                        info.depth = m ? Number(m[1]) : 0;
                        info.move = info.pv[0];
                        const old = lines.get(info.multipv);
                        if (bound && old) return;
                        lines.set(info.multipv, info);
                        depthSeen = Math.max(depthSeen, info.depth);
                        const mn = /\bnodes (\d+)/.exec(l), mp = /\bnps (\d+)/.exec(l);
                        if (mn && info.multipv === 1) nodes = Number(mn[1]);
                        if (mp && info.multipv === 1) nps = Number(mp[1]);
                        if (req.onInfo && info.multipv === 1 && Date.now() - lastInfo > 150) {          // live progress: the best move so far and the depth
                            lastInfo = Date.now();
                            try { req.onInfo({depth: info.depth, nodes, nps, ms: Date.now() - t0, move: info.move, cp: info.cp, mate: info.mate}); } catch (e) { /* the progress is optional */ }
                        }
                    } else if (l.indexOf('bestmove') === 0) {
                        resolve(l.split(/\s+/)[1]);
                    }
                };
            });
            try {
                await this.setOption('MultiPV', Math.max(1, req.multipv || 1));
                this.t.post('position fen ' + req.fen);
                let goCmd = req.mate ? 'go mate ' + req.mate : (req.depth ? 'go depth ' + Math.max(1, Math.min(60, Math.round(req.depth))) : 'go movetime ' + Math.max(10, Math.round(req.movetime || 1000)));
                if (req.searchmoves && req.searchmoves.length) goCmd += ' searchmoves ' + req.searchmoves.slice(0, 6).join(' ');   // deeper check of a few moves only
                this.t.post(goCmd);
                const guard = req.depth ? 900000 : ((req.movetime || 1000) + 12000);
                const best = await Promise.race([done, delay(guard).then(() => { throw new Error('the engine did not finish'); })]);
                let list = Array.from(lines.values()).sort((a, b) => a.multipv - b.multipv);
                const seenMove = new Set();
                list = list.filter((x) => { if (!x.move || seenMove.has(x.move)) return false; seenMove.add(x.move); return true; });       // the same move is never listed twice
                const mv = best && best !== '(none)' && best !== '0000' ? best : (list[0] ? list[0].move : null);
                const ms = Date.now() - t0;
                if (!mv) return {best: null, none: true, lines: [], label: this.label, depth: depthSeen, nodes, nps, ms};       // no legal move: checkmate or stalemate
                if (!list.length) list = [{multipv: 1, cp: null, mate: null, pv: [mv], move: mv, depth: 0}];   // an engine that sent no info line: the move alone
                return {best: mv, lines: list, label: this.label, depth: depthSeen, nodes, nps: nps || (ms > 0 ? Math.round(nodes * 1000 / ms) : 0), ms};
            } catch (e) {
                this.t.post('stop');
                throw e;
            } finally {
                this.cur = null;
            }
        }

        terminate() {
            try { this.t.terminate(); } catch (e) { /* closed */ }
        }
    }

    /** A Web Worker as a transport. Plain text messages are engine lines; objects are control messages of our own workers. */
    function workerTransport(worker, wrapCommand) {
        const t = {
            onLine() {},
            post(cmd) { worker.postMessage(wrapCommand ? wrapCommand(cmd) : cmd); },
            terminate() { try { worker.terminate(); } catch (e) { /* closed */ } }
        };
        worker.addEventListener('message', (e) => {
            if (typeof e.data === 'string') t.onLine(e.data);
            else if (e.data && e.data.t === 'error') {                           // the engine crashed (a WebAssembly trap): finish the waiting search at once
                t.crashed = true;
                t.onLine('info string error ' + e.data.m);
                t.onLine('bestmove (none)');
            }
        });
        worker.addEventListener('error', () => {
            t.crashed = true;
            t.onLine('bestmove (none)');
        });
        return t;
    }

    /** Waits until a Worker either says something or fails (a page's security policy shows up as an "error" event). */
    function workerAlive(worker, ms) {
        return new Promise((resolve, reject) => {
            const timer = setTimeout(() => resolve(), ms);
            worker.addEventListener('error', (e) => { clearTimeout(timer); reject(new Error('the page blocked the worker (' + errText(e) + ')')); }, {once: true});
        });
    }

    async function makeWorker(url, how) {
        if (how === 'page') {
            const W = unsafeWin().Worker;
            if (!W) throw new Error('no Worker in the page');
            return new W(url);
        }
        return new Worker(url);
    }

    /** Stockfish 19 (single thread) from unpkg/jsDelivr inside a Web Worker: the lite build (about 2 MB) or the full build (about 95 MB). */
    async function startStockfishFiles(note, label, files, keys, sizeText) {
        const errors = [];
        note('Downloading ' + label + ' (' + sizeText + ')...');
        let js, wasm;
        const dl = [];
        for (const [jsUrl, wasmUrl] of files) {
            try {
                js = await fetchFile(keys[0], [jsUrl], 'text');
                wasm = await fetchFile(keys[1], [wasmUrl], 'bin', (p) => note('Downloading ' + label + '... ' + Math.round(p * 100) + ' %'));
                break;
            } catch (e) { dl.push(errText(e)); }
        }
        if (!js || !wasm) throw new Error(dl.join(' | '));
        const wasmUrl = URL.createObjectURL(new Blob([wasm], {type: 'application/wasm'}));
        const jsUrl = URL.createObjectURL(new Blob([js], {type: 'text/javascript'})) + '#' + encodeURIComponent(wasmUrl);
        for (const how of ['script', 'page']) {
            let w = null;
            try {
                note('Starting ' + label + ' (' + how + ' worker)...');
                w = await makeWorker(jsUrl, how);
                const eng = new UciEngine(label, workerTransport(w));
                await Promise.race([workerAlive(w, 25000).then(() => new Promise(() => {})), eng.init()]);
                eng.mode = how + ' worker';
                return eng;
            } catch (e) {
                errors.push(how + ' worker: ' + errText(e));
                try { if (w) w.terminate(); } catch (e2) { /* closed */ }
            }
        }
        throw new Error(errors.join(' | '));
    }
    /**
     * The Chess Helper Android app's browser puts its own native engines (the same official Stockfish 19 and Patricia 5.1, faster than
     * WebAssembly, several threads) behind window.ChessHelperNative: no download, and the page's security policy cannot block it.
     * Anywhere else this returns null and the WebAssembly engine below is used.
     */
    async function startNativeEngine(kind, label, note) {
        const N = typeof window !== 'undefined' ? window.ChessHelperNative : null;
        if (!N) return null;
        let tr = null;
        try {
            if (!N.has(kind)) return null;
            note('Starting the built-in ' + label + ' (native)...');
            const feed = window.__chEngines || (window.__chEngines = {});
            tr = {
                onLine() {},
                post(cmd) { N.send(kind, String(cmd)); },
                terminate() { delete feed[kind]; try { N.stop(kind); } catch (e) { /* gone */ } }
            };
            feed[kind] = (l) => {
                if (l === null) {                                                // the program ended: finish the waiting search at once
                    tr.crashed = true;
                    tr.onLine('info string error the built-in engine stopped');
                    tr.onLine('bestmove (none)');
                } else tr.onLine(l);
            };
            window.__chEngLines = (list) => { for (const e of list) { const f = (window.__chEngines || {})[e[0]]; if (f) f(e[1]); } };
            if (!N.start(kind)) throw new Error('it did not start');
            const eng = new UciEngine(label, tr);
            await eng.init();
            eng.mode = 'native, built into the app';
            return eng;
        } catch (e) {
            if (tr) tr.terminate();
            return null;                                                         // the WebAssembly engine takes over
        }
    }
    const startStockfish = async (note) => {
        const nat = await startNativeEngine('sf', SF_NAME, note);
        if (nat) return nat;
        try {
            return await startStockfishFiles(note, SF_NAME, SF_FILES, ['sf19.js', 'sf19.wasm'], '2 MB');
        } catch (e) {
            if (!store.get('engSfNew', false)) throw e;                              // an updated Stockfish that does not start: forget it, the pinned one downloads again
            store.set('engSfNew', false);
            const have = store.get('engVer', {}) || {};
            delete have.sf;
            store.set('engVer', have);
            await idbCache.del('sf19.js');
            await idbCache.del('sf19.wasm');
            return startStockfishFiles(note, SF_NAME, SF_FILES, ['sf19.js', 'sf19.wasm'], '2 MB');
        }
    };
    const startStockfishFull = (note) => startStockfishFiles(note, SF_FULL_NAME, SF_FULL_FILES, ['sf19full.js', 'sf19full.wasm'], '95 MB');

    function patriciaWorkerSource() {
        return makePatricia.toString() + '\n' +
            'var P = null;\n' +
            'self.onmessage = function (e) {\n' +
            '  var d = e.data;\n' +
            '  if (d.t === "init") {\n' +
            '    makePatricia(d.bytes, function (l) { self.postMessage(l); }).then(function (p) { P = p; self.postMessage({t: "ready"}); })\n' +
            '      .catch(function (err) { self.postMessage({t: "error", m: String((err && err.message) || err)}); });\n' +
            '  } else if (d.t === "send") {\n' +
            '    try { P.send(d.lines); } catch (err) { self.postMessage({t: "error", m: String((err && err.message) || err)}); }\n' +
            '  }\n' +
            '};\n';
    }

    /** Patricia 5.1 from this project's repository: first in a Web Worker, and when the page forbids that, straight in the page. */
    async function startPatricia(note) {
        const nat = await startNativeEngine('pat', PAT_NAME, note);
        if (nat) return nat;
        note('Downloading Patricia 5.1 (6 MB, once)...');
        const bytes = await fetchFile('patricia-5.1.wasm', PAT_FILES, 'bin', (p) => note('Downloading Patricia 5.1... ' + Math.round(p * 100) + ' %'));
        const errors = [];
        const src = patriciaWorkerSource();
        for (const how of ['script', 'page']) {
            let w = null;
            try {
                note('Starting Patricia 5.1 (' + how + ' worker)...');
                const url = URL.createObjectURL(new Blob([src], {type: 'text/javascript'}));
                w = await makeWorker(url, how);
                const ready = new Promise((resolve, reject) => {
                    const timer = setTimeout(() => reject(new Error('no answer within 20 s')), 20000);
                    w.addEventListener('message', (e) => {
                        if (e.data && e.data.t === 'ready') { clearTimeout(timer); resolve(); }
                        else if (e.data && e.data.t === 'error') { clearTimeout(timer); reject(new Error(e.data.m)); }
                    });
                    w.addEventListener('error', (e) => { clearTimeout(timer); reject(new Error('the page blocked the worker (' + errText(e) + ')')); });
                });
                const copy = bytes.slice(0);
                w.postMessage({t: 'init', bytes: copy}, [copy]);
                await ready;
                const eng = new UciEngine(PAT_NAME, workerTransport(w, (cmd) => ({t: 'send', lines: [cmd]})));
                await eng.init();
                eng.mode = how + ' worker';
                return eng;
            } catch (e) {
                errors.push(how + ' worker: ' + errText(e));
                try { if (w) w.terminate(); } catch (e2) { /* closed */ }
            }
        }
        try {                                                                  // no worker allowed: run it in the page (the page is busy while it thinks)
            note('Starting Patricia 5.1 (in the page)...');
            let host = null;
            const tr = {
                onLine() {},
                post(cmd) {
                    setTimeout(() => {
                        try {
                            host.send([cmd]);
                        } catch (e) {                                          // a WebAssembly trap: the engine is gone, a new one starts next time
                            tr.crashed = true;
                            tr.onLine('info string error ' + errText(e));
                            tr.onLine('bestmove (none)');
                        }
                    }, 0);
                },
                terminate() {}
            };
            host = await makePatricia(bytes, (l) => tr.onLine(l));
            const eng = new UciEngine(PAT_NAME, tr);
            await eng.init();
            eng.mode = 'in the page (it can freeze the page for a second)';
            eng.mainThread = true;
            return eng;
        } catch (e) {
            errors.push('in the page: ' + errText(e));
        }
        throw new Error(errors.join(' | '));
    }

    /** Lichess cloud evaluation: the last resort. It only knows positions that were analysed before. */
    class CloudEngine {
        constructor() {
            this.label = 'Lichess cloud';
            this.mode = 'cloud';
        }

        async analyze(req) {
            const url = CLOUD_EVAL + '?fen=' + encodeURIComponent(req.fen) + '&multiPv=' + Math.max(1, Math.min(5, req.multipv || 1));
            const txt = await gmGet(url, 'text');
            const j = JSON.parse(typeof txt === 'string' ? txt : new TextDecoder().decode(txt));
            if (!j || !j.pvs || !j.pvs.length) throw new Error('Lichess has no stored evaluation for this position');
            const lines = j.pvs.map((p, i) => {
                const mv = String(p.moves || '').split(' ');
                return {multipv: i + 1, cp: p.mate !== undefined ? null : p.cp, mate: p.mate !== undefined ? p.mate : null, pv: mv, move: mv[0], depth: j.depth || 0};
            });
            return {best: lines[0].move, lines, label: this.label, depth: j.depth || 0};
        }

        abort() {}
    }

    /** Starts every engine at most once; remembers why one failed (the panel shows it). */
    const Engines = {
        sf: {state: 'idle', engine: null, error: '', note: '', promise: null},
        sfFull: {state: 'idle', engine: null, error: '', note: '', promise: null},
        pat: {state: 'idle', engine: null, error: '', note: '', promise: null},
        cloud: new CloudEngine(),
        onChange() {},
        get(kind) {
            const slot = this[kind];
            if (slot.promise) return slot.promise;
            slot.state = 'loading';
            const note = (n) => { slot.note = n; this.onChange(); };
            slot.promise = (kind === 'sf' ? startStockfish(note) : kind === 'sfFull' ? startStockfishFull(note) : startPatricia(note)).then((eng) => {
                slot.state = 'ready';
                slot.engine = eng;
                slot.note = 'ready (' + eng.mode + ')' + (eng.idName ? ' · the engine says: "' + eng.idName + '"' : '');
                this.onChange();
                return eng;
            }, (e) => {
                slot.state = 'failed';
                slot.error = errText(e);
                slot.note = 'could not start: ' + slot.error;
                this.onChange();
                throw e;
            });
            slot.promise.catch(() => {});
            return slot.promise;
        },
        retry(kind) {
            const slot = this[kind];
            if (slot.engine) slot.engine.terminate();
            slot.state = 'idle';
            slot.engine = null;
            slot.promise = null;
            slot.error = '';
        }
    };


    // ====================================================================== choosing the move
    const rnd = () => Math.random();
    const givesCheck = (board, uci) => {
        const mv = parseUci(uci);
        if (!mv) return false;
        const pc = board[mv.from];
        return pc !== '.' && kingAttacked(applyUci(board, uci), other(colorOf(pc)));
    };
    const toCand = (l) => ({move: l.move, cp: l.cp, mate: l.mate});

    /**
     * Asks the engines in the order of the preference; the first one that answers wins. When the wanted engine cannot start, the
     * next one answers and the panel says so.
     */
    async function runEngines(order, req, trail, sink) {
        const errors = [];
        for (const kind of order) {
            try {
                if (req.cancelled && req.cancelled()) {
                    const c = new Error('cancelled');
                    c.cancelled = true;
                    throw c;
                }
                let eng;
                if (kind === 'cloud') eng = Engines.cloud;
                else eng = await Engines.get(kind);
                const r = Object.assign({}, req);
                if (eng.mainThread) r.movetime = Math.min(r.movetime, 900);          // in the page the page itself waits for the engine
                let res;
                try {
                    res = await eng.analyze(r);
                } finally {
                    if (eng.crashed && Engines[kind] && Engines[kind].engine === eng) Engines.retry(kind);       // a crashed engine is replaced by a fresh one next time
                }
                if (res && res.none) {
                    const g = new Error('the position has no legal move');
                    g.gameOver = true;
                    throw g;
                }
                if (!res || !res.best) throw new Error('no move came back');
                if (errors.length) trail.push(errors.join(' | '));
                if (sink) {                                                              // what the person sees: which engine, how deep, how many nodes
                    sink.lines = res.lines;
                    sink.info = {engine: eng.label, kind, depth: res.depth, nodes: res.nodes, nps: res.nps, ms: res.ms};
                }
                return {res, engine: eng.label, kind};
            } catch (e) {
                if (e && (e.gameOver || e.cancelled)) throw e;
                errors.push((kind === 'sf' ? SF_NAME : kind === 'pat' ? PAT_NAME : 'Lichess cloud') + ': ' + errText(e));
            }
        }
        throw new Error(errors.join(' | '));
    }

    /**
     * @param ctx {fen, board, turn, seen: Map(positionKey -> times), meter: Meter, opts: {...settings}}
     * @returns {move, kind, note, cp, mate, engine, accuracy}
     */
    async function decide(ctx) {
        try {
            return await decideInner(ctx);
        } catch (e) {
            if (e && e.gameOver) return {move: null, gameOver: kingAttacked(ctx.board, ctx.turn) ? 'mate' : 'stalemate', kind: 'over', note: '', cp: null, mate: null, pv: null, accuracy: null, trail: []};
            throw e;
        }
    }

    /** The think time after the clock: the less time is left, the less the engine thinks (null = the clock is not known). */
    function thinkTime(base, timeLeft) {
        if (timeLeft === null || timeLeft === undefined || !(timeLeft >= 0)) return base;
        return Math.max(80, Math.min(base, Math.round(timeLeft * 1000 / 35)));
    }

    async function decideInner(ctx) {
        const o = ctx.opts, board = ctx.board;
        const low = o.timeLeft !== null && o.timeLeft !== undefined && o.timeLeft < 8;             // almost no time: the best move, as fast as possible
        let rawT = thinkTime(THINK_MS[Math.max(0, Math.min(THINK_MS.length - 1, o.think))], o.timeLeft);
        if (o.smartClock) {
            let critical = false;
            try { critical = dangerTags(board, ctx.turn, {}).danger; } catch (e) { critical = false; }
            rawT = smartClockMs(rawT, o.timeLeft, {critical});
        }
        // Auto move ON with a chosen delay: the search is fitted inside that delay, so the move is played at the chosen speed.
        // T is the TOTAL engine budget of this move; the searches below share it (main search, deeper check, boxes pass).
        // The aggressive path runs two searches in a row, so it uses a smaller part of the guard.
        let T = rawT;
        if (o.autoGuard > 0) {
            const share = (o.aggressive && !o.human) ? 0.58 : 0.95;
            T = Math.max(50, Math.min(rawT, Math.floor(o.autoGuard * share)));
        }
        const human = o.human && !low;
        const elo = human ? o.elo : 0;
        const boxOn = !!o.three && !low;
        // Smarter search: the best move comes from a narrow, deep MultiPV search; close calls get a deeper check of the top two
        // moves only; the Best / Mid / Worst boxes come from a separate, short wide (MultiPV 64) pass, so they never weaken the best move.
        const mainMs = Math.max(20, Math.round(T * (human ? 0.6 : (boxOn ? 0.64 : 0.82))));
        const checkMs = Math.max(20, Math.round(T * 0.18));
        const boxMs = Math.max(20, Math.round(T * 0.18));
        const trail = [];
        const sink = {};                                                     // the lines and the numbers (depth, nodes...) of the main analysis
        const rq = (r) => Object.assign({cancelled: ctx.cancelled, onInfo: ctx.onInfo}, r);
        const done = (move, kind, note, line, extra) => Object.assign({move, kind, note, cp: line ? line.cp : null, mate: line ? line.mate : null, pv: line && line.pv ? line.pv : null, accuracy: null, trail,
            lines: sink.lines || null, boxLines: sink.boxLines || null, info: sink.info || null}, extra || {});

        // ---- Aggressive (Patricia 5.1): her attacking move, when Stockfish agrees it is safe; otherwise a healthy check; otherwise the best move
        if (o.aggressive && !human) {
            let pat = null, sf = null;
            try {
                pat = await runEngines(['pat'], rq({fen: ctx.fen, movetime: Math.round(T * 0.6), multipv: 3}), trail);
            } catch (e) {
                trail.push('Aggressive mode: ' + errText(e));
            }
            if (pat) {
                const pm = pat.res.lines.map(toCand).filter((c) => c.mate > 0).sort((a, b) => a.mate - b.mate)[0];
                if (pm) return done(pm.move, 'mate', 'Aggressive: forced mate in ' + pm.mate + (pm.mate === 1 ? ' move!' : ' moves!'), pat.res.lines[0], {engine: pat.engine});
            }
            try {
                sf = await runEngines(pat ? ['sf'] : ['sf', 'cloud'], rq({fen: ctx.fen, movetime: Math.round(T * 0.62), multipv: Math.max(8, boxOn ? 12 : 0)}), trail, sink);
            } catch (e) {
                if (!pat) throw e;
                trail.push('Stockfish 19 could not check it: ' + errText(e));
            }
            if (sf) {
                const lines = sf.res.lines, top = lineScore(lines[0]);
                const mate = lines.map(toCand).filter((c) => c.mate > 0).sort((a, b) => a.mate - b.mate)[0];
                if (mate) return done(mate.move, 'mate', 'Forced mate in ' + mate.mate + (mate.mate === 1 ? ' move!' : ' moves!'), lines[0], {engine: sf.engine});
                const tol = top >= 300 ? 60 : 100;
                if (pat) {
                    const hit = lines.findIndex((l) => l.move === pat.res.best && lineScore(l) >= top - tol);
                    if (hit >= 0) {
                        const same = hit === 0;
                        return done(lines[hit].move, 'attack', 'Aggressive: Patricia 5.1 attacks here' + (same ? ", and Stockfish 19 agrees it is the best move" : ', and Stockfish 19 rates it safe'),
                            lines[hit], {engine: PAT_NAME + ' + ' + SF_NAME});
                    }
                }
                const ck = lines.find((l) => lineScore(l) >= top - tol && givesCheck(board, l.move));
                if (ck) return done(ck.move, 'attack', 'Aggressive: a check that keeps the position healthy', ck, {engine: sf.engine});
                return done(lines[0].move, 'best', 'Aggressive: nothing safe to attack with, so the best move', lines[0], {engine: sf.engine});
            }
            const lines = pat.res.lines;                                                   // Stockfish is not available: Patricia alone
            const ck = lines.find((l) => givesCheck(board, l.move));
            const pick = ck || lines[0];
            return done(pick.move, ck ? 'attack' : 'best', 'Aggressive: Patricia 5.1 alone (Stockfish 19 could not start)', pick, {engine: PAT_NAME});
        }

        // ---- the normal and the Human-Like paths start from the same list of candidate moves
        let bookMode = o.gambit;
        if (o.oppProfile && o.oppStyle) {                                               // opponent profile: traps vs solid moves
            if (o.oppStyle === 'traps') bookMode = 2;
            else if (o.oppStyle === 'solid') bookMode = 0;
        }
        let bookCands = (bookMode && !low) ? gambits.candidates(board, ctx.turn, bookMode, o.gambitName) : [];
        // The main search asks for only a few lines (book candidates / Human-Like / alternative moves), never 64: that keeps
        // the search deep. The Best / Mid / Worst boxes come from a separate short wide pass below.
        const multipv = Math.max(bookCands.length ? 12 : 0, human ? 8 : (low ? 1 : (o.avoidDraws ? 6 : 3)), o.brilliant && !low ? 10 : 0);
        let patMove = null;
        if (o.aggressive && !low) {                                                      // Aggressive + Human-Like: Patricia's attacking idea gets a bigger chance
            try {
                const pr = await runEngines(['pat'], rq({fen: ctx.fen, movetime: Math.round(T * (human ? 0.25 : 0.5)), multipv: 3}), trail);
                const pm = pr.res.lines.map(toCand).filter((c) => c.mate > 0).sort((x, y) => x.mate - y.mate)[0];
                if (pm) return done(pm.move, 'mate', 'Aggressive: forced mate in ' + pm.mate + (pm.mate === 1 ? ' move!' : ' moves!'), pr.res.lines[0], {engine: pr.engine});
                patMove = pr.res.best;
            } catch (e) {
                if (e && e.gameOver) throw e;
                trail.push('Aggressive mode: ' + errText(e));
            }
        }
        const got = await runEngines(['sf', 'pat', 'cloud'], rq({fen: ctx.fen, movetime: mainMs, multipv}), trail, sink);
        let lines = got.res.lines;
        let cands = lines.map(toCand);
        if (human && lines.length >= 3 && winPct(lineScore(lines[0])) >= 78 && ctx.meter.n >= 2 && ctx.meter.mean() > ACC.HIGH - 3) {
            try {                                                                      // clearly winning and too accurate so far: a wider list has room for a bigger (still safe) slip
                const wide = await runEngines(['sf', 'pat'], rq({fen: ctx.fen, movetime: Math.round(T * 0.22), multipv: Math.max(20, boxOn ? 64 : 0)}), trail, sink);
                if (wide.res.lines.length > lines.length) {
                    lines = wide.res.lines;
                    cands = lines.map(toCand);
                }
            } catch (e) {
                if (e && e.gameOver) throw e;
            }
        }
        // Smarter search: when the engine's top two moves are nearly equal (within 25 centipawns), search only those two moves
        // deeper and play the one that wins the deeper check. A shallow near-tie is where a weaker helper gets it wrong.
        let verified = false, drawNote = '';
        if (!human && lines.length >= 2 && !low && mainMs >= 80) {
            const topScore = lineScore(lines[0]), secondScore = lineScore(lines[1]);
            const gap = topScore - secondScore;
            if (lines[0].move && lines[1].move && gap >= 0 && gap <= 25 && topScore < MATE_SCORE - 50 && secondScore > -MATE_SCORE + 200) {
                try {
                    const vr = await runEngines(['sf'], rq({fen: ctx.fen, movetime: checkMs, multipv: 2, searchmoves: [lines[0].move, lines[1].move]}), trail);
                    const vl = (vr.res.lines || []).filter((l) => l && l.move && (l.cp !== null || l.mate !== null));
                    if (vl.length) {
                        const vb = vl.find((l) => l.move === vr.res.best) || vl[0];
                        if (vb && vb.move) {
                            const rest = lines.filter((l) => l.move !== vb.move);
                            lines = [vb].concat(rest);
                            cands = lines.map(toCand);
                            verified = true;
                        }
                    }
                } catch (e) {
                    if (e && e.gameOver) throw e;
                    trail.push('deeper check: ' + errText(e));
                }
            }
        }
        if (o.avoidDraws && !low && lines.length > 1) {                                   // not losing, and the best move repeats a position: play the best move that does not
            const rkey = (m) => applyUci(board, m).join('') + other(ctx.turn);
            const rep = (l) => (ctx.seen.get(rkey(l.move)) || 0) >= 1;
            const top = lineScore(lines[0]);
            if (rep(lines[0]) && top > -150) {
                const alt = lines.findIndex((l, i) => i > 0 && !rep(l) && lineScore(l) >= top - (top >= 150 ? 120 : 60));
                if (alt > 0) {
                    lines = [lines[alt]].concat(lines.filter((_, i) => i !== alt));
                    cands = lines.map(toCand);
                    drawNote = 'Draw avoided: it does not repeat the position';
                }
            }
        }
        if (boxOn) {
            // Best / Mid / Worst boxes: a short, wide pass over every legal move (it never slows the deep best-move search).
            try {
                const br = await runEngines(['sf', 'pat'], rq({fen: ctx.fen, movetime: boxMs, multipv: 64}), trail);
                if (br.res.lines && br.res.lines.length) sink.boxLines = br.res.lines;
            } catch (e) {
                if (e && e.gameOver) throw e;
            }
        }
        const mateC = cands.filter((c) => c.mate > 0).sort((a, b) => a.mate - b.mate)[0];
        if ((o.fastMate || o.aggressive) && mateC) {
            return done(mateC.move, 'mate', 'Fast checkmate: forced mate in ' + mateC.mate + (mateC.mate === 1 ? ' move!' : ' moves!'), lines[cands.indexOf(mateC)], {engine: got.engine});
        }
        if (o.brilliant && !low && !mateC) {                                              // Brilliant Mode: a real Brilliant move when the position has one
            const bm = brilliantPick(board, ctx.turn, lines);
            if (bm) return done(bm.move, 'best', 'Brilliant move: it gives up ' + bm.gave + ' pawn' + (bm.gave === 1 ? '' : 's') + ' of material and the engine still rates it the best', bm.line, {engine: got.engine});
        }
        if (o.safeMode && !mateC) {                                                      // Safe-Move mode: when ahead, lowest risk, never a trick
            const sp = safePick(lines, bookCands);
            if (sp) return done(sp.move, 'best', sp.note, sp.line, {engine: got.engine});
        }
        if (bookCands.length && !mateC) {                                                  // a trap or a gambit from the book, when the live engine agrees it is safe
            const bk = gambitChoice(board, ctx.turn, bookMode, lines, rnd, o.gambitName);
            if (bk) {
                const same = lines[0] && lines[0].move === bk.move;                  // the book move is also the engine's first choice: nothing risky about it
                const what = same ? 'Book move' : (bk.kind === 't' ? 'Trap' : 'Gambit');
                return done(bk.move, 'gambit', what + ': ' + bk.name + (same ? ' (also the best move)' : bk.kind === 't' ? ' (a sound move that sets a trap)' : ' (a pawn or a little more for fast play; the engine checked it)'),
                    bk.line, {engine: got.engine, book: bk.name});
            }
        }
        if (human) {
            const boost = o.aggressive ? (m) => (m === patMove ? 2.2 : 1) * (givesCheck(board, m) ? 1.3 : 1) : null;
            const p = humanPick(board, cands, elo, ctx.meter, rnd, boost);
            const l = lines[p.index] || lines[0];
            return done(l.move, p.index === 0 ? 'best' : 'human',
                (o.aggressive ? 'Aggressive + ' : '') + 'Human-Like' + (elo ? ' (rating ' + elo + ')' : '') + ': ' + (p.index === 0 ? 'the best move this time' : 'a small slip that does not cost the game'),
                l, {engine: got.engine + (patMove ? ' + ' + PAT_NAME : ''), accuracy: p.accuracy});
        }
        const pick = 0;
        let note = 'The best move';
        if (drawNote) note = drawNote;
        if (low && o.human) note = 'Low clock: the best move, as fast as possible';
        if (verified) note += ' (the top two moves were checked deeper)';
        return done(lines[pick].move, 'best', note, lines[pick], {engine: got.engine});
    }


    // ====================================================================== move classification (used by the opponent profile)
    const REVIEW_CLASSES = ['brilliant', 'great', 'tricky', 'best', 'excellent', 'good', 'book', 'inaccuracy', 'mistake', 'miss', 'blunder'];
    const REVIEW_LABELS = {brilliant: 'Brilliant', great: 'Great', tricky: 'Tricky', best: 'Best', excellent: 'Excellent', good: 'Good', book: 'Book', inaccuracy: 'Inaccuracy', mistake: 'Mistake', miss: 'Miss', blunder: 'Blunder'};
    const MOVE_COLORS = {best: '#22a7ff', mid: '#f5c518', worst: '#ff4d5e'};

    function classifyMove(i) {
        const loss = Math.max(0, i.winBefore - i.winAfter);
        if (i.playedIsBest || loss <= 2) {
            if (i.sacrifice && i.winAfter >= 50 && i.winBefore < 90) return 'brilliant';
            if (i.secondWin !== null && i.secondWin !== undefined && i.winBefore - i.secondWin >= 10 && i.winBefore < 97) return 'great';
            if (i.playedIsBest || loss <= 0.5) return 'best';
            if (i.missedMate && i.winAfter >= 50) return 'miss';
            if (i.afterSpread !== null && i.afterSpread !== undefined && i.afterSpread >= 12 && loss <= 6 && i.winAfter >= 35) return 'tricky';
            return 'excellent';
        }
        if (i.missedMate && loss <= 10 && i.winAfter >= 50) return 'miss';
        if (i.afterSpread !== null && i.afterSpread !== undefined && i.afterSpread >= 12 && loss <= 6 && i.winAfter >= 35) return 'tricky';
        if (i.missedPunish && loss > 5 && i.winAfter >= 30) return 'miss';
        if (loss <= 5) return 'good';
        if (loss <= 10) return 'inaccuracy';
        if (loss <= 20) return 'mistake';
        return 'blunder';
    }

    // ====================================================================== exact Auto move timing and small helpers
    /**
     * How long the Auto move still has to wait. The delay the person chose is the exact time from the moment the new position
     * appeared on the board (so it includes the search and the board check, never more): no random or Human-Like extra wait.
     */
    function autoWaitMs(delayMs, elapsedMs) {
        const d = Math.max(0, Number(delayMs) || 0);
        const e = Math.max(0, Number(elapsedMs) || 0);
        return Math.max(0, Math.round(d - e));
    }
    /** The engine search budget that fits inside the chosen Auto move delay (0 = no cap). */
    function autoThinkBudget(delayMs, elapsedMs) {
        const d = Number(delayMs) || 0;
        if (!(d > 0)) return 0;
        return Math.max(60, Math.round(d - Math.max(0, Number(elapsedMs) || 0)) - 30);
    }
    const CORE = {START_BOARD, idx, fileOf, rankOf, sqName, sqFromName, colorOf, other, sameBoard, kingAttacked, moverOf, moverFromLast, boardIsSane,
        PositionTracker, inferMove, materialOf, boardToFen, parseClockText, parseRatingText, variantFromText, variantFromBoard, classifyResultText, parseUci, describeMove, evalText, parseInfo, applyUci, naturalness,
        winPct, moveAccuracy, lossCap, safeLimits, thinkTime, blurOf, sigmaOf, humanPick, strengthPick, Meter, lineScore, ACC, MATE_SCORE,
        humanEloFor, effectiveElo, parseAutoDelay, autoDelayText, autoDelayModel, autoWaitMs, autoThinkBudget, detectDevice, detectSiteKind,
        pieceCount, boardFromFen, tablebaseText, tablebaseLookup, attacksSquare, attackersOf, pinnedToKing, dangerTags, safePick,
        shortMove, topReplies, openingLineText, opponentProfile, smartClockMs, smartDelayMs, brilliantPick, evalBarModel, sameBestReply, premoveHintText,
        runAdapters, SITE_ADAPTERS, readChessCom, readLichess, readGeneric, readBoard, coachNote, pvLineText, openingEco,
        gambits, gambitChoice, GAMBIT_DATA, classifyMove, REVIEW_CLASSES, REVIEW_LABELS, MOVE_COLORS, pieceFromText, makePatricia, UciEngine, decide, Engines, givesCheck, setSettings: (o) => Object.assign(settings, o), settings};

    if (typeof module !== 'undefined' && module.exports) {           // Node tests
        module.exports = CORE;
        return;
    }
    if (window.__chessHelperRunning) return;
    window.__chessHelperRunning = true;
    // ====================================================================== the overlay on the board (three moves, labels, eval bar, danger)
    const SVGNS = 'http://www.w3.org/2000/svg';
    const svgEl = (name, attrs, parent) => {
        const e = document.createElementNS(SVGNS, name);
        for (const k of Object.keys(attrs || {})) e.setAttribute(k, attrs[k]);
        if (parent) parent.appendChild(e);
        return e;
    };

    const overlay = (() => {
        const host = document.createElement('div');
        host.style.cssText = 'position:fixed;left:0;top:0;width:0;height:0;pointer-events:none;z-index:2147483000;';
        const svg = svgEl('svg', {viewBox: '0 0 8 8'});
        svg.style.cssText = 'position:absolute;left:0;top:0;width:100%;height:100%;overflow:visible;pointer-events:none;';
        host.appendChild(svg);
        let state = null;                                  // {el, flipped, moves: [{from, to, kind, label, sub}]}
        let lastRect = null;
        const bar = document.createElement('div');
        bar.setAttribute('data-evalbar', '1');
        bar.style.cssText = 'position:fixed;width:14px;border-radius:3px;overflow:hidden;background:#1b1b1b;border:1px solid #cfd6e6;z-index:2147483000;pointer-events:none;display:none;box-sizing:border-box';
        const barFill = document.createElement('div');
        barFill.style.cssText = 'position:absolute;left:0;right:0;bottom:0;background:#f4f4f4;height:50%';
        const barLabel = document.createElement('div');
        barLabel.style.cssText = 'position:absolute;left:0;right:0;bottom:2px;text-align:center;font:800 9px/1 system-ui,Arial,sans-serif;color:#111;text-shadow:0 0 2px #fff';
        bar.appendChild(barFill);
        bar.appendChild(barLabel);
        const dangerEl = document.createElement('div');
        dangerEl.setAttribute('data-danger', '1');
        dangerEl.style.cssText = 'position:fixed;background:#d32f2f;color:#fff;font:800 12px/1.2 system-ui,Arial,sans-serif;padding:4px 8px;border-radius:6px;z-index:2147483001;pointer-events:none;display:none;box-shadow:0 2px 8px rgba(0,0,0,.4)';
        dangerEl.textContent = 'Danger';
        const cell = (i, flipped) => {
            const f = fileOf(i), r = rankOf(i);
            return [flipped ? 7 - f : f, flipped ? r : 7 - r];
        };
        const ORDER = ['worst', 'mid', 'best'];             // the best move is drawn last, on top
        function drawMove(m, stacked) {
            const col = MOVE_COLORS[m.kind] || MOVE_COLORS.best;
            const main = m.kind === 'best';
            const [fx, fy] = cell(m.from, state.flipped), [tx, ty] = cell(m.to, state.flipped);
            for (const [x, y] of [[fx, fy], [tx, ty]]) {
                svgEl('rect', {x: x + 0.04, y: y + 0.04, width: 0.92, height: 0.92, fill: col, 'fill-opacity': main ? 0.28 : 0.2, stroke: col, 'stroke-width': main ? 0.07 : 0.05, rx: 0.06, 'data-box': m.kind}, svg);
            }
            const x1 = fx + 0.5, y1 = fy + 0.5, x2 = tx + 0.5, y2 = ty + 0.5;
            const len = Math.hypot(x2 - x1, y2 - y1) || 1;
            const ux = (x2 - x1) / len, uy = (y2 - y1) / len;
            const head = main ? 0.34 : 0.28, back = main ? 0.42 : 0.36;
            const ex = x2 - ux * back, ey = y2 - uy * back;
            svgEl('line', {x1: x1 + ux * 0.28, y1: y1 + uy * 0.28, x2: ex, y2: ey, stroke: col, 'stroke-width': main ? 0.17 : 0.13, 'stroke-linecap': 'round', opacity: main ? 0.92 : 0.82, 'data-line': m.kind}, svg);
            const px = -uy, py = ux;
            svgEl('polygon', {points: [x2 - ux * 0.08, y2 - uy * 0.08, ex + px * head, ey + py * head, ex - px * head, ey - py * head].join(','), fill: col, opacity: main ? 0.96 : 0.86, 'data-arrow': m.kind}, svg);
            if (m.label) {                                  // the label: a dark box on top of the destination square, big enough to read
                const py0 = Math.min(Math.max(ty + 0.02 + stacked * 0.44, 0.02), 7.52);
                const g = svgEl('g', {'data-pill': m.kind}, svg);
                svgEl('rect', {x: tx + 0.03, y: py0, width: 0.94, height: m.sub ? 0.42 : 0.3, rx: 0.08, fill: '#0b0f16', 'fill-opacity': 0.94, stroke: col, 'stroke-width': 0.045}, g);
                const t1 = svgEl('text', {x: tx + 0.5, y: py0 + 0.24, 'text-anchor': 'middle', 'font-size': 0.25, 'font-weight': 800, 'font-family': 'system-ui,Arial,sans-serif', fill: col}, g);
                t1.textContent = m.label;
                if (m.sub) {
                    const t2 = svgEl('text', {x: tx + 0.5, y: py0 + 0.38, 'text-anchor': 'middle', 'font-size': 0.115, 'font-weight': 700, 'font-family': 'system-ui,Arial,sans-serif', fill: '#e6ebf5'}, g);
                    t2.textContent = m.sub;
                }
            }
        }
        function draw() {
            while (svg.firstChild) svg.removeChild(svg.firstChild);
            if (!state) return;
            const seenTo = {};
            for (const k of ORDER) {
                for (const m of state.moves) {
                    if (m.kind !== k) continue;
                    const n = seenTo[m.to] || 0;
                    seenTo[m.to] = n + 1;
                    drawMove(m, n);
                }
            }
        }
        function place() {
            if (!state || !state.el.isConnected) {
                host.style.width = host.style.height = '0';
                if (!lastRect) { bar.style.display = 'none'; dangerEl.style.display = 'none'; }
                else positionExtras(lastRect);
                return;
            }
            const r = state.el.getBoundingClientRect();
            lastRect = {left: r.left, top: r.top, width: r.width, height: r.height};
            host.style.left = r.left + 'px';
            host.style.top = r.top + 'px';
            host.style.width = r.width + 'px';
            host.style.height = r.height + 'px';
            positionExtras(lastRect);
        }
        function positionExtras(r) {
            bar.style.left = Math.max(2, r.left - 21) + 'px';
            bar.style.top = r.top + 'px';
            bar.style.height = r.height + 'px';
            dangerEl.style.left = r.left + 'px';
            dangerEl.style.top = Math.max(0, r.top - 28) + 'px';
        }
        let raf = 0;
        function loop() {
            place();
            raf = state ? requestAnimationFrame(loop) : 0;
        }
        const start = () => {
            if (!host.isConnected) document.documentElement.appendChild(host);
            if (!bar.isConnected) document.documentElement.appendChild(bar);
            if (!dangerEl.isConnected) document.documentElement.appendChild(dangerEl);
            draw();
            place();
            if (!raf) raf = requestAnimationFrame(loop);
        };
        return {
            host,
            /** @param moves [{from, to, kind: 'best'|'mid'|'worst', label, sub}] */
            show(el, flipped, moves) {
                state = {el, flipped, moves: moves || []};
                start();
            },
            clear() {
                state = null;
                draw();
                dangerEl.style.display = 'none';
                place();
            },
            /** Hides the live eval bar (when the Eval bar switch is turned off). */
            hideEvalBar() { bar.style.display = 'none'; },
            /** Red "Danger" tag above the board (text from dangerTags().text). */
            setDanger(text) {
                if (!text) { dangerEl.style.display = 'none'; return; }
                if (!dangerEl.isConnected) document.documentElement.appendChild(dangerEl);
                dangerEl.textContent = text.length > 70 ? text.slice(0, 67) + '…' : text;
                dangerEl.style.display = 'block';
                if (lastRect) positionExtras(lastRect);
            },
            /** Live eval bar beside the board with a mate counter label. */
            setEvalBar(model) {
                if (!model) { bar.style.display = 'none'; return; }
                if (!bar.isConnected) document.documentElement.appendChild(bar);
                barFill.style.height = Math.max(0, Math.min(100, model.whitePct)) + '%';
                if (model.flipped) { barFill.style.bottom = 'auto'; barFill.style.top = '0'; }
                else { barFill.style.top = 'auto'; barFill.style.bottom = '0'; }
                barLabel.textContent = model.label || '';
                bar.title = 'Evaluation (White +)';
                const whiteBottom = !model.flipped, inWhite = (model.whitePct >= 50) === whiteBottom;
                barLabel.style.color = inWhite ? '#111' : '#fff';
                barLabel.style.textShadow = inWhite ? '0 0 2px #fff' : '0 0 2px #000';
                barLabel.style.bottom = inWhite ? '2px' : 'auto';
                barLabel.style.top = inWhite ? 'auto' : '2px';
                bar.style.display = 'block';
                if (lastRect) positionExtras(lastRect);
            },
            evalBarShown: () => bar.style.display === 'block',
            dangerShown: () => dangerEl.style.display === 'block',
            shown: () => !!state && state.moves.length > 0
        };
    })();

    // ====================================================================== Auto move: plays the suggested move on the page by itself (opt-in, remembered across pages)
    // It works on every page where the helper finds a board (no page restriction). The website is detected first (chess.com,
    // lichess.org or another chess site) because each site handles input differently:
    //   - chess.com: the board's own game object (wc-chess-board.game.move) first; then the board's pointerdown/pointerup at the
    //     square centres (the way the site itself reads a click); then mouse / pointer / touch events.
    //   - lichess.org: the board (Chessground) refuses every event a script makes (its input starts with "if (!e.isTrusted) return"),
    //     so the move goes through the page's own connection first (the WebSocket JSON message {"t":"move","d":{"u":...}} that the
    //     page itself sends), then through a socket object on the page, then clicks as a last try.
    //   - other sites: mouse click, board click, drag, touch tap, with full pointer / mouse / touch event sequences.
    // After every try it looks at the board again and only counts the move as played when the board really changed. One move is
    // never sent twice.
    const automove = (() => {
        const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
        /** The pauses inside one move (between the two clicks, the polls that check the board) are short on chess.com and lichess, whatever the Auto move
         *  delay is (the delay is the exact time before the move; nothing is added on top), so a move is just as fast on both. Other websites keep the
         *  normal pauses with 0.5 s or more and shrink them with a shorter delay. */
        const nap = (ms) => sleep(Math.max(4, Math.round(ms * (siteKind() === 'other' ? Math.max(0.04, Math.min(1, autoDelayNow() / 500)) : 0.1))));
        const T0 = Date.now();
        const logLines = [];
        /** One line of the Auto move log (shown in the helper window when "Hide debug" is off, and in the browser console as "debug"). */
        const alog = (m) => {
            logLines.push(((Date.now() - T0) / 1000).toFixed(1) + 's ' + m);
            if (logLines.length > 60) logLines.shift();
            try { console.debug('[Chess Helper] auto move: ' + m); } catch (e) { /* no console */ }
        };
        let busy = false;
        let lastTry = {key: '', t: 0};

        function opponentFacts() {
            let top = null;
            try {
                top = document.querySelector('.ruser-top, .player-component.player-top, #board-layout-player-top, [class*="player-top" i], .board-layout-top, [data-player="top"]');
            } catch (e) { top = null; }
            if (!top) return null;
            const text = (top.textContent || '').replace(/\s+/g, ' ').trim().slice(0, 120);
            const ut = top.querySelector('.utitle, [class*="title" i]');
            return {
                name: text, botWord: /\b(bots?|engine|computer|stockfish|komputer|lawan bot|level\s*\d+)\b/i.test(text),
                profileLink: !!top.querySelector('a[href*="/@/"], a[href*="/member/"]'),
                botTitle: !!(ut && /^bot$/i.test((ut.textContent || '').trim()))
            };
        }
        function policy() {
            return {ok: true, kind: 'any', why: 'allowed on every page'};
        }

        // ---- capture the page's WebSocket objects (document-start): Lichess moves are sent as JSON on its own socket.
        // It is the page's real WebSocket (wrapped transparently: prototype and statics are kept), so everything else works as before.
        const WS_HOOK = (() => {
            try {
                const W = unsafeWin();
                if (!W || W.__chhWsHook) return W ? W.__chhWsHook : null;
                const Orig = W.WebSocket;
                if (!Orig) return null;
                const list = [];
                const Patched = function (url, protocols) {
                    const ws = protocols === undefined ? new Orig(url) : new Orig(url, protocols);
                    list.push({ws, url: String(url || (ws && ws.url) || '')});
                    if (list.length > 24) list.shift();
                    return ws;
                };
                Patched.prototype = Orig.prototype;
                for (const k of ['CONNECTING', 'OPEN', 'CLOSING', 'CLOSED']) { try { Patched[k] = Orig[k]; } catch (e) { /* static */ } }
                W.WebSocket = Patched;
                const hook = {list, orig: Orig};
                W.__chhWsHook = hook;
                return hook;
            } catch (e) { return null; }
        })();
        const wsHook = () => {
            try { const W = unsafeWin(); return (W && W.__chhWsHook) || WS_HOOK; } catch (e) { return WS_HOOK; }
        };

        // ---- where the squares are on the screen
        const squareCentre = (rd, idx) => {
            const rect = rd.el.getBoundingClientRect();
            const f = fileOf(idx), r = rankOf(idx);
            const col = rd.flipped ? 7 - f : f, row = rd.flipped ? r : 7 - r;
            return {x: rect.left + (col + 0.5) * rect.width / 8, y: rect.top + (row + 0.5) * rect.height / 8};
        };
        /** A board that is partly outside the window cannot be clicked: scroll it into view first. */
        async function ensureVisible(rd) {
            const r = rd.el.getBoundingClientRect();
            const vw = window.innerWidth || document.documentElement.clientWidth, vh = window.innerHeight || document.documentElement.clientHeight;
            if (r.top >= 0 && r.left >= 0 && r.bottom <= vh && r.right <= vw) return;
            alog('the board is partly outside the window: scrolling it into view');
            try { rd.el.scrollIntoView({block: 'center', inline: 'center'}); } catch (e) { alog('scroll failed: ' + errText(e)); }
            await sleep(200);
        }

        /** The element a finger would hit at this point, looking through the helper window. null when nothing else is there. A "blocker" layer of this script is looked through. */
        function targetAt(x, y, avoid) {
            let list;
            try { list = document.elementsFromPoint(x, y); } catch (e) { list = []; }
            for (const e of list) {
                if (e.hasAttribute && e.hasAttribute('data-chh-block')) continue;
                if (avoid && (e === avoid || avoid.contains(e))) continue;                 // our own window is on top: the events go straight to the square below it
                return e;
            }
            return null;
        }

        // ---- the events a real mouse / finger makes: pointer + mouse (+ touch), with every field a board may look at
        function mouseInit(x, y, buttons, extra) {
            return Object.assign({bubbles: true, cancelable: true, composed: true, view: window, clientX: x, clientY: y, screenX: x, screenY: y,
                pageX: x + (window.scrollX || 0), pageY: y + (window.scrollY || 0), button: 0, buttons}, extra || {});
        }
        function addOffsets(ev, target, x, y) {
            try {
                const r = target && target.getBoundingClientRect ? target.getBoundingClientRect() : null;
                const ox = r ? x - r.left : x, oy = r ? y - r.top : y;
                if (Object.defineProperty) { Object.defineProperty(ev, 'offsetX', {value: ox}); Object.defineProperty(ev, 'offsetY', {value: oy}); }
            } catch (e) { /* offsets are a bonus */ }
        }
        function fireMouse(target, type, x, y, buttons) {
            const ev = new MouseEvent(type, mouseInit(x, y, buttons, type === 'click' || type === 'dblclick' ? {detail: 1} : {}));
            addOffsets(ev, target, x, y);
            target.dispatchEvent(ev);
        }
        function firePointer(target, type, x, y, buttons, ptype) {
            if (typeof PointerEvent !== 'function') return;
            const ev = new PointerEvent(type, mouseInit(x, y, buttons, {pointerId: 1, pointerType: ptype || 'mouse', isPrimary: true, width: 1, height: 1,
                pressure: buttons ? 0.5 : 0, button: type === 'pointermove' ? -1 : 0}));
            addOffsets(ev, target, x, y);
            target.dispatchEvent(ev);
        }
        const hover = (t, x, y) => {
            firePointer(t, 'pointerover', x, y, 0); firePointer(t, 'pointerenter', x, y, 0);
            fireMouse(t, 'mouseover', x, y, 0); fireMouse(t, 'mouseenter', x, y, 0);
            firePointer(t, 'pointermove', x, y, 0); fireMouse(t, 'mousemove', x, y, 0);
        };
        const down = (t, x, y) => { firePointer(t, 'pointerdown', x, y, 1); fireMouse(t, 'mousedown', x, y, 1); };
        const up = (t, x, y) => {
            firePointer(t, 'pointerup', x, y, 0);
            fireMouse(t, 'mouseup', x, y, 0);
            // some boards listen on the document or the window instead of the square itself
            try { document.dispatchEvent(new PointerEvent('pointerup', mouseInit(x, y, 0, {pointerId: 1, pointerType: 'mouse', isPrimary: true}))); } catch (e) { /* no PointerEvent */ }
            document.dispatchEvent(new MouseEvent('mouseup', mouseInit(x, y, 0)));
        };
        const move = (t, x, y, buttons) => { firePointer(t, 'pointermove', x, y, buttons); fireMouse(t, 'mousemove', x, y, buttons); };

        async function clickOn(t, pt) {
            if (!t) return false;
            hover(t, pt.x, pt.y);
            down(t, pt.x, pt.y);
            await nap(40 + Math.random() * 40);
            up(t, pt.x, pt.y);
            fireMouse(t, 'click', pt.x, pt.y, 0);
            return true;
        }
        async function clickAt(pt, avoid) {
            return clickOn(targetAt(pt.x, pt.y, avoid), pt);
        }
        async function boardClickAt(pt, boardEl) {
            return clickOn(boardEl, pt);
        }

        async function dragAt(a, b, avoid, boardEl) {
            const t1 = boardEl ? boardEl : playerTarget(a, avoid, boardEl);
            if (!t1) return false;
            hover(t1, a.x, a.y);
            down(t1, a.x, a.y);
            await nap(60);
            const steps = 6;
            for (let i = 1; i <= steps; i++) {
                const x = a.x + (b.x - a.x) * i / steps, y = a.y + (b.y - a.y) * i / steps;
                const t = boardEl ? boardEl : (playerTarget({x, y}, avoid, boardEl) || t1);
                move(t, x, y, 1);
                try { document.dispatchEvent(new PointerEvent('pointermove', mouseInit(x, y, 1, {pointerId: 1, pointerType: 'mouse', isPrimary: true}))); } catch (e) { /* no PointerEvent */ }
                document.dispatchEvent(new MouseEvent('mousemove', mouseInit(x, y, 1)));        // pages that listen on the document (chessground)
                await nap(25);
            }
            const t2 = boardEl ? boardEl : (playerTarget(b, avoid, boardEl) || t1);
            up(t2, b.x, b.y);
            try { document.dispatchEvent(new PointerEvent('pointerup', mouseInit(b.x, b.y, 0, {pointerId: 1, pointerType: 'mouse', isPrimary: true}))); } catch (e) { /* no PointerEvent */ }
            document.dispatchEvent(new MouseEvent('mouseup', mouseInit(b.x, b.y, 0)));
            return true;
        }

        function touchPoint(t, x, y) {
            return new Touch({identifier: 7, target: t, clientX: x, clientY: y, pageX: x + window.scrollX, pageY: y + window.scrollY, screenX: x, screenY: y});
        }
        async function tapOn(t, pt) {
            if (!t || typeof Touch !== 'function' || typeof TouchEvent !== 'function') return false;
            const tp = touchPoint(t, pt.x, pt.y);
            const init = (touches, changed) => ({bubbles: true, cancelable: true, composed: true, view: window, touches, targetTouches: touches, changedTouches: changed});
            hover(t, pt.x, pt.y);
            t.dispatchEvent(new TouchEvent('touchstart', init([tp], [tp])));
            firePointer(t, 'pointerdown', pt.x, pt.y, 1, 'touch');
            await nap(50);
            t.dispatchEvent(new TouchEvent('touchend', init([], [tp])));
            try { document.dispatchEvent(new TouchEvent('touchend', init([], [tp]))); } catch (e) { /* no touch here */ }
            firePointer(t, 'pointerup', pt.x, pt.y, 0, 'touch');
            return true;
        }
        async function tapAt(pt, avoid) {
            return tapOn(targetAt(pt.x, pt.y, avoid), pt);
        }

        /** Like targetAt, but with a board element as the fallback when a square's own element is missing. */
        function playerTarget(pt, avoid, boardEl) {
            return targetAt(pt.x, pt.y, avoid) || boardEl || null;
        }

        // ---- site-specific ways to move a piece ---------------------------------------------------------------
        // chess.com: the board element is a web component with its own game object (game.move); when that is missing the site
        // reads pointerdown / pointerup on the board element at the square coordinates (the same events its own input handler uses).
        function chessComGame(rd) {
            const els = [];
            if (rd && rd.el) els.push(rd.el);
            try { for (const e of document.querySelectorAll('wc-chess-board, chess-board')) els.push(e); } catch (e) { /* no board element */ }
            for (const el0 of els) {
                let el = el0;
                for (let k = 0; k < 2 && el; k++) {
                    let g = null;
                    try { g = el.game; } catch (e) { g = null; }
                    if (g && typeof g.move === 'function') return {el, game: g};
                    try { el = el0.wrappedJSObject || null; } catch (e) { el = null; }
                    if (k === 0 && el === el0) el = null;
                }
            }
            return null;
        }
        function chessComApiMove(rd, from, to, promo) {
            const found = chessComGame(rd);
            if (!found) return false;
            const g = found.game;
            const uci = sqName(from) + sqName(to) + (promo || '');
            const obj = {from: sqName(from), to: sqName(to), animate: false, userGenerated: true};
            if (promo) obj.promotion = promo;
            const simple = /^\/(play\/computer|analysis)/.test(location.pathname || '');
            const tries = simple ? [() => g.move(uci), () => g.move(obj)] : [() => g.move(obj), () => g.move(uci)];
            for (const fn of tries) {
                try {
                    const r = fn();
                    if (r === false) continue;
                    alog('chess.com board API: game.move(' + (simple ? uci : 'from ' + obj.from + ' to ' + obj.to) + ')');
                    return true;
                } catch (e) { alog('chess.com board API threw: ' + errText(e)); }
            }
            return false;
        }
        /** chess.com's own input: pointerdown at the piece square, pointerup at the destination square, on the board element itself. */
        async function chessComPointerMove(el, a, b) {
            if (!el) return false;
            firePointer(el, 'pointerdown', a.x, a.y, 1, 'mouse');
            await nap(35 + Math.random() * 45);
            firePointer(el, 'pointerup', b.x, b.y, 0, 'mouse');
            return true;
        }

        // Lichess: the page's own connection. The socket message is the JSON the page itself sends for a move.
        const pageObjects = () => {
            const W = unsafeWin(), out = [];
            for (const k of ['site', 'lichess', 'lichessRound', 'round', 'chessground']) {
                try { if (W && W[k]) out.push(W[k]); } catch (e) { /* not readable */ }
            }
            return out;
        };
        let ackSeq = Math.floor(Math.random() * 400000) + 1000;
        function lichessRawSend(uci) {
            const cands = [];
            const hook = wsHook();
            if (hook && hook.list) for (const rec of hook.list.slice()) if (rec && rec.ws && rec.ws.readyState === 1) cands.push({ws: rec.ws, url: rec.url || rec.ws.url || ''});
            for (const o of pageObjects()) {
                try { if (o && o.socket && o.socket.ws && o.socket.ws.readyState === 1) cands.push({ws: o.socket.ws, url: o.socket.ws.url || ''}); } catch (e) { /* skip */ }
            }
            for (const c of cands) {
                if (!/lichess|\/socket\//i.test(c.url)) continue;
                try {
                    c.ws.send(JSON.stringify({t: 'move', d: {u: uci, a: ackSeq++}}));
                    alog('connection: move sent on the page WebSocket (' + c.url.replace(/^wss?:\/\//, '').split('?')[0] + ')');
                    return true;
                } catch (e) { alog('websocket send failed: ' + errText(e)); }
            }
            return false;
        }
        function lichessSocketSend(from, to, promo) {
            const uci = sqName(from) + sqName(to) + (promo || '');
            if (lichessRawSend(uci)) return true;
            for (const o of pageObjects()) {
                // a round controller with a move function of its own (it uses the page's own state and sign)
                try {
                    if (typeof o.pluginMove === 'function') { o.pluginMove(sqName(from), sqName(to), promo || undefined); alog('connection: sent through the page board controller'); return true; }
                    if (typeof o.sendMove === 'function') { o.sendMove(sqName(from), sqName(to), promo || undefined, {premove: false}); alog('connection: sent through the page controller'); return true; }
                } catch (e) { alog('page controller threw: ' + errText(e)); }
                // the page's socket object (site.socket.send in older Lichess pages and in stand-ins)
                try {
                    if (o && o.socket && typeof o.socket.send === 'function') {
                        const s = o.socket;
                        const sign = s._sign || (s.ackable && s.ackable._sign) || o._sign || '';
                        const opts = {ackable: true};
                        if (sign) opts.sign = sign;
                        s.send('move', {u: uci}, opts);
                        alog('connection: sent through the page socket' + (sign ? '' : ' (no sign known)'));
                        return true;
                    }
                } catch (e) { alog('page socket threw: ' + errText(e)); }
            }
            return false;
        }

        /** Looks for a visible promotion chooser and clicks the wanted piece. null = no chooser found. */
        async function choosePromotion(letter, avoid) {
            const want = letter.toLowerCase();
            const nodes = Array.from(document.querySelectorAll('[class*="promotion" i] *, [id*="promotion" i] *, [class*="promo" i] *'));
            for (const n of nodes) {
                const r = n.getBoundingClientRect();
                if (r.width < 16 || r.height < 16 || r.bottom < 0 || r.right < 0) continue;
                const txt = [n.className && n.className.baseVal === undefined ? n.className : '', n.getAttribute('data-role'), n.getAttribute('data-piece'), n.getAttribute('aria-label'), n.getAttribute('alt'), n.getAttribute('title')].filter(Boolean).join(' ');
                const pc = pieceFromText(txt);
                if (pc && pc.toLowerCase() === want) {
                    const pt = {x: r.left + r.width / 2, y: r.top + r.height / 2};
                    if (await clickAt(pt, avoid)) return true;
                }
            }
            return null;
        }

        const stringOf = (b) => b.join('');
        const readNow = () => {
            try { const r = readBoard(); return r ? stringOf(r.board) : null; } catch (e) { return null; }
        };
        /** The board as a string once it stands still (the page animates, a read in the middle of a move gives nothing). null = no stable read in time. */
        async function stableBoard(ms) {
            const t0 = Date.now();
            let last = null;
            while (Date.now() - t0 < ms) {
                const s = readNow();
                if (s !== null && s === last) return s;
                last = s;
                await nap(90);
            }
            return null;
        }
        /** Waits for the board to show the expected position, or any other new position (a computer opponent may answer at once). */
        async function waitChange(before, expected, ms) {
            const want = stringOf(expected);
            const t0 = Date.now();
            let other = null, otherCount = 0;
            while (Date.now() - t0 < ms) {
                await nap(100);
                const s = readNow();
                if (s === null) continue;
                if (s === want) return 'expected';
                if (s !== before) {
                    if (s === other) otherCount++; else { other = s; otherCount = 1; }
                    if (otherCount >= 3) return 'changed';
                } else {
                    other = null;
                    otherCount = 0;
                }
            }
            return null;
        }

        /**
         * Plays from -> to. Returns {ok, how} or {ok:false, reason}.
         * @param rd        the board as it is now
         * @param promo     'q' / 'r' / 'b' / 'n' or '' (no promotion)
         * @param expected  the board after the move
         * @param avoid     an element that must not be clicked (our own window)
         */
        async function play(rd, from, to, promo, expected, avoid) {
            const pol = policy();
            if (!pol.ok) {
                alog('refused: ' + pol.why);
                return {ok: false, refused: true, reason: pol.why};
            }
            if (busy) {
                alog('refused: a move is being played');
                return {ok: false, busy: true, reason: 'Auto move is busy with another move.'};
            }
            const before = stringOf(rd.board);
            const key = before + '|' + from + '|' + to;
            if (lastTry.key === key && Date.now() - lastTry.t < 5000) {
                alog('refused: the same move on the same position was just sent');
                return {ok: false, duplicate: true, reason: 'This move was just sent; it is not sent twice.'};
            }
            busy = true;
            lastTry = {key, t: Date.now()};
            try {
                return await playInner(rd, from, to, promo, expected, avoid, before);
            } catch (e) {
                alog('error: ' + errText(e));
                return {ok: false, reason: 'Auto move failed: ' + errText(e)};
            } finally {
                busy = false;
                lastTry.t = Date.now();
            }
        }

        async function playInner(rd, from, to, promo, expected, avoid, before) {
            await ensureVisible(rd);
            const site = siteKind();
            const a = squareCentre(rd, from), b = squareCentre(rd, to);
            alog('site: ' + site + ' (' + rd.kind + ' board)');
            alog('plan: ' + sqName(from) + sqName(to) + (promo || '') + ' on a ' + rd.kind + ' board, ' + (rd.flipped ? 'Black' : 'White') + ' at the bottom; centres (' + Math.round(a.x) + ',' + Math.round(a.y) + ') -> (' + Math.round(b.x) + ',' + Math.round(b.y) + ')');
            const ta = targetAt(a.x, a.y, avoid), tb = targetAt(b.x, b.y, avoid);
            if (!ta || !tb) {
                alog('the squares are covered: from=' + (ta ? ta.tagName : 'nothing') + ', to=' + (tb ? tb.tagName : 'nothing'));
                return {ok: false, reason: 'The helper window (or something else) covers the board. Drag the window away from the board.'};
            }
            alog('targets: from=' + ta.tagName.toLowerCase() + (ta.className && typeof ta.className === 'string' ? '.' + ta.className.split(/\s+/)[0] : '') + ', to=' + tb.tagName.toLowerCase());
            /** true when the board is no longer the one this move was made for (the opponent or the person moved) */
            const moved = async () => {
                const s = readNow();
                if (s !== null && s !== before) return true;
                if (s === null) {
                    const st = await stableBoard(1200);
                    return st !== null && st !== before;
                }
                return false;
            };
            const uci = sqName(from) + sqName(to) + (promo || '');

            // the ways to play the move, in the order that fits this website
            const clickTry = {name: 'click', run: async () => {
                if (!(await clickAt(a, avoid))) return false;
                await nap(120 + Math.random() * 120);
                if (await moved()) return 'moved';
                return clickAt(b, avoid);
            }};
            const boardClickTry = {name: 'board-click', run: async () => {
                if (!rd.el) return false;
                await boardClickAt(a, rd.el);
                await nap(120 + Math.random() * 120);
                if (await moved()) return 'moved';
                return boardClickAt(b, rd.el);
            }};
            const dragTry = {name: 'drag', run: async () => dragAt(a, b, avoid)};
            const boardDragTry = {name: 'board-drag', run: async () => dragAt(a, b, avoid, rd.el)};
            const tapTry = {name: 'tap', run: async () => {
                if (!(await tapAt(a, avoid))) return false;
                await nap(150);
                if (await moved()) return 'moved';
                return tapAt(b, avoid);
            }};
            const boardTapTry = {name: 'board-tap', run: async () => {
                if (!rd.el) return false;
                await tapOn(rd.el, a);
                await nap(150);
                if (await moved()) return 'moved';
                return tapOn(rd.el, b);
            }};
            const connectionTry = {name: 'connection', wait: 2500, run: async () => lichessSocketSend(from, to, promo)};
            const chessApiTry = {name: 'chess.com board API', wait: 3000, run: async () => chessComApiMove(rd, from, to, promo), noPromoClick: true};
            const chessPointerTry = {name: 'chess.com pointer', run: async () => chessComPointerMove(rd.el, a, b)};
            const boardPointerTry = {name: 'board-pointer', run: async () => chessComPointerMove(rd.el, a, b)};

            const mobile = deviceKind() === 'mobile';
            const attempts = [];
            if (site === 'lichess.org') {
                attempts.push(connectionTry, clickTry, dragTry, tapTry, boardPointerTry);
            } else if (site === 'chess.com') {
                attempts.push(chessApiTry, chessPointerTry, clickTry, boardClickTry);
                if (mobile) attempts.push(tapTry, dragTry, boardTapTry, boardDragTry);
                else attempts.push(dragTry, tapTry, boardDragTry, boardTapTry);
            } else {
                if (mobile) attempts.push(tapTry, boardTapTry, clickTry, boardClickTry, dragTry, boardDragTry);
                else attempts.push(clickTry, boardClickTry, dragTry, boardDragTry, tapTry, boardTapTry, boardPointerTry);
            }

            let first = true;
            for (const at of attempts) {
                const polNow = policy();
                if (!polNow.ok) {
                    alog('refused mid-move: ' + polNow.why);
                    return {ok: false, refused: true, reason: polNow.why};
                }
                const name = at.name;
                if (!first && (await moved())) {                                // a slow page: the board changed already, so no more clicks
                    alog('before "' + name + '": the board has changed already');
                    return {ok: true, how: 'the board changed'};
                }
                first = false;
                let sent = false;
                try {
                    sent = await at.run();
                } catch (e) {
                    alog(name + ' threw: ' + errText(e));
                    sent = false;
                }
                alog(name + ': ' + (sent === 'moved' ? 'the board changed while it was running' : sent ? 'sent' : 'could not be sent'));
                if (sent === 'moved') return {ok: true, how: 'the board changed'};
                if (!sent) continue;
                if (promo && !at.noPromoClick) {
                    await sleep(260);
                    const got = await choosePromotion(promo, avoid);
                    alog('promotion chooser: ' + (got === null ? 'not found' : 'clicked'));
                    if (got === null && promo !== 'q') return {ok: false, reason: 'The promotion piece could not be chosen on this page. Pick it yourself.'};
                }
                const res = await waitChange(before, expected, at.wait || 1600);
                alog(name + ': the board ' + (res === 'expected' ? 'shows the move' : res === 'changed' ? 'changed (the opponent may have answered)' : 'did not change'));
                if (res === 'expected') return {ok: true, how: name};
                if (res === 'changed') return {ok: true, how: name + ', the board changed'};
            }
            const last = await stableBoard(1500);                               // the very last look: a slow page may have played it
            if (last !== null && last !== before) {
                alog('final look: the board has changed');
                return {ok: true, how: 'the board changed'};
            }
            alog('failed: the board never changed');
            return {ok: false, reason: rd.kind === 'lichess'
                ? 'Lichess only accepts real mouse or finger input, so it ignored the clicks made by a script. Play the move yourself (the arrow shows it).'
                : 'The page did not accept the clicks (it may only accept real mouse or finger input). Play the move yourself (the arrow shows it).'};
        }

        return {play, squareCentre, targetAt, log: logLines, busy: () => busy, site: siteKind, policy};
    })();
    // ====================================================================== "Block other squares": nothing but the box squares can be touched
    const blocker = (() => {
        const host = document.createElement('div');
        host.style.cssText = 'position:fixed;left:0;top:0;width:0;height:0;pointer-events:none;z-index:2147482990;';
        let st = null;                          // {el, flipped, allow: Set(square), mode: 1 on | 2 black, released, sig}
        let down = null;                        // a gesture that started on an allowed square: {sq, x, y, t, target, sent}
        let downTimer = 0;
        let raf = 0, lastRect = '';
        let onFree = () => {};
        // a finger or mouse button is down somewhere on the page (the page may change the board while a piece is carried: the helper must not react to that)
        const press = {down: false, since: 0, upAt: 0};

        const rect = () => st && st.el.isConnected ? st.el.getBoundingClientRect() : null;
        /** The square (0..63) under a screen point, or -1. */
        function squareAt(x, y) {
            const r = rect();
            if (!r || r.width <= 0 || x < r.left || x >= r.right || y < r.top || y >= r.bottom) return -1;
            const col = Math.min(7, Math.floor((x - r.left) / (r.width / 8))), row = Math.min(7, Math.floor((y - r.top) / (r.height / 8)));
            return idx(st.flipped ? 7 - col : col, st.flipped ? row : 7 - row);
        }
        function centreOf(sq) {
            const r = rect();
            const f = fileOf(sq), rk = rankOf(sq), col = st.flipped ? 7 - f : f, row = st.flipped ? rk : 7 - rk;
            return {x: r.left + (col + 0.5) * r.width / 8, y: r.top + (row + 0.5) * r.height / 8};
        }
        const blockedAt = (x, y) => {
            if (!st || st.released) return false;
            const sq = squareAt(x, y);
            return sq >= 0 && !st.allow.has(sq);
        };
        const pointOf = (e) => {
            const t = (e.changedTouches && e.changedTouches[0]) || (e.touches && e.touches[0]) || e;
            return {x: t.clientX, y: t.clientY};
        };

        function build() {
            host.textContent = '';
            if (!st) return;
            const col = st.mode === 2 ? 'rgba(0,0,0,0.97)' : 'rgba(0,0,0,0.58)';
            for (let sq = 0; sq < 64; sq++) {
                if (st.allow.has(sq)) continue;
                const f = fileOf(sq), rk = rankOf(sq), c = st.flipped ? 7 - f : f, row = st.flipped ? rk : 7 - rk;
                const d = document.createElement('div');
                d.setAttribute('data-chh-block', '1');
                d.style.cssText = 'position:absolute;pointer-events:auto;touch-action:none;cursor:not-allowed;left:' + c * 12.5 + '%;top:' + row * 12.5 + '%;width:12.5%;height:12.5%;background:' + col + ';';
                host.appendChild(d);
            }
        }
        function place() {
            const r = rect();
            if (!r) {
                host.style.width = host.style.height = '0';
                return;
            }
            const key = [r.left, r.top, r.width, r.height].join(',');
            if (key === lastRect) return;
            lastRect = key;
            host.style.left = r.left + 'px';
            host.style.top = r.top + 'px';
            host.style.width = r.width + 'px';
            host.style.height = r.height + 'px';
        }
        function loop() {
            place();
            raf = st ? requestAnimationFrame(loop) : 0;
        }

        // ---- the events: decided by where the pointer is, not by what the page's hit test says
        const stop = (e) => {
            if (e.cancelable) e.preventDefault();                       // (a touch that is already scrolling cannot be cancelled: the page is still not told about it)
            e.stopImmediatePropagation();
        };
        /** A copy of event `e` (of kind `type`) at another point. Returns null when the browser cannot build it. */
        function synth(e, type, c) {
            const base = {bubbles: true, cancelable: true, composed: true, view: window, clientX: c.x, clientY: c.y, screenX: c.x, screenY: c.y, button: e.button || 0};
            try {
                if (/^pointer/.test(type)) return new PointerEvent(type, Object.assign(base, {pointerId: e.pointerId || 1, pointerType: e.pointerType || 'mouse', isPrimary: e.isPrimary !== false, buttons: type === 'pointermove' ? 1 : 0}));
                if (/^mouse/.test(type)) return new MouseEvent(type, Object.assign(base, {buttons: type === 'mousemove' ? 1 : 0}));
                if (type === 'touchend' || type === 'touchmove' || type === 'touchcancel') {
                    const t0 = (e.changedTouches && e.changedTouches[0]) || (e.touches && e.touches[0]);
                    const tgt = (down && down.target) || (t0 && t0.target) || e.target;
                    const t = new Touch({identifier: t0 ? t0.identifier : 0, target: tgt, clientX: c.x, clientY: c.y, screenX: c.x, screenY: c.y, pageX: c.x + window.scrollX, pageY: c.y + window.scrollY});
                    return new TouchEvent(type, {bubbles: true, cancelable: true, composed: true, view: window, changedTouches: [t], touches: type === 'touchmove' ? [t] : [], targetTouches: type === 'touchmove' ? [t] : []});
                }
            } catch (err) { /* this kind of event cannot be built here */ }
            return null;
        }
        const innermost = (e) => {
            try {
                const path = e.composedPath && e.composedPath();
                if (path && path.length && path[0] && path[0].dispatchEvent) return path[0];
            } catch (err) { /* use the plain target */ }
            return e.target;
        };
        const DOWN_TYPES = {pointerdown: 1, mousedown: 1, touchstart: 1};
        const UP_TYPES = {pointerup: 1, mouseup: 1, touchend: 1, pointercancel: 1, touchcancel: 1};
        function onDown(e) {
            if (e.__chh || !DOWN_TYPES[e.type]) return;
            press.down = true;
            press.since = Date.now();
            if (!st || st.released) return;
            const p = pointOf(e), sq = squareAt(p.x, p.y);
            if (sq < 0) return;
            if (st.allow.has(sq)) {
                down = {sq, x: p.x, y: p.y, t: Date.now(), sent: {}, target: innermost(e)};
                return;
            }
            down = null;
            stop(e);                            // a touch on a blocked square: nothing happens, however often it is tried
        }
        function onUp(e) {
            if (e.__chh || !UP_TYPES[e.type]) return;
            press.down = false;
            press.upAt = Date.now();
            if (!st || st.released) return;
            const p = pointOf(e);
            const d = down;
            if (blockedAt(p.x, p.y)) {
                stop(e);
                // A piece was picked up on a box square and dropped on a blocked one. The page never hears about the drop: instead it gets the same
                // gesture again, but ending on the box square it started from (first a move there, then the release), sent to the element the gesture
                // began on, so that the piece goes back. A gesture ends with several events (pointerup, mouseup, touchend): each kind is replayed once.
                if (d && !d.sent[e.type] && Date.now() - d.t < 120000) {
                    d.sent[e.type] = true;
                    const c = centreOf(d.sq);
                    const kinds = /^pointer/.test(e.type) ? ['pointermove', e.type] : /^touch/.test(e.type) ? ['touchmove', e.type] : ['mousemove', e.type];
                    const target = (d.target && d.target.isConnected ? d.target : null) || document.elementFromPoint(c.x, c.y) || document.body;
                    for (const kind of kinds) {
                        const n = synth(e, kind, c);
                        if (!n) continue;
                        n.__chh = true;
                        try { target.dispatchEvent(n); } catch (err) { /* the page keeps the piece in its hand: tapping the box square puts it down */ }
                    }
                }
            }
            if (d) {
                clearTimeout(downTimer);
                downTimer = setTimeout(() => { if (down === d) down = null; }, 500);        // the other release events of the same gesture still follow
            }
        }
        function onClick(e) {
            if (!st || st.released || e.__chh) return;
            const p = pointOf(e);
            if (blockedAt(p.x, p.y)) stop(e);
        }
        const opts = {capture: true, passive: false};
        for (const t of Object.keys(DOWN_TYPES)) window.addEventListener(t, onDown, opts);
        for (const t of Object.keys(UP_TYPES)) window.addEventListener(t, onUp, opts);
        window.addEventListener('blur', () => { press.down = false; press.upAt = Date.now(); });
        for (const t of ['click', 'dblclick', 'auxclick', 'contextmenu']) window.addEventListener(t, onClick, opts);

        function free() {
            if (!st) return;
            st.released = true;
            host.textContent = '';
            onFree();
        }
        const sameSet = (a, b) => a.size === b.size && [...a].every((x) => b.has(x));
        return {
            host,
            /**
             * @param allow squares that stay free (the squares of every move that is shown; a promotion frees the whole file of the target)
             * @param sig   the position the blocker belongs to. Showing it again for the same position keeps the gesture that is going on.
             */
            show(el, flipped, allow, mode, sig) {
                const set = new Set(allow);
                if (st && !st.released && st.el === el && st.flipped === flipped && st.mode === mode && st.sig === sig && sameSet(st.allow, set)) return;
                const same = !!st && !st.released && st.sig === sig && st.el === el;       // the same position: only the free squares change
                st = {el, flipped, allow: set, mode, released: false, sig};
                if (!same) down = null;
                lastRect = '';
                build();
                if (!host.isConnected) document.documentElement.appendChild(host);
                place();
                if (!raf) raf = requestAnimationFrame(loop);
            },
            clear() {
                st = null;
                clearTimeout(downTimer);
                down = null;
                host.textContent = '';
                host.style.width = host.style.height = '0';
            },
            active: () => !!st && !st.released,
            released: () => !!st && st.released,
            sig: () => (st ? st.sig : null),
            /** A finger or the mouse button is down on the page, or was a moment ago. */
            held() {
                const now = Date.now();
                if (press.down) return now - press.since < 20000;
                return now - press.upAt < 450;
            },
            free,
            set onFree(f) { onFree = f; },
            blockedAt, squareAt
        };
    })();

    // ====================================================================== the site's own arrows (the green hint arrow of chess.com, the shapes of Lichess)
    const siteArrows = (() => {
        const css = 'wc-chess-board .arrows,wc-chess-board svg.arrows,wc-chess-board [class*="arrow" i],chess-board .arrows,.board .arrows,svg.arrows{display:none !important}';
        let node = null;
        return {
            set(on) {
                if (on && !node) {
                    node = document.createElement('style');
                    node.setAttribute('data-chh', 'hide-arrows');
                    node.textContent = css;
                    (document.head || document.documentElement).appendChild(node);
                } else if (!on && node) {
                    node.remove();
                    node = null;
                }
            },
            on: () => !!node
        };
    })();

    // ====================================================================== the helper window (the same look and buttons as the app's floating window)
    const FEATURES = [
        ['power', 'Helper ON / OFF'], ['engine', 'Engine: Stockfish 19 / Patricia 5.1'], ['mate', 'Fast Checkmate 100%'], ['draws', 'Avoid draws'],
        ['human', 'Human-Like'], ['hidedebug', 'Hide debug'], ['rating', 'Rating (read from the page)'], ['think', 'Think time'],
        ['side', 'My piece'], ['both', 'Both sides'], ['auto', 'Auto move'], ['delay', 'Auto move delay'], ['three', 'Best / Mid / Worst boxes'], ['block', 'Block other squares'],
        ['line', 'Show best line'], ['gambit', 'Traps and gambits'], ['predict', 'Predict the opponent'], ['arrows', 'Hide the site arrows'],
        ['sound', 'Turn sound'], ['opening', 'Show opening'],
        ['danger', 'Danger check'], ['safemove', 'Safe-Move mode'], ['openingplus', 'Opening + opponent replies'],
        ['smartclock', 'Smart Clock (risk)'], ['brilliant', 'Brilliant Mode'], ['premove', 'Premove hint'],
        ['device', 'Device (PC / Mobile)'], ['howto', 'How to use']
    ];
    const HOW_TO = 'The window opens by itself when a chess board is on the page. Scroll this window if it is long.\n\n' +
        '• It reads the board, whose turn it is, the ratings and the clocks from the page. On YOUR turn the boxes and the arrow show the move; after you play it waits for your opponent.\n' +
        '• Blue = the best move, yellow = a middle move, red = the worst move. Each box has its win chance (or M3 = mate in 3).\n' +
        '• Engine: Stockfish 19 (normal) or Patricia 5.1 (Aggressive: attacks and checks, but only when Stockfish rates the move safe). The best move comes from a deep narrow search, close moves are checked deeper and the Best / Mid / Worst boxes come from a separate short wide pass. The line "Engine: ... depth ... nodes" shows the real search.\n' +
        '• Human-Like OFF: the real engine move, full strength. ON: a Stockfish-guided human of your rating. When the opponent\'s rating on the page is higher than yours it plays just below the opponent (enemy 2500, you 2000 = plays like 2450). The accuracy of the whole game stays between 70 and 85 %.\n' +
        '• Traps and gambits: Traps = sound moves from a book that set traps. Every book move is checked by the live engine first. "Opening" picks one opening from the book.\n' +
        '• Predict the opponent: while the opponent thinks, the engine guesses his move and prepares your answer, so it is shown at once when he plays it.\n' +
        '• Block other squares (On or Black): while moves are shown, every square except the box squares is covered and cannot be touched, so you cannot misclick. A piece dropped on a covered square goes back to where it came from, and the cover stays however often you try. It is gone only when you play one of the shown moves. Turn the button OFF, or press Alt+H, to free the board. (Lichess ignores moves that a script sends, so there the piece may not go back by itself.)\n' +
        '• Auto move: plays the suggested move on the board by itself, on any page with a board. It detects the website (chess.com, lichess.org or another chess site) and moves the piece the way that site accepts it (the board\'s own move on chess.com, the page\'s own connection on Lichess, mouse / pointer / touch events elsewhere). Tap the button to turn it ON or OFF; the switch is remembered on this browser.\n' +
        '• Auto move delay: type it in the box. "Human" plays like a person: the timing works like Smart Clock (risk) but varies every move, thinks longer on hard/dangerous positions, is quick on easy or obvious moves and plays at bullet pace when the clock is low. A time like "1s" or "0.5s" (or "300ms") is exact: the search is fitted inside it and the move is played exactly then. "0" or blank means no delay.\n' +
        '• Turn sound: a short two-tone beep when it becomes your turn (tap to turn it ON or OFF).\n' +
        '• Show opening: shows the name of the opening from the book when the position is in it.\n' +
        '• Danger check: before a move is shown, a red "Danger" tag flags a hanging piece, a fork, a pin or mate in 2.\n' +
        '• Safe-Move mode: when you are ahead it picks the lowest-risk move and never a trick or a gambit.\n' +
        '• Opening + opponent replies: shows the opening name and the opponent\'s top 2 replies.\n' +
        '• Smart Clock (risk): more time on critical moves, instant under 10 s, anti-flag mode in bullet. With Auto move ON it also shortens the Auto move delay as YOUR clock runs down, like a premove: under 15 s 40 % of the delay (0.5 s -> 0.2 s), under 10 s 20 %, 5 s or less 4 % (0.02 s). The clock is read from the page.\n' +
        '• Brilliant Mode: when the position has a real Brilliant move (a sacrifice the engine still rates the best, in a position that is not already won), it plays it. The search takes the same time. No Brilliant move: the normal move.\n' +
        '• Premove hint: when your best reply is the same against the opponent\'s top 2 moves, it says so.\n' +
        '• Device: a PC or laptop gets the PC layout, a phone gets the mobile layout (bigger buttons, touch first).\n' +
        '• Think time: Instant, Fast, Normal, Deep. With little time on your clock it thinks faster by itself.\n' +
        '• Hide the site arrows: hides the green hint arrow of chess.com.\n' +
        '• Variants (Crazyhouse, Chess960, Horde, King of the Hill, Three-check, Antichess, Atomic, Racing Kings): the engines only know normal chess, so the helper says so instead of suggesting a move that could be illegal. If the page is really normal chess, tap "work anyway".\n' +
        '• ⚙ hides or shows the buttons, long-press ⚙ to choose which buttons are shown.';

    const panel = (() => {
        const host = document.createElement('div');
        host.style.cssText = 'position:fixed;z-index:2147483600;left:0;top:0;';
        const root = host.attachShadow({mode: 'open'});
        root.innerHTML = '<style>' +
            ':host{all:initial}.card{font:13px/1.35 system-ui,sans-serif;color:#e8ecf4;background:#1F2430;border-radius:14px;width:min(300px,92vw);box-shadow:0 6px 26px rgba(0,0,0,.55);overflow:hidden}' +
            '.bar{display:flex;align-items:center;gap:4px;padding:6px 8px;background:#11151C;cursor:grab;touch-action:none;user-select:none}' +
            '.bar b{flex:1;font-size:15px;color:#00E000;white-space:nowrap}.bar button{all:unset;cursor:pointer;padding:2px 9px;font-size:17px;color:#cfd6e6}' +
            '.body{padding:8px 9px 10px;display:flex;flex-direction:column;gap:6px;max-height:min(76vh,640px);overflow-y:auto;overscroll-behavior:contain;-webkit-overflow-scrolling:touch}' +
            '.status{white-space:pre-wrap;min-height:34px;font-size:13px}.move{font-weight:700;color:#7cc4ff;font-size:14px}' +
            '.dbg{white-space:pre-wrap;font-size:11px;color:#9aa4bd}.warn{color:#ffb74d}' +
            '.row{display:flex;gap:6px}.row>*{flex:1;min-width:0}' +
            'button.b,input{all:unset;box-sizing:border-box;background:#323A4D;color:#fff;border-radius:8px;padding:7px 8px;text-align:center;cursor:pointer;min-width:0;font-size:12.5px}' +
            'button.b.on{background:#1B4A24}input{cursor:text;background:#161a24;border:1px solid #3d4660;text-align:left}' +
            '.how{white-space:pre-wrap;font-size:12px;color:#cdd5e6;background:#161a24;border-radius:8px;padding:8px;max-height:260px;overflow-y:auto;overscroll-behavior:contain}.rate{font-size:12px;color:#9fd2ff;background:#161a24;border-radius:8px;padding:6px 8px}' +
            '.pick{display:flex;flex-direction:column;gap:4px}.ask{background:#3b2f12;border:1px solid #c58b1c;border-radius:10px;padding:8px;display:flex;flex-direction:column;gap:6px}.ask .t{white-space:pre-wrap;font-size:12px;color:#ffe3a3}' +
            '.opening{font-size:11.5px;color:#9fd2ff;background:#161a24;border-radius:6px;padding:5px 7px}' +
            '.card.mobile{width:min(300px,96vw)}.card.mobile button.b,.card.mobile input{padding:10px 8px;font-size:13.5px}.card.mobile .status{font-size:14px}' +
            '</style>' +
            '<div class="card" id="card"><div class="bar" id="drag"><b id="title">Chess Kingn't</b><button id="gear" title="Tap: hide / show the buttons. Long-press: choose the buttons">⚙</button><button id="min" title="Collapse">–</button><button id="close" title="Close">✕</button></div>' +
            '<div class="body" id="body"><div class="opening" id="opening" style="display:none"></div><div class="opening" id="info" style="display:none"></div><div id="ask"></div><div class="status" id="status">Looking for a chess board…</div><div class="rate" id="rate" style="display:none"></div><div class="dbg" id="dbg"></div><div id="feat"></div></div></div>';
        const $ = (id) => root.getElementById(id);
        const el = (tag, cls, text) => {
            const e = document.createElement(tag);
            if (cls) e.className = cls;
            if (text !== undefined) e.textContent = text;
            return e;
        };
        const api = {host, onChange() {}, onClose() {}, debugLines: [], engineInfo: () => ''};
        const shown = (k) => settings.shown[k] !== false;
        let howOpen = false, choosing = false, pickingGambit = false;
        let asking = null;                                  // {text, yesLabel, onYes}: a question shown inside the window (a page dialog may be blocked)

        const btn = (label, on, fn) => {
            const b = el('button', 'b' + (on ? ' on' : ''), label);
            b.addEventListener('click', fn);
            return b;
        };
        const row = (...items) => {
            const r = el('div', 'row');
            for (const i of items) if (i) r.appendChild(i);
            return r.childNodes.length ? r : null;
        };
        const changed = () => {
            api.refresh();
            api.onChange();
        };

        function buildFeatures() {
            const f = $('feat');
            f.textContent = '';
            f.style.cssText = 'display:flex;flex-direction:column;gap:6px';
            if (choosing) {
                const p = el('div', 'pick');
                p.appendChild(el('div', 'dbg', 'Choose the buttons that are shown:'));
                for (const [k, name] of FEATURES) {
                    p.appendChild(btn(name + ': ' + (shown(k) ? 'SHOWN' : 'HIDDEN'), shown(k), () => {
                        const m = Object.assign({}, settings.shown);
                        m[k] = !shown(k);
                        save('shown', m);
                        buildFeatures();
                    }));
                }
                p.appendChild(btn('Done', false, () => {
                    choosing = false;
                    api.refresh();
                }));
                f.appendChild(p);
                return;
            }
            if (pickingGambit) {
                const p = el('div', 'pick');
                p.appendChild(el('div', 'dbg', 'Choose the opening to play from the book (W = White plays it, B = Black plays it):'));
                p.appendChild(btn('Any opening (the whole book)', !settings.gambitName, () => { save('gambitName', ''); pickingGambit = false; changed(); }));
                for (const {name, side} of gambits.names()) {
                    p.appendChild(btn(name + ' (' + (side === 'w' ? 'W' : 'B') + ')', settings.gambitName === name, () => {
                        save('gambitName', name);
                        pickingGambit = false;
                        changed();
                    }));
                }
                p.appendChild(btn('Cancel', false, () => { pickingGambit = false; buildFeatures(); }));
                f.appendChild(p);
                return;
            }
            if (!settings.features) return;
            if (shown('power')) f.appendChild(btn('Helper: ' + (settings.enabled ? 'ON' : 'OFF'), settings.enabled, () => { save('enabled', !settings.enabled); changed(); }));
            if (shown('engine')) {
                f.appendChild(btn(settings.aggressive ? 'Engine: AGGRESSIVE - Patricia 5.1 (tap for NORMAL: Stockfish 19)' : 'Engine: NORMAL - Stockfish 19 (tap for AGGRESSIVE: Patricia 5.1)',
                    settings.aggressive, () => { save('aggressive', !settings.aggressive); changed(); }));
            }
            const r1 = row(shown('mate') && btn('Fast Checkmate 100%', settings.fastMate, () => { save('fastMate', !settings.fastMate); changed(); }),
                shown('draws') && btn('Avoid draws', settings.avoidDraws, () => { save('avoidDraws', !settings.avoidDraws); changed(); }));
            if (r1) f.appendChild(r1);
            const r2 = row(shown('human') && btn('Human-Like', settings.human, () => { save('human', !settings.human); changed(); }),
                shown('hidedebug') && btn('Hide debug', settings.hideDebug, () => { save('hideDebug', !settings.hideDebug); changed(); }));
            if (r2) f.appendChild(r2);
            const sideName = {auto: 'Auto', w: 'White', b: 'Black'};
            const r3 = row(shown('think') && btn('Think time: ' + THINK_NAMES[settings.thinkLevel], false, () => { save('thinkLevel', (settings.thinkLevel + 1) % THINK_NAMES.length); changed(); }),
                shown('side') && btn('My piece: ' + sideName[settings.side], false, () => { save('side', settings.side === 'auto' ? 'w' : settings.side === 'w' ? 'b' : 'auto'); changed(); }));
            if (r3) f.appendChild(r3);
            if (shown('rating')) {
                const idx = RATING_CYCLE.indexOf(settings.rating);
                f.appendChild(btn('Rating: ' + (settings.rating === 'auto' ? 'AUTO (read from the page)' : settings.rating + ' (set by hand)') + ' · tap to change', settings.rating !== 'auto',
                    () => { save('rating', RATING_CYCLE[(idx + 1) % RATING_CYCLE.length]); changed(); }));
            }
            if (shown('both')) f.appendChild(btn('Both sides: ' + (settings.both ? 'ON (show every turn)' : 'OFF (my turn only)'), settings.both, () => { save('both', !settings.both); changed(); }));
            if (shown('auto')) {
                f.appendChild(btn('Auto move: ' + (settings.automove ? 'ON (plays my moves)' : 'OFF'), settings.automove, () => {
                    save('automove', !settings.automove);
                    changed();
                }));
            }
            if (shown('delay')) {                                     // free text: "Human", "1s", "0.5s" ...
                const inp = document.createElement('input');
                inp.type = 'text';
                inp.placeholder = '1s / 0.5s / 0.05s';
                inp.title = 'Auto move delay in seconds: 1s, 0.5s, 0.05s, 0.01s (0 = no delay). The same on every website.';
                inp.value = autoDelayText(settings.autoDelay);
                inp.addEventListener('change', () => {
                    const p = parseAutoDelay(inp.value);
                    if (!p) { inp.value = autoDelayText(settings.autoDelay); return; }
                    save('autoDelay', p.ms);
                    inp.value = autoDelayText(settings.autoDelay);
                    changed();
                });
                f.appendChild(inp);
                const ad = autoDelayModel();
                f.appendChild(el('div', 'dbg', 'Auto move delay: ' + (ad.ms ? autoDelayText(ad.ms) + ' (exact, the same on every website)' : 'none') + '. Type seconds like 1s, 0.5s, 0.05s or 0.01s.'));
            }
            if (shown('three')) f.appendChild(btn('Best / Mid / Worst boxes: ' + (settings.three ? 'ON' : 'OFF'), settings.three, () => { save('three', !settings.three); changed(); }));
            if (shown('block')) f.appendChild(btn('Block other squares: ' + BLOCK_NAMES[settings.block], settings.block > 0, () => { save('block', (settings.block + 1) % BLOCK_NAMES.length); changed(); }));
            if (shown('line')) f.appendChild(btn('Show best line: ' + (settings.lineShown ? 'ON' : 'OFF'), settings.lineShown, () => { save('lineShown', !settings.lineShown); changed(); }));
            if (shown('gambit')) {
                f.appendChild(btn('Traps and gambits: ' + GAMBIT_NAMES[settings.gambit] + ' (tap to change)', settings.gambit > 0, () => { save('gambit', (settings.gambit + 1) % GAMBIT_NAMES.length); changed(); }));
                if (settings.gambit > 0) {
                    f.appendChild(btn('Opening: ' + (settings.gambitName || 'Any opening') + ' (tap to choose)', !!settings.gambitName, () => {
                        pickingGambit = !pickingGambit;
                        buildFeatures();
                    }));
                }
            }
            if (shown('predict')) f.appendChild(btn('Predict opponent: ' + (settings.predict ? 'ON' : 'OFF'), settings.predict, () => { save('predict', !settings.predict); changed(); }));
            if (shown('arrows')) f.appendChild(btn('Hide the site arrows: ' + (settings.hideArrows ? 'ON' : 'OFF'), settings.hideArrows, () => { save('hideArrows', !settings.hideArrows); changed(); }));
            const r5 = row(shown('sound') && btn('Turn sound: ' + (settings.sound ? 'ON' : 'OFF'), settings.sound, () => { save('sound', !settings.sound); changed(); }),
                shown('opening') && btn('Show opening: ' + (settings.opening ? 'ON' : 'OFF'), settings.opening, () => { save('opening', !settings.opening); changed(); }));
            if (r5) f.appendChild(r5);
            const t1 = row(shown('danger') && btn('Danger check: ' + (settings.danger ? 'ON' : 'OFF'), settings.danger, () => { save('danger', !settings.danger); changed(); }));
            if (t1) f.appendChild(t1);
            const t2 = row(shown('safemove') && btn('Safe-Move mode: ' + (settings.safeMode ? 'ON' : 'OFF'), settings.safeMode, () => { save('safeMode', !settings.safeMode); changed(); }),
                shown('openingplus') && btn('Opening + replies: ' + (settings.openingReplies ? 'ON' : 'OFF'), settings.openingReplies, () => { save('openingReplies', !settings.openingReplies); changed(); }));
            if (t2) f.appendChild(t2);
            const t3 = row(shown('smartclock') && btn('Smart Clock (risk): ' + (settings.smartClock ? 'ON' : 'OFF'), settings.smartClock, () => { save('smartClock', !settings.smartClock); changed(); }),
                shown('premove') && btn('Premove hint: ' + (settings.premoveHint ? 'ON' : 'OFF'), settings.premoveHint, () => { save('premoveHint', !settings.premoveHint); changed(); }));
            if (t3) f.appendChild(t3);
            if (shown('brilliant')) f.appendChild(btn('Brilliant Mode: ' + (settings.brilliantMode ? 'ON' : 'OFF'), settings.brilliantMode, () => { save('brilliantMode', !settings.brilliantMode); changed(); }));
            if (shown('device')) {
                const dv = settings.deviceMode === 'auto' ? 'Auto (' + deviceKind() + ' layout)' : settings.deviceMode === 'mobile' ? 'Mobile' : 'PC / laptop';
                f.appendChild(btn('Device: ' + dv + ' (tap to change)', settings.deviceMode !== 'auto', () => {
                    save('deviceMode', DEVICE_MODES[(Math.max(0, DEVICE_MODES.indexOf(settings.deviceMode)) + 1) % DEVICE_MODES.length]);
                    changed();
                }));
            }
            if (shown('howto')) {
                f.appendChild(btn('How to use', howOpen, () => { howOpen = !howOpen; buildFeatures(); }));
                if (howOpen) f.appendChild(el('div', 'how', HOW_TO));
            }
        }

        api.ask = (text, yesLabel, onYes) => {
            asking = {text, yesLabel, onYes};
            api.renderAsk();
        };
        api.clearAsk = () => {
            if (!asking) return;
            asking = null;
            api.renderAsk();
        };
        api.renderAsk = () => {
            const box = $('ask');
            box.textContent = '';
            if (!asking) return;
            const d = el('div', 'ask');
            d.appendChild(el('div', 't', asking.text));
            const a = asking;
            d.appendChild(row(btn(a.yesLabel, true, () => { asking = null; api.renderAsk(); a.onYes(); }), btn('No', false, () => { asking = null; api.renderAsk(); })));
            box.appendChild(d);
            if (settings.collapsed) { save('collapsed', false); api.refresh(); }
        };
        api.setInfoLines = (lines) => {
            const box = $('info');
            if (!box) return;
            const txt = (lines || []).filter(Boolean).join('\n');
            if (txt) {
                box.style.display = 'block';
                box.textContent = txt;
            } else {
                box.style.display = 'none';
                box.textContent = '';
            }
        };
        api.setOpeningLine = (text) => {
            const o = $('opening');
            if (!o) return;
            if (text) {
                o.style.display = 'block';
                o.textContent = text;
            } else {
                o.style.display = 'none';
                o.textContent = '';
            }
        };
        api.setRatingLine = (rating, used) => {
            const r = $('rate');
            if (!shown('rating')) { r.style.display = 'none'; return; }
            r.style.display = 'block';
            const have = rating && (rating.me || rating.opp);
            const usedN = Number(used) || 0;
            const adapt = have && rating.opp && rating.me && rating.opp > rating.me && usedN > rating.me ? ' (just below the higher-rated opponent)' : '';
            r.textContent = 'Rating: you ' + (rating && rating.me ? rating.me : '?') + ' · opponent ' + (rating && rating.opp ? rating.opp : '?') + (have ? ' (read from the page)' : ' (not shown on this page)') +
                '\nHuman-Like plays like: ' + (used || 'a default rating (1500)') + adapt;
        };
        api.setStatus = (text, move, warn) => {
            const s = $('status');
            s.textContent = '';
            if (move) s.appendChild(el('div', 'move', move));
            s.appendChild(el('div', warn ? 'warn' : '', text || ''));
        };
        api.refresh = () => {
            const card = $('card');
            const mobile = deviceKind() === 'mobile';
            if (card) card.classList.toggle('mobile', mobile);
            $('body').style.display = settings.collapsed ? 'none' : 'flex';
            buildFeatures();
            const d = $('dbg');
            d.style.display = settings.hideDebug ? 'none' : 'block';
            d.textContent = api.debugLines.join('\n');
        };
        api.setDebug = (lines) => {
            api.debugLines = lines;
            const d = $('dbg');
            if (!settings.hideDebug) d.textContent = lines.join('\n');
        };

        function clampPos() {
            const w = window.innerWidth, h = window.innerHeight;
            const x = settings.x === null ? Math.max(0, w - 316) : settings.x;
            host.style.left = Math.max(0, Math.min(w - 60, x)) + 'px';
            host.style.top = Math.max(0, Math.min(h - 40, settings.y)) + 'px';
        }
        let drag = null;
        const bar = $('drag');
        bar.addEventListener('pointerdown', (e) => {
            if (e.target.tagName === 'BUTTON') return;
            drag = {dx: e.clientX - host.offsetLeft, dy: e.clientY - host.offsetTop};
            bar.setPointerCapture(e.pointerId);
        });
        bar.addEventListener('pointermove', (e) => {
            if (!drag) return;
            host.style.left = e.clientX - drag.dx + 'px';
            host.style.top = e.clientY - drag.dy + 'px';
        });
        bar.addEventListener('pointerup', () => {
            if (!drag) return;
            drag = null;
            save('x', host.offsetLeft);
            save('y', host.offsetTop);
            clampPos();
        });
        $('min').addEventListener('click', () => { save('collapsed', !settings.collapsed); api.refresh(); });
        let pressTimer = 0, longPressed = false;
        const gear = $('gear');
        gear.addEventListener('pointerdown', () => {
            longPressed = false;
            pressTimer = setTimeout(() => { longPressed = true; choosing = true; if (settings.collapsed) save('collapsed', false); api.refresh(); }, 600);
        });
        const cancelPress = () => clearTimeout(pressTimer);
        gear.addEventListener('pointerup', cancelPress);
        gear.addEventListener('pointerleave', cancelPress);
        gear.addEventListener('click', () => {
            if (longPressed) return;
            choosing = false;
            save('features', !settings.features);
            api.refresh();
        });
        let closeArm = 0;
        $('close').addEventListener('click', () => {
            const b = $('close');
            if (!closeArm) {                                            // window.confirm() always answers "no" in app WebViews, so ask on the button itself
                b.textContent = 'Close?';
                closeArm = setTimeout(() => { closeArm = 0; b.textContent = '✕'; }, 2500);
                return;
            }
            clearTimeout(closeArm);
            host.remove();
            api.onClose();
        });
        window.addEventListener('resize', clampPos);
        api.mount = () => {
            if (!host.isConnected) document.documentElement.appendChild(host);
            clampPos();
            api.refresh();
        };
        return api;
    })();

    // ====================================================================== the main loop
    const tracker = new PositionTracker();
    const meter = new Meter();
    const seen = new Map();                                   // position -> how often it was seen (for "Avoid draws")
    const S = {
        job: 0, stableSig: '', stableCount: 0, actedSig: '', lastPos: '', mounted: false, closed: false, lastRd: null, lostSince: 0,
        everFound: false, expectBoard: null, expectAcc: null, mine: 'w', turn: null, guessed: false, trail: [], thinking: false, thinkMsg: '',
        rating: {me: null, opp: null}, clocks: {me: null, opp: null}, result: null, resultSig: '', tPage: 0, tRating: 0,
        game: {positions: [], moves: []}, evals: new Map(), plies: [], pre: null, predLine: '', engineLine: '', hidden: false,
        posAt: 0, curFen: '', soundKey: '',
        oppTimes: [], turnAt: 0, dangerLine: '', tbLine: '', openLine: '', oppLine: '', premoveLine: '', oppStyle: '', adapterLine: '', tbFen: '', tbJob: 0
    };
    const sideName = (c) => (c === 'w' ? 'White' : 'Black');
    const keyOf = (board, turn) => board.join('') + turn;
    const clockMe = () => (S.clocks.me !== null && S.clocks.me !== undefined ? S.clocks.me : null);
    const lowClock = (n) => clockMe() !== null && clockMe() < n;
    /** The Auto move delay now: with Smart Clock ON it shrinks as the clock runs down (smartDelayMs). */
    const autoDelayNow = () => { const ms = autoDelayModel().ms; return settings.smartClock ? smartDelayMs(ms, clockMe()) : ms; };
    /** Reads the clocks right now (not up to 0.7 s old), so the Smart Clock tier is the right one. */
    function freshClocks() {
        try {
            const r = readBoard();
            if (!r) return;
            const c = readClocks(r, S.mine === r.bottom);
            if (c.me !== null && c.me !== undefined) S.clocks = {me: c.me, opp: c.opp};
        } catch (e) { /* the page shows no clock */ }
    }
    /** A search that is still running for a position nobody looks at any more is stopped. */
    function stopAll() {
        for (const k of ['sf', 'pat']) {
            const e = Engines[k].engine;
            if (e && e.abort) e.abort();
        }
    }
    const fmtNum = (n) => (n >= 1e6 ? (n / 1e6).toFixed(1) + 'M' : n >= 1e3 ? Math.round(n / 1e3) + 'k' : String(n));
    /** "Stockfish 19 · depth 22 · 2.4M nodes · 1.3 s": the proof that a real search ran. */
    function engineText(info) {
        if (!info) return '';
        if (info.kind === 'cloud') return '⚠ ' + info.engine + ': an answer from a database, not a search on your device';
        const parts = [info.engine];
        if (info.depth) parts.push('depth ' + info.depth);
        if (info.nodes) parts.push(fmtNum(info.nodes) + ' nodes');
        if (info.nps) parts.push(fmtNum(info.nps) + ' n/s');
        if (info.ms) parts.push((info.ms / 1000).toFixed(1) + ' s');
        return parts.join(' · ');
    }
    const winLabel = (cp, mate) => {
        if (mate !== null && mate !== undefined) return mate > 0 ? 'M' + mate : '-M' + Math.abs(mate);
        if (cp === null || cp === undefined) return '';
        return Math.round(winPct(cp)) + '%';
    };
    /** Human-Like rating: a rating set by hand, or (auto) mine read from the page — raised to just below a higher-rated opponent. */
    const pickRating = () => effectiveElo(S.rating.me, S.rating.opp, settings.rating);
    /** The first moves of a line in short notation (an approximation: "Nf3 Nc6 Bb5"; two pieces that can go to the same square are not told apart). */
    function lineText(board, pv, n) {
        const out = [];
        let b = board.slice();
        for (const u of (pv || []).slice(0, n || 6)) {
            const mv = parseUci(u);
            if (!mv || b[mv.from] === '.') break;
            const pc = b[mv.from], kind = pc.toLowerCase(), cap = b[mv.to] !== '.' || (kind === 'p' && fileOf(mv.from) !== fileOf(mv.to));
            let t;
            if (kind === 'k' && Math.abs(fileOf(mv.to) - fileOf(mv.from)) === 2) t = fileOf(mv.to) > fileOf(mv.from) ? 'O-O' : 'O-O-O';
            else t = (kind === 'p' ? (cap ? FILES[fileOf(mv.from)] : '') : kind.toUpperCase()) + (cap ? 'x' : '') + sqName(mv.to) + (mv.promo ? '=' + mv.promo.toUpperCase() : '');
            b = applyUci(b, u);
            const next = colorOf(pc) === 'w' ? 'b' : 'w';
            if (kingAttacked(b, next)) t += '+';
            out.push(t);
        }
        return out.join(' ');
    }
    const scoreOfGame = () => {
        const r = S.result;
        if (!r) return '';
        const w = r.winner === 'me' ? S.mine : r.winner === 'opp' ? other(S.mine) : (r.winner === 'w' || r.winner === 'b') ? r.winner : r.winner === 'draw' ? 'd' : null;
        return w === 'w' ? '1-0' : w === 'b' ? '0-1' : w === 'd' ? '½-½' : '';
    };

    function resultWords(r) {
        const who = r.winner === 'me' ? 'You won' : r.winner === 'opp' ? 'You lost' : r.winner === 'draw' ? 'Draw' : r.winner === 'w' ? 'White won' : r.winner === 'b' ? 'Black won' : 'Game over';
        const how = {checkmate: 'checkmate', resign: r.winner === 'me' ? 'the opponent gave up (resigned)' : r.winner === 'opp' ? 'you resigned' : 'resigned', timeout: 'on time', abandon: 'the game was abandoned', draw: '', over: ''}[r.how] || '';
        return {who, how, line: who + (how ? ' · ' + how : '')};
    }
    function debugLines() {
        const rd = S.lastRd;
        const out = [];
        out.push('Reader: ' + (rd ? (rd.adapter || rd.kind) + ', board at the bottom: ' + sideName(rd.bottom) : 'no board') + ' · I am ' + sideName(S.mine) + ' · turn: ' + (S.turn ? sideName(S.turn) : '?') + (S.guessed ? ' (guessed)' : ''));
        if (SITE_ADAPTER_ERRORS.length) out.push('Adapter errors: ' + SITE_ADAPTER_ERRORS.join(' | '));
        if (S.adapterLine) out.push(S.adapterLine);
        if (settings.oppProfile && S.oppLine) out.push(S.oppLine);
        out.push(SF_NAME + ': ' + (Engines.sf.note || 'not started yet'));
        if (Engines.sfFull.state !== 'idle') out.push(SF_FULL_NAME + ': ' + (Engines.sfFull.note || 'not started yet'));
        out.push(PAT_NAME + ': ' + (Engines.pat.note || 'not started yet'));
        if (S.engineLine) out.push('Last search: ' + S.engineLine);
        const adapt = S.rating.opp && S.rating.me && S.rating.opp > S.rating.me && settings.rating === 'auto' ? ' (opponent adapted)' : '';
        out.push('Rating read from the page: me ' + (S.rating.me || '?') + ', opponent ' + (S.rating.opp || '?') + ' → plays like ' + (pickRating() || 'the default') + adapt + (settings.rating !== 'auto' ? ' (set by hand)' : ''));
        out.push('Clock: me ' + (S.clocks.me === null ? '?' : S.clocks.me.toFixed(0) + ' s') + ', opponent ' + (S.clocks.opp === null ? '?' : S.clocks.opp.toFixed(0) + ' s') + (lowClock(30) ? ' (low: faster thinking)' : ''));
        out.push('Game: ' + S.game.moves.length + ' moves recorded · ' + (S.result ? 'RESULT: ' + resultWords(S.result).line : 'running'));
        out.push('Accuracy of my moves so far: ' + (meter.n ? meter.mean().toFixed(1) + ' % over ' + meter.n + ' moves' : 'no move yet') + ' (Human-Like aims at ' + (meter.target ? meter.target.toFixed(0) : ACC.TARGET) + ' %, inside ' + ACC.LOW + '-' + ACC.HIGH + ' %)');
        if (S.pre) out.push('Prediction: ' + (S.pre.text || '…') + (S.pre.res ? ' → my answer is ready' : ' → preparing my answer'));
        const bs = gambits.stats();
        out.push('Book: ' + bs.lines + ' lines · ' + GAMBIT_NAMES[settings.gambit] + (settings.gambit > 0 && settings.gambitName ? ' · opening: ' + settings.gambitName : ''));
        const ad = autoDelayModel();
        out.push('Auto move: ' + (settings.automove ? 'ON' : 'OFF') + ' · delay ' + (ad.ms ? autoDelayText(ad.ms) + ' (exact)' : 'none') + ' · device: ' + deviceKind() + ' · site: ' + siteKind());
        out.push('Sound: ' + (settings.sound ? 'ON' : 'OFF') + ' · opening: ' + (settings.opening ? 'ON' : 'OFF') + ' · three boxes: ' + (settings.three ? 'ON' : 'OFF'));
        for (const l of automove.log.slice(-14)) out.push('  auto: ' + l);
        for (const t of S.trail) out.push('! ' + t);
        return out;
    }

    const featureInfoLines = () => [settings.siteAdapters && S.adapterLine, settings.tablebase && S.tbLine, settings.danger && S.dangerLine, settings.openingReplies && S.openLine,
        settings.oppProfile && S.oppLine, settings.premoveHint && S.premoveLine].filter(Boolean);
    const refreshInfo = () => { try { panel.setInfoLines(featureInfoLines()); } catch (e) { /* no panel yet */ } };
    function updateOppProfile() {
        if (!settings.oppProfile) { S.oppLine = ''; S.oppStyle = ''; return; }
        try {
            const opp = other(S.mine);
            const prof = opponentProfile(S.plies.filter((p) => p && p.mover === opp), S.oppTimes);
            S.oppStyle = prof.style;
            S.oppLine = prof.text;
        } catch (e) { S.oppLine = ''; }
    }
    function updateDebug() {
        panel.setDebug(debugLines());
        panel.setRatingLine(S.rating, pickRating());
        refreshInfo();
        if (S.thinking) {
            const n = Engines.sf.state === 'loading' ? Engines.sf.note : (Engines.pat.state === 'loading' ? Engines.pat.note : '');
            panel.setStatus(S.thinkMsg + (n ? '\n' + n : ''));
        }
    }
    Engines.onChange = updateDebug;

    function say(text, move, warn) {
        S.thinking = false;
        S.lastText = text;
        S.lastMove = move;
        panel.setStatus(text, move, warn);
        updateDebug();
    }
    /** Adds a line about Auto move under the move that is already shown. */
    function sayAuto(line, warn) {
        if (S.lastText && S.lastText.indexOf(line) >= 0) return;
        S.lastText = (S.lastText ? S.lastText + '\n' : '') + line;
        panel.setStatus(S.lastText, S.lastMove, warn);
    }
    /** The "Auto move: played" line of a move that was played a moment ago (the new position is often shown before the check finishes). */
    const autoNoteText = () => (S.autoNote && Date.now() - S.autoNote.t < 20000 ? '\n' + S.autoNote.text : '');

    // ---------------------------------------------------------------- small extras: turn sound
    let turnAudio = null;
    /** A short two-tone beep when it becomes your turn ("Turn sound"). */
    function playTurnSound() {
        try {
            const AC = window.AudioContext || window.webkitAudioContext;
            if (!AC) return;
            if (!turnAudio) turnAudio = new AC();
            if (turnAudio.state === 'suspended') turnAudio.resume();
            const t0 = turnAudio.currentTime;
            for (const [freq, at, dur] of [[880, 0, 0.11], [1175, 0.13, 0.16]]) {
                const o = turnAudio.createOscillator(), g = turnAudio.createGain();
                o.type = 'sine';
                o.frequency.value = freq;
                g.gain.setValueAtTime(0.0001, t0 + at);
                g.gain.exponentialRampToValueAtTime(0.16, t0 + at + 0.01);
                g.gain.exponentialRampToValueAtTime(0.0001, t0 + at + dur);
                o.connect(g);
                g.connect(turnAudio.destination);
                o.start(t0 + at);
                o.stop(t0 + at + dur + 0.02);
            }
        } catch (e) { /* no sound is possible on this page */ }
    }
    // ---------------------------------------------------------------- what the engine said about every position (for the opponent profile and the prediction)
    function storeEval(key, lines, depth, src) {
        if (!lines || !lines.length) return S.evals.get(key) || null;
        const l0 = lines[0], l1 = lines[1];
        if (l0.cp === null && l0.mate === null) return S.evals.get(key) || null;
        const spread = l1 ? Math.max(0, winPct(lineScore(l0)) - winPct(lineScore(l1))) : null;
        const ev = {win: winPct(lineScore(l0)), cp: l0.cp, mate: l0.mate, best: l0.move, second: l1 ? winPct(lineScore(l1)) : null, spread, pv: (l0.pv || []).slice(0, 8), top: lines.slice(0, 3).map((l) => ({move: l.move, cp: l.cp, mate: l.mate})), depth: l0.depth || depth || 0, over: null, src: src || ''};
        const old = S.evals.get(key);
        if (!old || old.over || ev.depth >= old.depth - 3) S.evals.set(key, ev);
        return S.evals.get(key);
    }
    /** The rating of move i of the recorded game (needs the engine's opinion of both positions). */
    function classifyPly(i) {
        const g = S.game;
        if (i < 0 || i >= g.moves.length) return null;
        const p0 = g.positions[i], p1 = g.positions[i + 1];
        const e0 = S.evals.get(keyOf(p0.board, p0.turn)), e1 = S.evals.get(keyOf(p1.board, p1.turn));
        if (!e0 || !e1 || e0.over) return null;
        const mover = p0.turn, played = g.moves[i];
        const winBefore = e0.win, winAfter = e1.over ? (e1.over === 'mate' ? 100 : 50) : 100 - e1.win;
        let sacrifice = false;
        const p2 = g.positions[i + 2];
        if (p2) {
            const opp = other(mover);
            const d0 = materialOf(p0.board, mover) - materialOf(p0.board, opp), d2 = materialOf(p2.board, mover) - materialOf(p2.board, opp);
            sacrifice = d0 - d2 >= 2 && winAfter >= winBefore - 3;
        }
        const loss = Math.max(0, winBefore - winAfter);
        let cls = classifyMove({winBefore, winAfter, playedIsBest: e0.best === played, secondWin: e0.second, sacrifice, afterSpread: e1 && !e1.over ? e1.spread : null});
        if (loss <= 8 && gambits.isBook(p1.board, p1.turn) && i < 24) cls = 'book';
        const accuracy = cls === 'book' ? Math.max(moveAccuracy(loss), 95) : moveAccuracy(loss);
        return (S.plies[i] = {n: i + 1, mover, move: played, fen: p0.fen, board: p0.board, best: e0.best, pv: e0.pv, winBefore, winAfter, loss, cls, accuracy, cp: e0.cp, mate: e0.mate});
    }
    function classifyLatest() {
        const n = S.game.moves.length;
        classifyPly(n - 2);
        classifyPly(n - 1);
    }
    /** Remembers the position as part of the game that is being played (the opponent profile and the move classification use it). */
    function recordPosition(rd, obs) {
        const g = S.game, cur = {fen: obs.fen, board: rd.board.slice(), turn: obs.turn};
        if (sameBoard(rd.board, START_BOARD)) {                                  // a new game
            S.game = {positions: [cur], moves: []};
            S.plies = [];
            S.evals.clear();
            return;
        }
        const last = g.positions[g.positions.length - 1];
        if (!last) {
            g.positions = [cur];
            return;
        }
        if (sameBoard(last.board, rd.board) && last.turn === obs.turn) return;
        const k = g.positions.findIndex((p) => sameBoard(p.board, rd.board) && p.turn === obs.turn);
        if (k >= 0) {                                                            // a step back in the game (analysis board, take-back)
            g.positions.length = k + 1;
            g.moves.length = k;
            S.plies.length = Math.min(S.plies.length, k);
            return;
        }
        const mv = inferMove(last.board, rd.board);
        const pm = mv ? parseUci(mv) : null;
        if (mv && pm && colorOf(last.board[pm.from]) === last.turn) {
            g.moves.push(mv);
            g.positions.push(cur);
        } else {                                                                 // a jump: another game, two moves at once. Start again from here.
            S.game = {positions: [cur], moves: []};
            S.plies = [];
            S.evals.clear();
        }
    }

    // ---------------------------------------------------------------- the end of the game
    function setResult(r, sig) {
        if (S.result && S.result.how === r.how && S.result.winner === r.winner) return;
        S.result = r;
        S.resultSig = sig || '';
        S.job++;
        stopAll();
        S.pre = null;
        overlay.clear();
        blocker.clear();
        const w = resultWords(r);
        say('GAME OVER: ' + w.line + '.');
    }
    function mateResult(turn, kind, rd) {
        const sig = rd ? rd.board.join('') : '';
        if (kind === 'mate') setResult({how: 'checkmate', winner: other(turn) === S.mine ? 'me' : 'opp', text: 'checkmate'}, sig);
        else setResult({how: 'draw', winner: 'draw', text: 'stalemate'}, sig);
    }
    /** The variant (Crazyhouse, Chess960, Horde, ...) of this page, from its title, address, game headline or board; null for normal chess. */
    function headlineText() {
        let out = '';
        try {
            for (const e of document.querySelectorAll('.game__meta, .setup, .round__app__meta, .variant-link, [class*="variant" i], [class*="game-mode" i]')) {
                out += ' ' + (e.textContent || '').slice(0, 120);
                if (out.length > 500) break;
            }
        } catch (e) { /* no headline */ }
        return out;
    }
    function detectVariant(rd) {
        if (S.variantIgnore === location.host + location.pathname) return null;
        const fb = variantFromBoard(rd.board);
        if (fb) S.variantSeen = fb;
        else if (sameBoard(rd.board, START_BOARD)) S.variantSeen = null;
        return S.variantText || S.variantSeen || null;
    }
    function checkVariantText() {
        const v = variantFromText(document.title + ' ' + location.pathname + ' ' + headlineText());
        if (v !== (S.variantText || null)) {
            S.variantText = v;
            if (S.lastRd && !S.closed) onPosition(S.lastRd, false);
        }
    }
    /** Ratings, clocks and the result box of the page. They cost a little, so they are looked at every so often. */
    function pageInfo(rd) {
        const now = Date.now();
        if (now - S.tPage < 700) return;
        S.tPage = now;
        if (now - (S.tVariant || 0) > 3000) { S.tVariant = now; checkVariantText(); }
        const meBottom = S.mine === rd.bottom;
        try {
            const c = readClocks(rd, meBottom);
            S.clocks = {me: c.me, opp: c.opp};
            if (!settings.hideDebug && now - (S.tDbgClock || 0) > 1500) { S.tDbgClock = now; updateDebug(); }
        } catch (e) { /* no clocks on this page */ }
        if (now - S.tRating > (S.rating.me ? 12000 : 2500)) {
            S.tRating = now;
            try {
                const r = readRatings(rd, meBottom);
                if (r.me !== S.rating.me || r.opp !== S.rating.opp) {
                    S.rating = {me: r.me, opp: r.opp};
                    updateDebug();
                }
            } catch (e) { /* no ratings on this page */ }
        }
        try {
            const res = readResult();
            if (res && !S.result) setResult(res, rd.board.join(''));
        } catch (e) { /* no result box */ }
    }

    /**
     * Auto move: after a suggestion for MY turn it waits a moment (a human-like random time when Human-Like is on), checks that the board
     * is still the same, then plays the move and checks that the board really changed. One try for each position; never two moves at
     * the same time.
     */
    function maybeAutoMove(my, sig, ctx, res, mv, obs) {
        if (!settings.automove || !settings.enabled || S.closed) return;
        if (obs.turn !== S.mine) return;                                                       // never for the opponent's turn
        if (S.guessed) {
            sayAuto('Auto move waits: I am not sure whose turn it is. Set "My piece" to White or Black.', true);
            return;
        }
        const key = sig + obs.turn;
        if (S.autoKey === key) return;
        if (S.autoBusy || automove.busy()) return;
        S.autoKey = key;
        if (settings.smartClock) freshClocks();
        const fast = !settings.smartClock && lowClock(8);                                      // no Smart Clock: still instant when almost flagged
        const ad = {ms: autoDelayNow()};
        const elapsed = S.posAt ? Math.max(0, Date.now() - S.posAt) : 0;
        // A chosen number of seconds is the exact time from when the new position appeared: no extra random wait and nothing
        // added for Human-Like or low clock. The search was fitted inside it (autoThinkBudget), so what is left is the wait.
        const delayMs = ad.ms;
        const wait = fast ? Math.min(delayMs, 80) : autoWaitMs(delayMs, elapsed);
        const tier = settings.smartClock && ad.ms !== autoDelayModel().ms ? ' (Smart Clock, ' + clockMe().toFixed(0) + ' s left)' : '';
        sayAuto(wait > 0 ? 'Auto move: playing in ' + (wait < 1000 ? (wait / 1000).toFixed(2) : (wait / 1000).toFixed(1)) + ' s' + tier + '…' : 'Auto move: playing now…');
        setTimeout(async () => {
            if (my !== S.job || S.closed || !settings.automove || !settings.enabled) return;
            let rd = null;
            try { rd = readBoard(); } catch (e) { rd = null; }
            if (!rd || rd.board.join('') !== sig) {
                sayAuto('Auto move stopped: the board changed.', true);
                return;
            }
            const promo = res.move.length > 4 ? res.move[4] : '';
            const expected = applyUci(ctx.board, res.move);
            S.autoBusy = true;
            let r;
            try {
                r = await automove.play(rd, mv.from, mv.to, promo, expected, panel.host);
            } catch (e) {
                r = {ok: false, reason: 'Auto move failed: ' + errText(e)};
            }
            S.autoBusy = false;
            if (S.closed) return;
            if (r.refused) {
                stopAuto('Auto move turned itself OFF. ' + r.reason);
            } else if (r.ok) {
                // the page usually showed the new position already ("Waiting for the opponent"): the line is added under that text
                const line = 'Auto move: played (' + r.how + ').';
                S.autoNote = {t: Date.now(), text: line};
                const cur = S.lastRd;
                if (my === S.job || (cur && cur.board.join('') === expected.join(''))) sayAuto(line);
            } else if (my === S.job) {
                sayAuto('Auto move: ' + r.reason, true);
            }
            updateDebug();
        }, wait);
    }

    /** Turns Auto move OFF (the page refused the move) and says why. */
    function stopAuto(text) {
        if (settings.automove) save('automove', false);
        S.stopNote = {t: Date.now(), text};
        S.job++;
        panel.refresh();
        panel.setStatus(text, null, true);
    }

    // ---------------------------------------------------------------- my turn
    const makeCtx = (fen, board, turn, cancelled, onInfo, extraOpts) => {
        const opts = {think: settings.thinkLevel, elo: pickRating(), human: settings.human, aggressive: settings.aggressive, fastMate: settings.fastMate, avoidDraws: settings.avoidDraws, gambit: settings.gambit, gambitName: settings.gambitName, three: settings.three, timeLeft: clockMe(), autoGuard: 0, safeMode: settings.safeMode, smartClock: settings.smartClock, brilliant: settings.brilliantMode, oppProfile: settings.oppProfile, oppStyle: S.oppStyle || ''};
        if (extraOpts) Object.assign(opts, extraOpts);
        return {fen, board: board.slice(), turn, seen, meter, cancelled, onInfo, opts};
    };
    const moveObj = (mv, kind, label, sub) => ({from: mv.from, to: mv.to, kind, label, sub});
    /** The squares that stay free while "Block other squares" is on: the squares of every shown move (best, mid and worst), plus the
     *  whole file of a promoting pawn. */
    function blockAllow(board, ucis) {
        const allow = [];
        for (const uci of ucis || []) {
            const mv = parseUci(uci);
            if (!mv) continue;
            allow.push(mv.from, mv.to);
            const pc = board[mv.from];
            if (uci.length > 4 || ((pc === 'P' || pc === 'p') && (rankOf(mv.to) === 7 || rankOf(mv.to) === 0))) for (let r = 0; r < 8; r++) allow.push(idx(fileOf(mv.to), r));
        }
        return allow;
    }
    function applyBlocker(cur, board, ucis) {
        if (settings.block > 0 && settings.enabled && !S.guessed && !S.hidden && !S.result && ucis && ucis.length) blocker.show(cur.el, cur.flipped, blockAllow(board, ucis), settings.block, board.join(''));
        else if (blocker.active()) blocker.clear();
    }

    /**
     * The middle and the worst move of the position: taken from the wide pass over every legal move (Best / Mid / Worst boxes ON),
     * so all three boxes are drawn together with the best move from the deep main search.
     */
    function rankMoves(lines, bestMove) {
        const valid = (lines || []).filter((l) => l && l.move && (l.cp !== null || l.mate !== null));
        if (valid.length < 2) return [];
        const worst = valid[valid.length - 1];
        const midIdx = Math.floor(valid.length / 2);
        let mid = valid[midIdx];
        if (mid.move === worst.move || mid.move === bestMove) mid = valid.find((l, i) => i > 0 && i < valid.length - 1 && l.move !== bestMove && l.move !== worst.move && i >= midIdx - 1) || null;
        const out = [];
        if (mid && mid.move !== bestMove) {
            const m = parseUci(mid.move);
            if (m) out.push({uci: mid.move, obj: moveObj(m, 'mid', winLabel(mid.cp, mid.mate))});
        }
        if (worst.move !== bestMove) {
            const m = parseUci(worst.move);
            if (m) out.push({uci: worst.move, obj: moveObj(m, 'worst', winLabel(worst.cp, worst.mate))});
        }
        return out;
    }

    function analyze(rd, obs) {
        const my = ++S.job;
        S.autoNote = null;
        const key = keyOf(rd.board, obs.turn);
        const sig = rd.board.join('');
        const hit = S.pre && S.pre.key === key ? S.pre : null;                    // the opponent played what I expected: my answer is (nearly) ready
        if (!hit) {
            if (S.pre) S.pre.dead = true;
            S.pre = null;
            stopAll();
        }
        S.thinking = true;
        S.thinkMsg = hit ? 'Prediction was right: my answer is ready…' : 'Thinking…';
        panel.setStatus(S.thinkMsg);
        const elapsed = S.posAt ? Math.max(0, Date.now() - S.posAt) : 0;
        if (settings.smartClock && settings.automove) freshClocks();
        const ad = {ms: autoDelayNow()};
        const myAuto = settings.automove && obs.turn === S.mine && !obs.turnGuessed;
        let autoGuard = 0;
        if (myAuto && ad.ms > 0) autoGuard = autoThinkBudget(ad.ms, elapsed);
        const ctx = makeCtx(obs.fen, rd.board, obs.turn, () => my !== S.job, (i) => {
            if (my !== S.job || !S.thinking) return;
            S.thinkMsg = 'Thinking… depth ' + i.depth + (i.nodes ? ' · ' + fmtNum(i.nodes) + ' nodes' : '') + (i.ms ? ' · ' + (i.ms / 1000).toFixed(1) + ' s' : '');
            panel.setStatus(S.thinkMsg);
        }, {autoGuard});
        const got = hit ? hit.promise.then((r) => r || decide(ctx)) : decide(ctx);
        got.then((res) => {
            if (my !== S.job || S.closed) return;
            if (res.gameOver) {
                mateResult(obs.turn, res.gameOver, rd);
                return;
            }
            S.trail = res.trail || [];
            const mv = parseUci(res.move);
            const pc = mv ? ctx.board[mv.from] : '.';
            if (!mv || pc === '.' || colorOf(pc) !== obs.turn) {
                say('The engine answered with a move that does not fit the board (' + res.move + '). The page may have changed; trying again on the next move.', null, true);
                return;
            }
            if (hit) S.pre = null;
            if (res.lines) storeEval(key, res.lines, res.info && res.info.depth, res.info && res.info.kind);
            classifyLatest();
            const cur = S.lastRd;
            const bestObj = {obj: moveObj(mv, 'best', winLabel(res.cp, res.mate)), sig, board: ctx.board};
            // Best / Mid / Worst: the middle and worst come from the wide pass over every legal move; the best move from the deep main search.
            // All three boxes (and the squares left free by "Block other squares") are drawn together, never a moment later.
            const ranks = settings.three && !lowClock(30) ? rankMoves(res.boxLines || res.lines, res.move) : [];
            const shown = [bestObj.obj].concat(ranks.map((r) => r.obj));
            const shownUcis = [res.move].concat(ranks.map((r) => r.uci));
            if (settings.danger) {
                const dg = dangerTags(ctx.board, obs.turn, {lines: res.lines, mate: res.mate});
                S.dangerLine = dg.danger ? dg.text : '';
                if (cur && cur.board.join('') === sig) overlay.setDanger(dg.danger ? 'Danger: ' + dg.tags.slice(0, 2).join('; ') : null);
            } else { S.dangerLine = ''; overlay.setDanger(null); }
            if (settings.evalBar && cur && cur.board.join('') === sig) overlay.setEvalBar(Object.assign(evalBarModel(res.cp, res.mate, obs.turn), {flipped: !!cur.flipped}));
            else if (!settings.evalBar) overlay.hideEvalBar();
            if (cur && cur.board.join('') === sig) {
                overlay.show(cur.el, cur.flipped, shown);
                applyBlocker(cur, ctx.board, shownUcis);
            }
            S.expectBoard = applyUci(ctx.board, res.move);
            S.expectAcc = res.accuracy;
            S.engineLine = engineText(res.info) + (hit ? ' (prepared while the opponent was thinking)' : '');
            const evalLine = evalText(res.cp, res.mate, obs.turn);
            const lineLine = settings.lineShown && res.pv && res.pv.length > 1 ? 'Line: ' + lineText(ctx.board, res.pv, 6) : '';
            say([res.note, evalLine, S.engineLine ? 'Engine: ' + S.engineLine : (res.engine ? 'Engine: ' + res.engine : ''), lineLine].filter(Boolean).join('\n') + (S.guessed ? '\n(Whose turn it is was guessed.)' : ''), describeMove(ctx.board, mv),
                !!(res.info && res.info.kind === 'cloud'));
            if (settings.openingReplies) {
                try { S.openLine = openingLineText(ctx.board, obs.turn, [], gambits.openingName(ctx.board, obs.turn)); } catch (e) { S.openLine = ''; }
            } else S.openLine = '';
            updateOppProfile();
            refreshInfo();
            maybeAutoMove(my, sig, ctx, res, mv, obs);
        }).catch((e) => {
            if (my !== S.job || S.closed || (e && e.cancelled)) return;
            say('No answer: ' + errText(e), null, true);
        });
    }

    /** Premove hint: search our best answer to the opponent's top 2 moves; if it is the same move, show the hint. */
    async function premoveHintFor(my, rd, obs, lines) {
        try {
            const next = other(obs.turn);
            const top2 = lines.filter((l) => l && l.move).slice(0, 2);
            if (top2.length < 2) return;
            const answers = [];
            const pf0 = tracker.predictFen(rd.board, top2[0].move, next);
            const bFirst = pf0.board;
            for (const l of top2) {
                const pf = tracker.predictFen(rd.board, l.move, next);
                try {
                    const rr = await runEngines(['sf', 'pat'], {fen: pf.fen, movetime: 220, multipv: 1, cancelled: () => my !== S.job}, []);
                    answers.push(rr.res.best);
                } catch (e) { answers.push(null); }
            }
            if (my !== S.job || S.closed) return;
            if (sameBestReply(answers)) {
                const ansText = shortMove(bFirst, answers[0]) || answers[0];
                S.premoveLine = premoveHintText(topReplies(rd.board, top2, 2), ansText);
            } else S.premoveLine = '';
            refreshInfo();
        } catch (e) { /* no hint */ }
    }

    // ---------------------------------------------------------------- the opponent's turn: rate my last move, predict the reply, prepare my answer
    async function watch(rd, obs) {
        const my = S.job;
        const key = keyOf(rd.board, obs.turn);
        if (!settings.enabled || S.guessed || lowClock(15) || !settings.predict) return;
        let ev = S.evals.get(key);
        let rLines = null;
        if (!ev || ev.over || ev.depth < 10) {
            const T = Math.max(250, Math.min(1000, Math.round(thinkTime(THINK_MS[settings.thinkLevel], clockMe()) * 0.4)));
            let r;
            try {
                r = await runEngines(['sf', 'pat'], {fen: obs.fen, movetime: T, multipv: 3, cancelled: () => my !== S.job}, []);
            } catch (e) {
                if (e && e.gameOver && my === S.job) mateResult(obs.turn, kingAttacked(rd.board, obs.turn) ? 'mate' : 'stalemate', rd);
                return;
            }
            if (my !== S.job || S.closed) return;
            rLines = r.res.lines;
            ev = storeEval(key, r.res.lines, r.res.depth, r.kind);
            classifyLatest();
        }
        if (!rLines && ev && ev.top) rLines = ev.top;
        if (settings.evalBar && ev) overlay.setEvalBar(Object.assign(evalBarModel(ev.cp, ev.mate, obs.turn), {flipped: !!rd.flipped}));
        if (settings.openingReplies) {
            try { S.openLine = openingLineText(rd.board, obs.turn, rLines || [], gambits.openingName(rd.board, obs.turn)); } catch (e) { S.openLine = ''; }
        } else S.openLine = '';
        updateOppProfile();
        refreshInfo();
        if (settings.premoveHint && rLines && rLines.length >= 2 && ev && ev.best) premoveHintFor(my, rd, obs, rLines);
        if (!settings.predict || !ev || !ev.best || my !== S.job) return;
        const predMove = parseUci(ev.best);
        if (!predMove) return;
        const next = other(obs.turn);
        const pf = tracker.predictFen(rd.board, ev.best, next);
        const pkey = keyOf(pf.board, next);
        if (S.pre && S.pre.key === pkey) return;
        if (S.pre) S.pre.dead = true;
        const pre = {key: pkey, move: ev.best, dead: false, res: null, text: describeMove(rd.board, predMove)};
        S.pre = pre;
        const pctx = makeCtx(pf.fen, pf.board, next, () => pre.dead, null);
        pre.promise = decide(pctx).then((res) => {
            if (res && res.lines && !pre.dead) storeEval(pkey, res.lines, res.info && res.info.depth, res.info && res.info.kind);
            pre.res = res;
            if (S.pre === pre && my === S.job) updateDebug();
            return res;
        }).catch(() => null);
        if (my === S.job) say(S.lastText || '', S.lastMove);
        S.predLine = 'Prediction: the opponent probably plays ' + pre.text.replace(/^Move the /, '') + '. My answer is being prepared in advance.';
        if (my === S.job) panel.setStatus(waitText(obs), null, false);
    }
    const waitText = (obs) => 'Waiting for the opponent…\nYou play ' + sideName(S.mine) + ', it is ' + sideName(obs.turn) + "'s turn." + (obs.turnGuessed ? '\n(Whose turn it is was guessed. If that is wrong, set "My piece".)' : '') +
        (S.predLine && S.pre ? '\n' + S.predLine : '') + autoNoteText();

    async function onPosition(rd, fresh) {
        overlay.clear();
        S.job++;
        stopAll();
        const obs = tracker.observe(rd.board, rd.last, rd.bottom);
        S.mine = settings.side === 'auto' ? rd.bottom : settings.side;
        if (!obs) {
            S.turn = null;
            say('Waiting: the position on the page does not look like a real position (a piece may be in the air).', null, true);
            return;
        }
        const sigNow = rd.board.join('');
        if (blocker.active() && blocker.sig() !== sigNow) blocker.clear();            // another position: the move was played (or the game changed)
        const variant = detectVariant(rd);
        if (variant) {
            blocker.clear();
            S.turn = obs.turn;
            S.thinking = false;
            say('This looks like ' + variant + '. My engines only know normal chess, so I do not suggest moves here: they could be illegal.\nVariants are not supported yet.');
            if (S.variantAsked !== variant) {
                S.variantAsked = variant;
                panel.ask('This page looks like ' + variant + '. Stockfish 19 and Patricia only play normal chess, so their moves can be wrong or illegal here.\n\nIf this is a normal game, you can make the helper work anyway.', 'It is normal chess: work anyway', () => {
                    S.variantIgnore = location.host + location.pathname;
                    if (S.lastRd) onPosition(S.lastRd, false);
                });
            }
            return;
        }
        S.variantAsked = null;
        panel.clearAsk();                                                // a "this looks like a variant" question from an earlier page goes away
        if (fresh && S.turn && S.turn !== obs.turn) {
            if (S.turn === other(S.mine) && obs.turn === S.mine) S.oppTimes.push(Math.max(0, Math.min(600, (Date.now() - (S.turnAt || Date.now())) / 1000)));
            S.turnAt = Date.now();
        } else if (!S.turnAt) S.turnAt = Date.now();
        S.turn = obs.turn;
        S.guessed = obs.turnGuessed;
        S.curFen = obs.fen;
        S.tbLine = ''; S.dangerLine = ''; S.premoveLine = ''; S.openLine = '';
        overlay.setDanger(null);
        try {
            const opName = settings.opening ? gambits.openingName(rd.board, obs.turn) : '';
            panel.setOpeningLine(opName ? 'Opening: ' + opName : '');
            if (settings.openingReplies) S.openLine = openingLineText(rd.board, obs.turn, [], opName);
        } catch (e) { panel.setOpeningLine(''); }
        const key = rd.board.join('') + obs.turn;
        S.adapterLine = settings.siteAdapters ? 'Site adapter: ' + (rd.adapter || rd.kind || 'generic') + ' module' : 'Site adapter: generic reader only';
        if (settings.evalBar) {
            const ev0 = S.evals.get(key);
            if (ev0 && !ev0.over) overlay.setEvalBar(Object.assign(evalBarModel(ev0.cp, ev0.mate, obs.turn), {flipped: !!rd.flipped}));
        } else overlay.hideEvalBar();
        if (settings.tablebase && pieceCount(rd.board) <= TB_MAX_PIECES) {
            if (S.tbFen !== obs.fen) {
                S.tbFen = obs.fen;
                const tbTok = ++S.tbJob;
                tablebaseLookup(obs.fen).then((r) => {
                    if (tbTok !== S.tbJob || S.closed || !r.text) return;
                    let txt = 'Tablebase: ' + r.text;
                    const j = r.json;
                    const mv0 = j && j.moves && j.moves.length ? j.moves[0] : null;
                    if (mv0) {
                        const sanM = mv0.san || shortMove(rd.board, mv0.uci) || mv0.uci;
                        txt += ' · best ' + sanM;
                        if (mv0.dtz !== undefined && mv0.dtz !== null) txt += ' (DTZ ' + mv0.dtz + ')';
                    }
                    S.tbLine = txt;
                    refreshInfo();
                }).catch((e) => { if (tbTok === S.tbJob) { S.tbLine = 'Tablebase: unavailable (' + errText(e) + ')'; refreshInfo(); } });
            }
        } else { S.tbJob++; S.tbLine = ''; S.tbFen = ''; }
        if (fresh) {
            if (sameBoard(rd.board, START_BOARD)) {                    // a new game
                meter.reset();
                seen.clear();
                S.expectBoard = null;
                S.result = null;
                S.pre = null;
                S.soundKey = '';
            }
            if (settings.sound && obs.turn === S.mine && !obs.turnGuessed && S.soundKey !== key) {
                S.soundKey = key;
                playTurnSound();
            }
            if (S.result && S.resultSig && S.resultSig !== rd.board.join('')) S.result = null;       // the game goes on (a take-back) or it is another game
            if (S.expectBoard && sameBoard(S.expectBoard, rd.board) && S.expectAcc !== null && S.expectAcc !== undefined) meter.add(S.expectAcc);
            S.expectBoard = null;
            if (S.lastPos !== key) seen.set(key, (seen.get(key) || 0) + 1);
            S.lastPos = key;
            recordPosition(rd, obs);
            classifyLatest();
            updateOppProfile();
            refreshInfo();
        }
        if (S.result) {
            blocker.clear();
            say('GAME OVER: ' + resultWords(S.result).line + '.');
            return;
        }
        if (!settings.enabled) {
            blocker.clear();
            say('The helper is OFF.');
            return;
        }
        if (!settings.both && obs.turn !== S.mine) {
            blocker.clear();
            if (S.pre && S.pre.dead) S.pre = null;
            say(waitText(obs));
            watch(rd, obs);
            return;
        }
        analyze(rd, obs);
    }

    function tick() {
        if (S.closed) return;
        if (blocker.active() && blocker.held()) {                    // a piece is being carried: the page may redraw the board, and nothing is decided until it is let go
            setTimeout(tick, 80);
            return;
        }
        S.polls = (S.polls || 0) + 1;
        const pollFast = () => {
            const ad = {ms: autoDelayNow()};
            return settings.automove ? ((ad.ms > 0 && ad.ms <= 300) ? 30 : 60) : 120;    // faster when Auto move is ON (the delay counts from the new position)
        };
        let delayMs = S.everFound ? pollFast() : Math.min(8000, 1500 + S.polls * 400);
        try {
            siteArrows.set(settings.hideArrows && S.everFound);
            if (document.hidden) {
                delayMs = 1000;
            } else {
                const rd = readBoard();
                if (!rd) {
                    if (S.everFound) {
                        if (!S.lostSince) S.lostSince = Date.now();
                        if (Date.now() - S.lostSince > 1500) {
                            if (overlay.shown()) overlay.clear();
                            if (blocker.active() || blocker.released()) blocker.clear();
                        }
                        if (Date.now() - S.lostSince > 6000) {
                            if (!S.notFoundShown) {
                                S.notFoundShown = true;
                                S.job++;
                                say('The board is not visible on this page right now.');
                            }
                            delayMs = 600;
                        }
                    }
                } else {
                    S.lostSince = 0;
                    S.notFoundShown = false;
                    if (!S.mounted && !boardIsSane(rd.board)) {                   // something that only looks like a board (an advert, a picture): stay hidden
                        setTimeout(tick, 3000);
                        return;
                    }
                    if (!S.mounted) {
                        S.mounted = true;
                        S.everFound = true;
                        delayMs = pollFast();                             // the very next poll confirms the position: keep it quick when Auto move is ON
                        panel.mount();
                        panel.setStatus('Board found. Starting the engine…');
                        Engines.get(settings.aggressive ? 'pat' : 'sf').catch(() => {});
                        Engines.get('sf').catch(() => {});
                    }
                    S.lastRd = rd;
                    pageInfo(rd);
                    const sig = rd.board.join('') + (rd.flipped ? 'f' : 'n');
                    if (sig !== S.stableSig) {
                        S.stableSig = sig;
                        S.stableCount = 1;
                        S.posAt = Date.now();                                     // the Auto move delay counts from this moment
                    } else {
                        S.stableCount++;
                    }
                    if (S.stableCount >= 2 && sig !== S.actedSig) {
                        const fresh = !S.forceAgain;
                        S.forceAgain = false;
                        S.actedSig = sig;
                        onPosition(rd, fresh);
                    }
                }
            }
        } catch (e) {
            panel.setStatus('A small error in the helper: ' + errText(e), null, true);
        }
        setTimeout(tick, delayMs);
    }

    panel.onChange = () => {                                         // a setting changed: look at the position again with the new setting
        S.actedSig = '';
        S.forceAgain = true;
        if (S.pre) S.pre.dead = true;
        S.pre = null;
        blocker.clear();
        siteArrows.set(settings.hideArrows && S.everFound);
        if (!settings.enabled) overlay.clear();
        if (!settings.evalBar) overlay.hideEvalBar();
        if (settings.aggressive) Engines.get('pat').catch(() => {});
        updateDebug();
    };
    panel.onClose = () => {
        S.closed = true;
        S.job++;
        overlay.clear();
        overlay.host.remove();
        blocker.clear();
        blocker.host.remove();
        siteArrows.set(false);
        for (const k of ['sf', 'pat']) if (Engines[k].engine) Engines[k].engine.terminate();
    };
    // Alt+H hides or shows the whole helper (the window, the boxes and the blocker)
    window.addEventListener('keydown', (e) => {
        if (!(e.altKey && !e.ctrlKey && !e.metaKey && String(e.key).toLowerCase() === 'h') || S.closed || !S.mounted) return;
        S.hidden = !S.hidden;
        panel.host.style.display = S.hidden ? 'none' : '';
        overlay.host.style.display = S.hidden ? 'none' : '';
        if (S.hidden) blocker.clear();
        else { S.actedSig = ''; S.forceAgain = true; }
        e.preventDefault();
    }, true);

    try {
        if (window.__chessHelperDebug && typeof window.__chessHelperDebug === 'object') { window.__chessHelperDebug.readBoard = readBoard; window.__chessHelperDebug.automove = automove; window.__chessHelperDebug.state = S; window.__chessHelperDebug.decide = decide; window.__chessHelperDebug.makeCtx = makeCtx; window.__chessHelperDebug.seen = seen; }      // for the tests
    } catch (e) { /* not available */ }

    if (window.top !== window.self) {                                // inside a frame: only act when this frame holds a chess board
        setTimeout(tick, 2500);
    } else {
        setTimeout(tick, 1200);
        setTimeout(updateEngines, 20000);                            // the engine auto-update, once the page has settled
    }
    // ====================================================================== CHESS.COM-STYLE OVERLAY PATCH
// Patch ini di-tempel di akhir IIFE p.user.js (sebelum "})();" terakhir).
// Tidak mengubah kode asli — hanya override fungsi overlay untuk gaya chess.com:
//   - Badge ikon bulat (bukan pill teks)
//   - Warna panah sesuai klasifikasi (11 kategori)
//   - Tanpa angka persentase di label
//   - Eval bar tanpa angka (hanya bar visual)
//   - Klasifikasi move otomatis via classifyMove()
(function installChessComOverlay() {
    'use strict';

    // ==================== KONFIGURASI ====================
    const CHESSCOM_COLORS = {
        brilliant: '#1baca6',    // teal
        great: '#5c8bb0',        // biru muda
        best: '#22c55e',         // hijau
        excellent: '#96bc4b',    // hijau muda
        good: '#95af8a',         // hijau pucat
        book: '#a88865',         // coklat
        inaccuracy: '#f7c631',   // kuning
        mistake: '#e58f2a',      // oranye
        miss: '#ff7769',         // merah muda
        blunder: '#fa412d',      // merah
        tricky: '#f7c631',       // kuning
        // fallback untuk best/mid/worst
        mid: '#94a3b8',
        worst: '#ef4444',
    };

    const CHESSCOM_ICONS = {
        brilliant: '!!',
        great: '!',
        best: '★',
        excellent: '✓',
        good: '✓',
        book: '📖',
        inaccuracy: '?!',
        mistake: '?',
        miss: '✗',
        blunder: '??',
        tricky: '?',
        mid: '·',
        worst: '✗',
    };

    // Mapping kind → klasifikasi (untuk kompatibilitas dengan overlay asli)
    const KIND_TO_CLS = {
        best: 'best',
        mid: 'good',
        worst: 'blunder',
    };

    // ==================== SVG HELPERS ====================
    const SVGNS = 'http://www.w3.org/2000/svg';
    const svgEl = (name, attrs, parent) => {
        const e = document.createElementNS(SVGNS, name);
        for (const k of Object.keys(attrs || {})) e.setAttribute(k, attrs[k]);
        if (parent) parent.appendChild(e);
        return e;
    };

    // ==================== OVERRIDE OVERLAY ====================
    // Kita override overlay.show() dan overlay.clear() dengan versi chess.com-style.
    // Overlay asli masih dipakai untuk eval bar & danger tag.
    let chessComSvg = null;
    let chessComHost = null;
    let chessComState = null;

    function ensureChessComHost() {
        if (chessComHost && chessComHost.isConnected) return chessComHost;
        chessComHost = document.createElement('div');
        chessComHost.setAttribute('data-chesscom-overlay', '1');
        chessComHost.style.cssText = 'position:fixed;left:0;top:0;width:0;height:0;pointer-events:none;z-index:2147483001;';
        document.documentElement.appendChild(chessComHost);
        return chessComHost;
    }

    function ensureChessComSvg() {
        if (chessComSvg && chessComSvg.isConnected) return chessComSvg;
        ensureChessComHost();
        chessComSvg = svgEl('svg', {viewBox: '0 0 8 8'});
        chessComSvg.style.cssText = 'position:absolute;left:0;top:0;width:100%;height:100%;overflow:visible;pointer-events:none;';
        chessComHost.appendChild(chessComSvg);
        return chessComSvg;
    }

    function clearChessComSvg() {
        if (!chessComSvg) return;
        while (chessComSvg.firstChild) chessComSvg.removeChild(chessComSvg.firstChild);
    }

    function positionChessComHost(rect) {
        ensureChessComHost();
        chessComHost.style.left = rect.left + 'px';
        chessComHost.style.top = rect.top + 'px';
        chessComHost.style.width = rect.width + 'px';
        chessComHost.style.height = rect.height + 'px';
    }

    // ==================== GAMBAR BADGE ====================
    function drawChessComBadge(svg, sqIdx, cls, flipped, opts) {
        const o = opts || {};
        const color = CHESSCOM_COLORS[cls] || CHESSCOM_COLORS.best;
        const icon = CHESSCOM_ICONS[cls] || '?';
        const f = fileOf(sqIdx), r = rankOf(sqIdx);
        const cx = (flipped ? 7 - f : f) + 0.72;    // kanan atas square
        const cy = (flipped ? r : 7 - r) + 0.28;
        const size = o.size || 0.28;
        const g = svgEl('g', {'data-badge': cls}, svg);

        // Lingkaran badge
        svgEl('circle', {
            cx, cy, r: size / 2,
            fill: color,
            stroke: 'white',
            'stroke-width': 0.04,
            'data-badge-bg': cls,
        }, g);

        // Teks ikon
        const text = svgEl('text', {
            x: cx,
            y: cy + size * 0.16,
            'text-anchor': 'middle',
            'font-size': size * 0.55,
            'font-weight': 800,
            'font-family': '-apple-system, system-ui, sans-serif',
            fill: 'white',
            'data-badge-icon': cls,
        }, g);
        text.textContent = icon;

        // Animasi pop-in
        g.style.transformOrigin = `${cx}px ${cy}px`;
        g.style.animation = 'ch-badge-pop 0.28s cubic-bezier(0.34, 1.56, 0.64, 1)';
        return g;
    }

    // ==================== GAMBAR PANAH ====================
    function drawChessComArrow(svg, fromIdx, toIdx, cls, flipped, opts) {
        const o = opts || {};
        const color = CHESSCOM_COLORS[cls] || CHESSCOM_COLORS.best;
        const isPrimary = o.primary !== false;
        const ff = fileOf(fromIdx), fr = rankOf(fromIdx);
        const tf = fileOf(toIdx), tr = rankOf(toIdx);
        const fx = (flipped ? 7 - ff : ff) + 0.5;
        const fy = (flipped ? fr : 7 - fr) + 0.5;
        const tx = (flipped ? 7 - tf : tf) + 0.5;
        const ty = (flipped ? tr : 7 - tr) + 0.5;

        const dx = tx - fx, dy = ty - fy;
        const len = Math.hypot(dx, dy) || 1;
        const ux = dx / len, uy = dy / len;

        // Panjang panah
        const startGap = 0.28;
        const endGap = isPrimary ? 0.42 : 0.36;
        const headLen = isPrimary ? 0.34 : 0.28;
        const x1 = fx + ux * startGap, y1 = fy + uy * startGap;
        const x2 = tx - ux * endGap, y2 = ty - uy * endGap;
        const ex = x2, ey = y2;
        const bx = x2 - ux * headLen, by = y2 - uy * headLen;

        // Line
        svgEl('line', {
            x1, y1, x2: bx, y2: by,
            stroke: color,
            'stroke-width': isPrimary ? 0.17 : 0.13,
            'stroke-linecap': 'round',
            opacity: isPrimary ? 0.92 : 0.82,
            'data-arrow': cls,
        }, svg);

        // Arrowhead
        const px = -uy, py = ux;
        const hw = isPrimary ? 0.17 : 0.13;
        svgEl('polygon', {
            points: [ex, ey, bx + px * hw, by + py * hw, bx - px * hw, by - py * hw].join(','),
            fill: color,
            opacity: isPrimary ? 0.96 : 0.86,
            'data-arrow-head': cls,
        }, svg);
    }

    // ==================== GAMBAR KOTAK SOROT ====================
    function drawChessComSquare(svg, sqIdx, cls, flipped, opts) {
        const o = opts || {};
        const color = CHESSCOM_COLORS[cls] || CHESSCOM_COLORS.best;
        const alpha = o.alpha || 0.28;
        const f = fileOf(sqIdx), r = rankOf(sqIdx);
        const x = (flipped ? 7 - f : f);
        const y = (flipped ? r : 7 - r);
        svgEl('rect', {
            x: x + 0.04, y: y + 0.04, width: 0.92, height: 0.92,
            fill: color,
            'fill-opacity': alpha,
            stroke: color,
            'stroke-width': 0.07,
            rx: 0.06,
            'data-box': cls,
        }, svg);
    }

    // ==================== OVERRIDE OVERLAY.SHOW ====================
    // Simpan referensi asli
    const originalOverlayShow = overlay.show;
    const originalOverlayClear = overlay.clear;

    /**
     * @param el         board element
     * @param flipped    apakah papan terbalik
     * @param moves      [{from, to, kind, label, sub, cls}]
     *                   kind: 'best'|'mid'|'worst' (kompatibilitas)
     *                   cls:  'brilliant'|'great'|'best'|'excellent'|'good'|'book'|'inaccuracy'|'mistake'|'miss'|'blunder'|'tricky'
     *                   Jika `cls` ada, dipakai untuk warna/ikon. Kalau tidak, fallback ke `kind`.
     */
    overlay.show = function (el, flipped, moves) {
        chessComState = {el, flipped, moves: moves || []};
        const svg = ensureChessComSvg();
        clearChessComSvg();

        if (!el || !el.isConnected) return;
        const rect = el.getBoundingClientRect();
        positionChessComHost(rect);

        // Urutan: worst → mid → best (yang terbaik digambar terakhir, di atas)
        const order = {worst: 1, mid: 2, best: 3};
        const sorted = moves.slice().sort((a, b) => (order[a.kind] || 0) - (order[b.kind] || 0));

        for (const m of sorted) {
            const cls = m.cls || KIND_TO_CLS[m.kind] || 'best';
            const isPrimary = m.kind === 'best' || !m.kind;

            // Kotak sorot
            if (m.from !== undefined) drawChessComSquare(svg, m.from, cls, flipped, {alpha: isPrimary ? 0.28 : 0.20});
            if (m.to !== undefined) drawChessComSquare(svg, m.to, cls, flipped, {alpha: isPrimary ? 0.28 : 0.20});

            // Panah
            if (m.from !== undefined && m.to !== undefined) {
                drawChessComArrow(svg, m.from, m.to, cls, flipped, {primary: isPrimary});
            }

            // Badge di square tujuan
            if (m.to !== undefined) {
                drawChessComBadge(svg, m.to, cls, flipped);
            }
        }

        // Update posisi saat scroll/resize
        if (!chessComState.raf) {
            const loop = () => {
                if (!chessComState || !chessComState.el) {
                    chessComState.raf = 0;
                    return;
                }
                if (!chessComState.el.isConnected) {
                    clearChessComSvg();
                    chessComState.raf = 0;
                    return;
                }
                const r = chessComState.el.getBoundingClientRect();
                positionChessComHost(r);
                chessComState.raf = requestAnimationFrame(loop);
            };
            chessComState.raf = requestAnimationFrame(loop);
        }
    };

    overlay.clear = function () {
        if (chessComState && chessComState.raf) {
            cancelAnimationFrame(chessComState.raf);
        }
        chessComState = null;
        clearChessComSvg();
        // Juga bersihkan danger/eval bar
        try { originalOverlayClear(); } catch (e) { /* silent */ }
    };

    // ==================== EVAL BAR TANPA ANGKA ====================
    // Override setEvalBar untuk sembunyikan angka di label
    const originalSetEvalBar = overlay.setEvalBar;

    overlay.setEvalBar = function (model) {
        if (!model) return;
        // Modifikasi model: kosongkan label (angka)
        const noNum = Object.assign({}, model, {label: ''});
        originalSetEvalBar.call(this, noNum);

        // Tapi tetap tampilkan teks mate di posisi khusus? Tidak — chess.com tidak tampilkan.
        // Kalau mau tampilkan mate: uncomment:
        // if (model.mate !== null && model.mate !== undefined) {
        //     noNum.label = 'M' + Math.abs(model.mate);
        //     originalSetEvalBar.call(this, noNum);
        // }
    };

    // ==================== INTEGRASI CLASSIFYMOVE ====================
    // Hook ke classifyMove untuk memperkaya output dengan `cls` (kategori chess.com)
    // classifyMove dipanggil di: analyze() → saat menampilkan move
    // Kita override classifyMove untuk menambah field `cls` (alias untuk `cls` asli)
    const originalClassifyMove = classifyMove;

    classifyMove = function (i) {
        const result = originalClassifyMove.call(this, i);
        // `result` adalah string klasifikasi ('brilliant', 'great', 'best', 'excellent', 'good', 'book', 'inaccuracy', 'mistake', 'miss', 'blunder', 'tricky')
        // Kita tidak perlu ubah — ini sudah kategori chess.com!
        // Tapi kita bisa tambah info warna/ikon ke `i` untuk dipakai overlay
        if (i && typeof i === 'object') {
            i.cls = result;
            i.clsColor = CHESSCOM_COLORS[result] || CHESSCOM_COLORS.best;
            i.clsIcon = CHESSCOM_ICONS[result] || '?';
        }
        return result;
    };

    // ==================== ENHANCE OVERLAY.SHOW CALLS ====================
    // Di analyze(), overlay.show dipanggil dengan `shown` yang berisi `bestObj` + `ranks`.
    // Kita perlu memodifikasi agar setiap move punya `cls` yang tepat.
    // Cara: wrap analyze() — tapi analyze() adalah fungsi closure, tidak bisa diakses langsung.
    //
    // Solusi: modifikasi `overlay.show` (sudah di atas) — menerima `cls` atau `kind`.
    // Untuk saat ini, mapping kind → cls:
    //   best → best
    //   mid  → good (hijau pucat)
    //   worst → blunder (merah)
    //
    // Kalau mau klasifikasi lebih akurat (brilliant, great, dll), perlu modifikasi di analyze() —
    // yang tidak bisa diakses dari luar. Untuk itu, user perlu edit p.user.js langsung.

    // ==================== CSS ANIMASI ====================
    function injectStyles() {
        if (document.getElementById('chesscom-overlay-styles')) return;
        const style = document.createElement('style');
        style.id = 'chesscom-overlay-styles';
        style.textContent = `
            @keyframes ch-badge-pop {
                0% { transform: scale(0) rotate(-20deg); opacity: 0; }
                70% { transform: scale(1.15) rotate(0); opacity: 1; }
                100% { transform: scale(1) rotate(0); opacity: 1; }
            }
        `;
        document.head.appendChild(style);
    }

    // ==================== INIT ====================
    injectStyles();

    // Expose API untuk debugging
    window.__chessComOverlay = {
        colors: CHESSCOM_COLORS,
        icons: CHESSCOM_ICONS,
        overlay: overlay,
        classifyMove: classifyMove,
        debug: () => ({
            state: chessComState,
            svg: chessComSvg,
            host: chessComHost,
        }),
    };

    console.log('[Chess.com Overlay] Patch installed. API: window.__chessComOverlay');
})();
})();

