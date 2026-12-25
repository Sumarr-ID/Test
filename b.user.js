// ==UserScript==
// @name         Chess.com Style Analyzer v2 (Stockfish 19 WASM)
// @namespace    https://github.com/Sumarr-ID/chess-analyzer
// @version      2.0.0
// @description  Analisis otomatis papan catur dengan Stockfish 19 WASM. Panah cerah multi-warna (Best/Mid/Worst) sebagai petunjuk arah untuk kedua pihak, dan badge klasifikasi chess.com (Brilliant/Great/Best/Miss/Blunder) muncul di kotak tujuan setelah buah digerakkan.
// @author       Sumarr-ID
// @license      GPL-3.0-or-later
// @match        *://*/*
// @run-at       document-idle
// @grant        GM_xmlhttpRequest
// @grant        GM_getValue
// @grant        GM_setValue
// @connect      unpkg.com
// @connect      cdn.jsdelivr.net
// ==/UserScript==

(function () {
    'use strict';

    // =========================================================================
    // 1. KONSTANTA & UTILITAS PAPAN
    // =========================================================================
    const FILES = 'abcdefgh';
    const START_BOARD = 'rnbqkbnrpppppppp................................PPPPPPPPRNBQKBNR'.split('');
    const PIECE_VALUE = { p: 1, n: 3, b: 3, r: 5, q: 9, k: 100 };
    const MATE_SCORE = 30000;

    const idx = (f, r) => (7 - r) * 8 + f;
    const fileOf = (i) => i % 8;
    const rankOf = (i) => 7 - Math.floor(i / 8);
    const sqName = (i) => FILES[fileOf(i)] + (rankOf(i) + 1);
    const sqFromName = (s) => idx(FILES.indexOf(s[0]), Number(s[1]) - 1);
    const colorOf = (ch) => (ch === '.' ? null : (ch === ch.toUpperCase() ? 'w' : 'b'));
    const other = (c) => (c === 'w' ? 'b' : 'w');
    const sameBoard = (a, b) => !!a && !!b && a.length === b.length && a.every((v, i) => v === b[i]);

    function parseUci(m) {
        if (!m || m.length < 4 || m === '(none)' || m === '0000') return null;
        return { from: sqFromName(m.slice(0, 2)), to: sqFromName(m.slice(2, 4)), promo: m[4] || '' };
    }

    function applyUci(board, uci) {
        const mv = parseUci(uci);
        if (!mv) return board.slice();
        const b = board.slice();
        const pc = b[mv.from];
        const isPawn = pc === 'P' || pc === 'p', isKing = pc === 'K' || pc === 'k';
        if (isPawn && fileOf(mv.from) !== fileOf(mv.to) && b[mv.to] === '.') b[idx(fileOf(mv.to), rankOf(mv.from))] = '.';
        if (isKing && Math.abs(fileOf(mv.to) - fileOf(mv.from)) === 2) {
            const rank = rankOf(mv.from), kingSide = fileOf(mv.to) > fileOf(mv.from);
            b[idx(kingSide ? 5 : 3, rank)] = b[idx(kingSide ? 7 : 0, rank)];
            b[idx(kingSide ? 7 : 0, rank)] = '.';
        }
        b[mv.to] = mv.promo ? (colorOf(pc) === 'w' ? mv.promo.toUpperCase() : mv.promo.toLowerCase()) : pc;
        b[mv.from] = '.';
        return b;
    }

    function boardToFen(board, turn, rights, ep) {
        const rows = [];
        for (let r = 0; r < 8; r++) {
            let s = '', empty = 0;
            for (let f = 0; f < 8; f++) {
                const ch = board[r * 8 + f];
                if (ch === '.') { empty++; }
                else { if (empty) s += empty; empty = 0; s += ch; }
            }
            if (empty) s += empty;
            rows.push(s);
        }
        return rows.join('/') + ' ' + turn + ' ' + (rights || '-') + ' ' + (ep || '-') + ' 0 1';
    }

    function kingAttacked(board, color) {
        const king = color === 'w' ? 'K' : 'k';
        const k = board.indexOf(king);
        if (k < 0) return false;
        const kf = fileOf(k), kr = rankOf(k);
        const enemy = (ch, set) => ch !== '.' && colorOf(ch) !== color && set.indexOf(ch.toLowerCase()) >= 0;
        const pr = color === 'w' ? kr + 1 : kr - 1;
        for (const df of [-1, 1]) {
            const f = kf + df;
            if (f >= 0 && f < 8 && pr >= 0 && pr < 8 && enemy(board[idx(f, pr)], 'p')) return true;
        }
        for (const [df, dr] of [[1,2],[2,1],[-1,2],[-2,1],[1,-2],[2,-1],[-1,-2],[-2,-1]]) {
            const f = kf + df, r = kr + dr;
            if (f >= 0 && f < 8 && r >= 0 && r < 8 && enemy(board[idx(f, r)], 'n')) return true;
        }
        for (let df = -1; df <= 1; df++) for (let dr = -1; dr <= 1; dr++) {
            if (!df && !dr) continue;
            const f = kf + df, r = kr + dr;
            if (f >= 0 && f < 8 && r >= 0 && r < 8 && enemy(board[idx(f, r)], 'k')) return true;
        }
        const rays = [[1,0,'rq'],[-1,0,'rq'],[0,1,'rq'],[0,-1,'rq'],[1,1,'bq'],[1,-1,'bq'],[-1,1,'bq'],[-1,-1,'bq']];
        for (const [df, dr, set] of rays) {
            let f = kf + df, r = kr + dr;
            while (f >= 0 && f < 8 && r >= 0 && r < 8) {
                const ch = board[idx(f, r)];
                if (ch !== '.') { if (enemy(ch, set)) return true; break; }
                f += df; r += dr;
            }
        }
        return false;
    }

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
                f += sf; r += sr;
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

    function materialOf(board, color) {
        let m = 0;
        for (const c of board) if (c !== '.' && colorOf(c) === color) m += PIECE_VALUE[c.toLowerCase()] || 0;
        return m;
    }

    // =========================================================================
    // 2. SKOR, AKURASI & KLASIFIKASI GAYA CHESS.COM
    // =========================================================================
    function lineScore(l) {
        if (l.mate !== null && l.mate !== undefined) return l.mate > 0 ? MATE_SCORE - l.mate : -MATE_SCORE + Math.abs(l.mate);
        return l.cp === null || l.cp === undefined ? 0 : l.cp;
    }

    function winPct(cp) {
        const c = Math.max(-1000, Math.min(1000, cp));
        return 50 + 50 * (2 / (1 + Math.exp(-0.00368208 * c)) - 1);
    }

    function moveAccuracy(winLoss) {
        const a = 103.1668 * Math.exp(-0.04354 * Math.max(0, winLoss)) - 3.1669;
        return Math.max(0, Math.min(100, a));
    }

    /**
     * Menilai langkah yang SUDAH dimainkan (playedMove) dari posisi `boardBefore`,
     * dibandingkan dengan daftar langkah terbaik hasil analisis engine (`lines`, multipv 1..3).
     */
    function classifyPlayedMove(boardBefore, playedMove, lines, moverColor) {
        const mv = parseUci(playedMove);
        if (!mv || !lines || !lines.length) return 'good';

        const l0 = lines[0];
        const bestMove = l0.move;
        const played = lines.find(l => l.move === playedMove);

        // 1. Langkah persis sama dengan pilihan terbaik engine
        if (playedMove === bestMove) {
            // Cek Brilliant: pengorbanan material >= 2 poin, tetapi posisi tetap unggul/best dan bukan mate instan
            const w0 = winPct(lineScore(l0));
            if (w0 >= 45 && w0 < 95 && l0.mate === null && l0.pv && l0.pv.length >= 2) {
                try {
                    const b2 = applyUci(applyUci(boardBefore, l0.pv[0]), l0.pv[1]);
                    const opp = other(moverColor);
                    const gave = (materialOf(boardBefore, moverColor) - materialOf(boardBefore, opp)) -
                                 (materialOf(b2, moverColor) - materialOf(b2, opp));
                    if (gave >= 2) return 'brilliant';
                } catch (e) {}
            }
            // Cek Great: mate dalam 1-2 langkah
            if (l0.mate > 0 && l0.mate <= 2) return 'great';
            return 'best';
        }

        // 2. Engine tidak memasukkan langkah ini dalam daftar kandidat teratas
        if (!played) {
            // Jika posisi sebelumnya punya mate 1-3 tapi tidak diambil -> miss
            if (l0.mate > 0 && l0.mate <= 3) return 'miss';
            return 'blunder';
        }

        // 3. Bandingkan win% sebelum vs sesudah langkah
        const bestWin = winPct(lineScore(l0));
        const playedWin = winPct(lineScore(played));
        const loss = Math.max(0, bestWin - playedWin);

        if (l0.mate > 0 && l0.mate <= 3) return 'miss';
        if (loss >= 20) return 'blunder';
        if (loss >= 10) return 'mistake';
        if (loss >= 5) return 'inaccuracy';
        if (loss <= 1.5) return 'excellent';
        return 'good';
    }

    // =========================================================================
    // 3. ADAPTER PAPAN (CHESS.COM, LICHESS)
    // =========================================================================
    function isVisible(r) {
        return r.width >= 120 && r.height >= 120 && r.bottom > 0 && r.right > 0;
    }

    function readChessCom() {
        const el = document.querySelector('wc-chess-board, chess-board');
        if (!el) return null;
        const rect = el.getBoundingClientRect();
        if (!isVisible(rect)) return null;
        const flipped = el.classList.contains('flipped');
        const board = new Array(64).fill('.');
        const cw = rect.width / 8, ch = rect.height / 8;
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
            if (!sq && cw > 0 && ch > 0) {
                const r = p.getBoundingClientRect();
                const col = Math.floor((r.left + r.width / 2 - rect.left) / cw);
                const row = Math.floor((r.top + r.height / 2 - rect.top) / ch);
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
        return { board, last: last.length === 2 ? last : [], bottom: flipped ? 'b' : 'w', flipped, el, rect, kind: 'chess.com' };
    }

    function readLichess() {
        let cb = document.querySelector('.main-board cg-board') || document.querySelector('cg-board');
        if (!cb) return null;
        const rect = cb.getBoundingClientRect();
        if (!isVisible(rect)) return null;
        const wrap = cb.closest('.cg-wrap');
        const flipped = !!(wrap && wrap.classList.contains('orientation-black'));
        const cw = rect.width / 8, ch = rect.height / 8;
        const toIdx = (el) => {
            const r = el.getBoundingClientRect();
            const c = Math.floor((r.left + r.width / 2 - rect.left) / cw);
            const rw = Math.floor((r.top + r.height / 2 - rect.top) / ch);
            if (c < 0 || c > 7 || rw < 0 || rw > 7) return -1;
            return flipped ? (7 - rw) * 8 + (7 - c) : rw * 8 + c;
        };
        const board = new Array(64).fill('.');
        const roles = { pawn: 'p', knight: 'n', bishop: 'b', rook: 'r', queen: 'q', king: 'k' };
        let count = 0;
        for (const p of cb.querySelectorAll('piece')) {
            const cl = p.classList;
            if (cl.contains('ghost') || cl.contains('dragging')) return null;
            if (cl.contains('fading')) continue;
            const white = cl.contains('white'), black = cl.contains('black');
            let role = null;
            for (const c of cl) if (roles[c]) role = roles[c];
            if (!role || white === black) continue;
            const i = toIdx(p);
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
        return { board, last: last.length === 2 ? last : [], bottom: flipped ? 'b' : 'w', flipped, el: cb, rect, kind: 'lichess' };
    }

    function readBoard() {
        try { return readChessCom() || readLichess(); } catch (e) { return null; }
    }

    // =========================================================================
    // 4. PELACAK POSISI
    // =========================================================================
    class PositionTracker {
        reset() {
            this.prev = null; this.turn = null; this.turnGuessed = false;
            this.lost = { K: false, Q: false, k: false, q: false }; this.ep = '-';
        }
        constructor() { this.reset(); }
        observe(board, last, bottom) {
            const atStart = sameBoard(board, START_BOARD);
            if (atStart) { this.reset(); this.turn = 'w'; }
            else if (this.prev && !sameBoard(this.prev, board)) {
                let w = false, b = false, changed = 0;
                for (let i = 0; i < 64; i++) {
                    if (board[i] !== '.' && board[i] !== this.prev[i]) {
                        if (colorOf(board[i]) === 'w') w = true; else b = true;
                    }
                    if (board[i] !== this.prev[i]) changed++;
                }
                const mover = w === b ? null : (w ? 'w' : 'b');
                if (mover) this.turn = other(mover);
                if (changed > 4) this.lost = { K: false, Q: false, k: false, q: false };
            }
            if (last && last.length === 2) {
                const occ = last.filter(i => board[i] !== '.');
                if (occ.length === 1) this.turn = other(colorOf(board[occ[0]]));
            }
            if (!this.turn) { this.turn = bottom || 'w'; this.turnGuessed = true; }
            if (kingAttacked(board, other(this.turn))) {
                if (kingAttacked(board, this.turn)) return null;
                this.turn = other(this.turn);
                this.turnGuessed = true;
            }
            const need = { K: [60, 'K', 63, 'R'], Q: [60, 'K', 56, 'R'], k: [4, 'k', 7, 'r'], q: [4, 'k', 0, 'r'] };
            let rights = '';
            for (const key of ['K', 'Q', 'k', 'q']) {
                const [ki, kc, ri, rc] = need[key];
                if (board[ki] !== kc || board[ri] !== rc) this.lost[key] = true;
                if (!this.lost[key]) rights += key;
            }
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
            return { fen: boardToFen(board, this.turn, rights, this.ep), turn: this.turn, turnGuessed: this.turnGuessed };
        }
    }

    // =========================================================================
    // 5. ENGINE STOCKFISH 19 (WASM VIA WORKER)
    // =========================================================================
    const SF_URLS = [
        ['https://unpkg.com/stockfish@19.0.2/bin/stockfish-19-lite-single.js', 'https://unpkg.com/stockfish@19.0.2/bin/stockfish-19-lite-single.wasm'],
        ['https://cdn.jsdelivr.net/npm/stockfish@19.0.2/bin/stockfish-19-lite-single.js', 'https://cdn.jsdelivr.net/npm/stockfish@19.0.2/bin/stockfish-19-lite-single.wasm']
    ];

    function gmFetch(url, type) {
        return new Promise((resolve, reject) => {
            if (typeof GM_xmlhttpRequest === 'function') {
                GM_xmlhttpRequest({
                    method: 'GET', url, responseType: type === 'text' ? 'text' : 'arraybuffer', timeout: 120000,
                    onload: (r) => (r.status >= 200 && r.status < 300 && r.response ? resolve(r.response) : reject(new Error('HTTP ' + r.status))),
                    onerror: () => reject(new Error('Network error')),
                    ontimeout: () => reject(new Error('Timeout'))
                });
            } else {
                fetch(url).then(r => r.ok ? (type === 'text' ? r.text() : r.arrayBuffer()) : Promise.reject(new Error('HTTP ' + r.status))).then(resolve, reject);
            }
        });
    }

    async function bootStockfish(onStatus) {
        const cacheKey = 'sf19_cache_v2';
        let jsText = null, wasmBuf = null;
        try {
            const cached = GM_getValue(cacheKey, null);
            if (cached && cached.js && cached.wasm) {
                jsText = cached.js;
                const bin = atob(cached.wasm);
                wasmBuf = new Uint8Array(bin.length);
                for (let i = 0; i < bin.length; i++) wasmBuf[i] = bin.charCodeAt(i);
            }
        } catch (e) {}

        if (!jsText || !wasmBuf) {
            onStatus('Downloading Stockfish 19 (~2 MB)...');
            let err = [];
            for (const [jsUrl, wasmUrl] of SF_URLS) {
                try {
                    jsText = await gmFetch(jsUrl, 'text');
                    wasmBuf = await gmFetch(wasmUrl, 'bin');
                    break;
                } catch (e) { err.push(String(e)); }
            }
            if (!jsText || !wasmBuf) throw new Error('Gagal download Stockfish: ' + err.join(', '));
            try {
                let binStr = '';
                const u8 = new Uint8Array(wasmBuf);
                for (let i = 0; i < u8.length; i += 8192) binStr += String.fromCharCode.apply(null, u8.subarray(i, i + 8192));
                GM_setValue(cacheKey, { js: jsText, wasm: btoa(binStr) });
            } catch (e) {}
        }

        onStatus('Starting Stockfish 19...');
        const wasmUrl = URL.createObjectURL(new Blob([wasmBuf], { type: 'application/wasm' }));
        const jsUrl = URL.createObjectURL(new Blob([jsText], { type: 'text/javascript' })) + '#' + encodeURIComponent(wasmUrl);
        const worker = new Worker(jsUrl);
        let lineCb = null;
        worker.addEventListener('message', (e) => { if (typeof e.data === 'string' && lineCb) lineCb(e.data); });

        const waitFor = (pred, ms) => new Promise((resolve, reject) => {
            const timer = setTimeout(() => reject(new Error('Engine timeout')), ms);
            const prev = lineCb;
            lineCb = (l) => { if (prev) prev(l); if (pred(l)) { clearTimeout(timer); lineCb = prev; resolve(l); } };
        });

        const uciOk = waitFor(l => l.trim() === 'uciok', 15000);
        worker.postMessage('uci');
        await uciOk;

        worker.postMessage('setoption name Hash value 64');
        worker.postMessage('setoption name Threads value 1');
        const ready = waitFor(l => l.trim() === 'readyok', 10000);
        worker.postMessage('isready');
        await ready;

        return {
            worker,
            async analyze(fen, depth = 14, multipv = 6) {
                return new Promise((resolve, reject) => {
                    const lines = new Map();
                    worker.postMessage('setoption name MultiPV value ' + multipv);
                    worker.postMessage('position fen ' + fen);
                    const timer = setTimeout(() => { worker.postMessage('stop'); reject(new Error('Search timeout')); }, 15000);
                    const handler = (l) => {
                        if (l.startsWith('info ') && l.includes(' score ')) {
                            const t = l.split(/\s+/);
                            let mpv = 1, cp = null, mate = null, pv = [], d = 0;
                            for (let i = 0; i < t.length; i++) {
                                if (t[i] === 'multipv') mpv = Number(t[i + 1]);
                                else if (t[i] === 'depth') d = Number(t[i + 1]);
                                else if (t[i] === 'cp') cp = Number(t[i + 1]);
                                else if (t[i] === 'mate') mate = Number(t[i + 1]);
                                else if (t[i] === 'pv') { pv = t.slice(i + 1); break; }
                            }
                            if (pv.length) lines.set(mpv, { multipv: mpv, cp, mate, pv, depth: d, move: pv[0] });
                        } else if (l.startsWith('bestmove')) {
                            clearTimeout(timer);
                            lineCb = null;
                            const best = l.split(/\s+/)[1];
                            const list = Array.from(lines.values()).sort((a, b) => a.multipv - b.multipv);
                            resolve({ best, lines: list });
                        }
                    };
                    lineCb = handler;
                    worker.postMessage('go depth ' + depth);
                });
            }
        };
    }

    // =========================================================================
    // 6. OVERLAY GAYA CHESS.COM (WARNA CERAH, MULTI-PANAH, BADGE SETELAH GERAK)
    // =========================================================================
    // Warna sangat kontras di atas papan gelap maupun terang
    const COLORS = {
        brilliant: '#00e5ff',   // cyan terang
        great:     '#38bdf8',   // biru langit
        best:      '#22c55e',   // hijau menyala
        excellent: '#84cc16',   // hijau limau
        good:      '#a3e635',   // hijau muda
        book:      '#d97706',   // kuning keemasan
        inaccuracy:'#facc15',   // kuning terang
        mistake:   '#fb923c',   // oranye terang
        miss:      '#f87171',   // merah muda terang
        blunder:   '#ef4444',   // merah terang
        // Khusus panah petunjuk multi-kandidat:
        hintBest:  '#00ff88',   // hijau neon (terbaik)
        hintMid:   '#ffd600',   // kuning terang (sedang)
        hintWorst: '#ff3b5c'    // merah terang (buruk)
    };
    const ICONS = {
        brilliant: '!!', great: '!', best: '★', excellent: '✓',
        good: '✓', book: '📖', inaccuracy: '?!', mistake: '?',
        miss: '✗', blunder: '??'
    };

    const SVGNS = 'http://www.w3.org/2000/svg';
    const ovHost = document.createElement('div');
    ovHost.style.cssText = 'position:fixed;left:0;top:0;width:0;height:0;pointer-events:none;z-index:2147483000;';
    const ovSvg = document.createElementNS(SVGNS, 'svg');
    ovSvg.setAttribute('viewBox', '0 0 8 8');
    ovSvg.style.cssText = 'position:absolute;left:0;top:0;width:100%;height:100%;overflow:visible;pointer-events:none;';
    ovHost.appendChild(ovSvg);

    let ovBoardEl = null, ovRaf = 0;

    function ovEnsureMounted() {
        if (!ovHost.isConnected) document.documentElement.appendChild(ovHost);
    }

    function ovPosition() {
        if (!ovBoardEl || !ovBoardEl.isConnected) { ovHost.style.width = '0'; ovHost.style.height = '0'; return; }
        const r = ovBoardEl.getBoundingClientRect();
        ovHost.style.left = r.left + 'px';
        ovHost.style.top = r.top + 'px';
        ovHost.style.width = r.width + 'px';
        ovHost.style.height = r.height + 'px';
    }

    function ovClear() {
        while (ovSvg.firstChild) ovSvg.removeChild(ovSvg.firstChild);
        if (ovRaf) { cancelAnimationFrame(ovRaf); ovRaf = 0; }
    }

    function elSvg(tag, attrs) {
        const e = document.createElementNS(SVGNS, tag);
        for (const k in attrs) e.setAttribute(k, attrs[k]);
        ovSvg.appendChild(e);
        return e;
    }

    function ovDrawSquare(sq, flipped, color, alpha, strokeW) {
        const f = fileOf(sq), r = rankOf(sq);
        const x = flipped ? 7 - f : f;
        const y = flipped ? r : 7 - r;
        elSvg('rect', {
            x: x + 0.03, y: y + 0.03, width: 0.94, height: 0.94, rx: 0.07,
            fill: color, 'fill-opacity': alpha, stroke: color, 'stroke-width': strokeW || 0.08
        });
    }

    function ovDrawArrow(from, to, flipped, color, thickness, opacity, offset) {
        const fx = (flipped ? 7 - fileOf(from) : fileOf(from)) + 0.5;
        const fy = (flipped ? rankOf(from) : 7 - rankOf(from)) + 0.5;
        const tx = (flipped ? 7 - fileOf(to) : fileOf(to)) + 0.5;
        const ty = (flipped ? rankOf(to) : 7 - rankOf(to)) + 0.5;
        let dx = tx - fx, dy = ty - fy;
        const len = Math.hypot(dx, dy) || 1;
        const ux = dx / len, uy = dy / len;
        // Offset tegak lurus untuk panah ganda (supaya tidak tumpang tindih)
        const off = offset || 0;
        const px0 = -uy * off, py0 = ux * off;

        const sx = fx + px0, sy = fy + py0;
        const ex0 = tx + px0, ey0 = ty + py0;

        const startGap = 0.30, endGap = 0.42, headLen = 0.34;
        const bx = ex0 - ux * endGap, by = ey0 - uy * endGap;
        const lx1 = sx + ux * startGap, ly1 = sy + uy * startGap;
        const lx2 = bx - ux * headLen, ly2 = by - uy * headLen;

        // Outline hitam tipis agar kontras di kotak terang
        elSvg('line', {
            x1: lx1, y1: ly1, x2: lx2, y2: ly2,
            stroke: '#000000', 'stroke-width': thickness + 0.06, 'stroke-linecap': 'round', opacity: opacity * 0.7
        });
        elSvg('line', {
            x1: lx1, y1: ly1, x2: lx2, y2: ly2,
            stroke: color, 'stroke-width': thickness, 'stroke-linecap': 'round', opacity
        });

        const hw = thickness * 1.2;
        // Outline segitiga
        elSvg('polygon', {
            points: `${bx},${by} ${lx2 + (-uy) * (hw + 0.04)},${ly2 + (ux) * (hw + 0.04)} ${lx2 - (-uy) * (hw + 0.04)},${ly2 - (ux) * (hw + 0.04)}`,
            fill: '#000000', opacity: opacity * 0.7
        });
        // Segitiga utama
        elSvg('polygon', {
            points: `${bx},${by} ${lx2 + (-uy) * hw},${ly2 + (ux) * hw} ${lx2 - (-uy) * hw},${ly2 - (ux) * hw}`,
            fill: color, opacity
        });
    }

    function ovDrawBadge(sq, flipped, cls, fade) {
        const color = COLORS[cls] || COLORS.best;
        const icon = ICONS[cls] || '★';
        const f = fileOf(sq), r = rankOf(sq);
        const cx = (flipped ? 7 - f : f) + 0.74;
        const cy = (flipped ? r : 7 - r) + 0.26;
        const rad = 0.25;

        const g = elSvg('g', {});
        if (fade) {
            const a1 = elSvg('animate', { attributeName: 'opacity', values: '0;1;1;0', keyTimes: '0;0.08;0.75;1', dur: '3.5s', fill: 'freeze' });
            g.appendChild(a1);
        }
        // Bayangan / pinggir gelap agar menonjol
        const c0 = document.createElementNS(SVGNS, 'circle');
        c0.setAttribute('cx', cx); c0.setAttribute('cy', cy); c0.setAttribute('r', rad + 0.035);
        c0.setAttribute('fill', '#000000'); c0.setAttribute('opacity', 0.65);
        g.appendChild(c0);

        const c1 = document.createElementNS(SVGNS, 'circle');
        c1.setAttribute('cx', cx); c1.setAttribute('cy', cy); c1.setAttribute('r', rad);
        c1.setAttribute('fill', color); c1.setAttribute('stroke', '#ffffff'); c1.setAttribute('stroke-width', 0.045);
        g.appendChild(c1);

        const t = document.createElementNS(SVGNS, 'text');
        t.setAttribute('x', cx); t.setAttribute('y', cy + 0.09);
        t.setAttribute('text-anchor', 'middle'); t.setAttribute('font-size', 0.27);
        t.setAttribute('font-weight', 900); t.setAttribute('fill', '#ffffff');
        t.setAttribute('font-family', 'system-ui, Arial, sans-serif');
        t.textContent = icon;
        g.appendChild(t);

        ovSvg.appendChild(g);
    }

    /**
     * Menggambar panah PETUNJUK (sebelum langkah dimainkan):
     *  - Panah utama (hijau neon) = best move
     *  - Panah tengah (kuning) = mid move
     *  - Panah buruk (merah) = worst move
     *  - Garis merah tipis = ancaman lawan
     */
    function ovRenderHints(boardEl, flipped, lines, threats) {
        ovEnsureMounted();
        ovBoardEl = boardEl;
        ovClear();
        ovPosition();
        if (!boardEl || !boardEl.isConnected) return;

        const valid = (lines || []).filter(l => l && l.move && (l.cp !== null || l.mate !== null));
        if (valid.length) {
            const best = valid[0];
            const mid = valid.length >= 3 ? valid[Math.floor(valid.length / 2)] : null;
            const worst = valid.length >= 2 ? valid[valid.length - 1] : null;

            const drawHint = (l, color, thick, offset, primary) => {
                if (!l) return;
                const mv = parseUci(l.move);
                if (!mv) return;
                // Kotak tepi tipis
                if (primary) {
                    ovDrawSquare(mv.from, flipped, color, 0.16, 0.06);
                    ovDrawSquare(mv.to, flipped, color, 0.22, 0.08);
                }
                ovDrawArrow(mv.from, mv.to, flipped, color, thick, 0.95, offset);
            };

            // Urutan gambar: worst dulu, lalu mid, lalu best paling atas
            if (worst && worst.move !== best.move) drawHint(worst, COLORS.hintWorst, 0.10, -0.14, false);
            if (mid && mid.move !== best.move && mid.move !== worst.move) drawHint(mid, COLORS.hintMid, 0.12, 0.0, false);
            drawHint(best, COLORS.hintBest, 0.17, 0.14, true);
        }

        // Ancaman lawan (garis merah tipis)
        if (threats && threats.length) {
            for (const th of threats) {
                ovDrawArrow(th.from, th.to, flipped, '#ff3b5c', 0.07, 0.75, 0);
            }
        }

        const loop = () => {
            if (!ovBoardEl || !ovBoardEl.isConnected) { ovClear(); return; }
            ovPosition();
            ovRaf = requestAnimationFrame(loop);
        };
        ovRaf = requestAnimationFrame(loop);
    }

    /**
     * Menggambar BADGE KLASIFIKASI (setelah langkah benar-benar dimainkan):
     *  - Kilat / kotak sorot di kotak asal & tujuan dengan warna klasifikasi
     *  - Badge bulat ikon (!, ★, ??, dll) di kotak tujuan, memudar otomatis
     */
    function ovRenderPlayedBadge(boardEl, flipped, playedUci, cls) {
        ovEnsureMounted();
        ovBoardEl = boardEl;
        ovClear();
        ovPosition();
        if (!boardEl || !boardEl.isConnected) return;
        const mv = parseUci(playedUci);
        if (!mv) return;
        const color = COLORS[cls] || COLORS.best;

        ovDrawSquare(mv.from, flipped, color, 0.25, 0.07);
        ovDrawSquare(mv.to, flipped, color, 0.38, 0.10);
        ovDrawBadge(mv.to, flipped, cls, true);

        const loop = () => {
            if (!ovBoardEl || !ovBoardEl.isConnected) { ovClear(); return; }
            ovPosition();
            ovRaf = requestAnimationFrame(loop);
        };
        ovRaf = requestAnimationFrame(loop);
    }

    // =========================================================================
    // 7. UI TOMBOL ON/OFF
    // =========================================================================
    const uiHost = document.createElement('div');
    uiHost.style.cssText = 'position:fixed;top:14px;right:14px;z-index:2147483500;font-family:system-ui,Arial,sans-serif;';
    const uiBox = document.createElement('div');
    uiBox.style.cssText = 'background:#262421;color:#f0f0f0;border-radius:10px;box-shadow:0 4px 16px rgba(0,0,0,.5);padding:8px 10px;display:flex;align-items:center;gap:8px;font-size:13px;user-select:none;';
    const uiToggle = document.createElement('button');
    uiToggle.style.cssText = 'all:unset;cursor:pointer;padding:4px 10px;border-radius:6px;font-weight:700;font-size:12px;background:#81b64c;color:#111;';
    const uiStatus = document.createElement('span');
    uiStatus.style.cssText = 'opacity:.85;font-size:12px;';
    uiBox.appendChild(uiToggle);
    uiBox.appendChild(uiStatus);
    uiHost.appendChild(uiBox);

    let enabled = GM_getValue('cc_analyzer_enabled', true);
    let engine = null, engineLoading = false, engineError = '';
    let lastSig = '', busy = false;
    let lastLinesForPrev = null;   // analisis engine untuk posisi SEBELUM langkah terakhir (untuk menilai langkah)
    let prevBoardBeforeMove = null;
    let prevTurnBeforeMove = null;
    let badgeTimeout = 0;

    function refreshUI() {
        uiToggle.textContent = enabled ? 'Analisis: ON' : 'Analisis: OFF';
        uiToggle.style.background = enabled ? '#81b64c' : '#555';
        uiToggle.style.color = enabled ? '#111' : '#ddd';
        if (!enabled) uiStatus.textContent = '';
        else if (engineError) uiStatus.textContent = 'Error';
        else if (engineLoading) uiStatus.textContent = 'Memuat...';
        else if (engine) uiStatus.textContent = 'Siap';
        else uiStatus.textContent = 'Menunggu papan';
    }

    function setStatus(s) {
        if (enabled && !engineError) uiStatus.textContent = s;
    }

    uiToggle.addEventListener('click', () => {
        enabled = !enabled;
        GM_setValue('cc_analyzer_enabled', enabled);
        if (!enabled) {
            ovClear();
            lastSig = '';
            lastLinesForPrev = null;
        } else {
            lastSig = '';
        }
        refreshUI();
    });

    // =========================================================================
    // 8. LOOP UTAMA ANALISIS
    // =========================================================================
    const tracker = new PositionTracker();

    function computeThreats(board, turn) {
        const opp = other(turn);
        const out = [];
        const seen = new Set();
        for (let i = 0; i < 64; i++) {
            const pc = board[i];
            if (!pc || pc === '.' || colorOf(pc) !== turn || pc.toLowerCase() === 'k') continue;
            const att = attackersOf(board, i, opp);
            if (!att.length) continue;
            const val = PIECE_VALUE[pc.toLowerCase()] || 0;
            const lowest = Math.min(...att.map(a => PIECE_VALUE[board[a].toLowerCase()] || 0));
            if (lowest < val || att.length > 1) {
                for (const a of att) {
                    const key = a + '-' + i;
                    if (seen.has(key)) continue;
                    seen.add(key);
                    out.push({ from: a, to: i });
                }
            }
        }
        out.sort((a, b) => (PIECE_VALUE[board[b.to].toLowerCase()] || 0) - (PIECE_VALUE[board[a.to].toLowerCase()] || 0));
        return out.slice(0, 4);
    }

    /**
     * Menebak langkah UCI yang baru saja dimainkan dengan membandingkan papan sebelumnya dengan papan sekarang.
     */
    function inferPlayedUci(prevBoard, curBoard, moverColor) {
        if (!prevBoard || !curBoard) return null;
        const froms = [], tos = [];
        for (let i = 0; i < 64; i++) {
            if (prevBoard[i] !== '.' && prevBoard[i] !== curBoard[i] && colorOf(prevBoard[i]) === moverColor) froms.push(i);
            if (curBoard[i] !== '.' && curBoard[i] !== prevBoard[i] && colorOf(curBoard[i]) === moverColor) tos.push(i);
            // Captured piece hilang; piece baru muncul di tujuan
        }
        for (const f of froms) {
            for (const t of tos) {
                if (f === t) continue;
                const u = sqName(f) + sqName(t);
                if (sameBoard(applyUci(prevBoard, u), curBoard)) return u;
                // Promosi
                for (const p of ['q','r','b','n']) {
                    if (sameBoard(applyUci(prevBoard, u + p), curBoard)) return u + p;
                }
            }
        }
        return null;
    }

    async function analyzeAndShow(rd, obs) {
        if (busy || !engine) return;
        busy = true;
        try {
            const prevB = prevBoardBeforeMove;
            const prevT = prevTurnBeforeMove;
            const curB = rd.board;
            const curT = obs.turn;

            // 1) Deteksi apakah ada langkah baru yang dimainkan sejak analisis sebelumnya
            let playedUci = null, playedCls = null, playedBoardEl = rd.el, playedFlipped = rd.flipped;
            if (prevB && !sameBoard(prevB, curB)) {
                const moverColor = prevT;   // sisi yang jalan di posisi sebelumnya = yang baru saja melangkah
                playedUci = inferPlayedUci(prevB, curB, moverColor);
                if (playedUci && lastLinesForPrev && lastLinesForPrev.length) {
                    playedCls = classifyPlayedMove(prevB, playedUci, lastLinesForPrev, moverColor);
                }
            }

            // 2) Jika ada langkah baru + klasifikasi, tampilkan BADGE dulu (tanpa panah)
            if (playedUci && playedCls) {
                ovRenderPlayedBadge(rd.el, rd.flipped, playedUci, playedCls);
                clearTimeout(badgeTimeout);
                badgeTimeout = setTimeout(() => {
                    if (!enabled) return;
                    // Setelah badge memudar (~3.5s), lanjut menggambar panah petunjuk untuk posisi BARU
                    drawHintsForCurrent(rd, obs);
                }, 3200);
                // Sementara itu kita tetap siapkan analisis posisi baru di background untuk panah nanti
                try {
                    const res = await engine.analyze(obs.fen, 14, 6);
                    if (res && res.lines && res.lines.length) {
                        lastLinesForPrev = res.lines;
                        prevBoardBeforeMove = rd.board.slice();
                        prevTurnBeforeMove = obs.turn;
                        // Simpan hasil; dipakai saat badge selesai untuk menggambar panah
                        window.__pendingHintRes = { boardEl: rd.el, flipped: rd.flipped, lines: res.lines, boardForThreats: rd.board.slice(), turn: obs.turn };
                    }
                } catch (e) {}
                setStatus('Langkah dinilai');
                return;
            }

            // 3) Tidak ada langkah baru (atau ini pertama kali): langsung gambar panah petunjuk
            await drawHintsForCurrent(rd, obs);
        } finally {
            busy = false;
        }
    }

    async function drawHintsForCurrent(rd, obs) {
        if (busy) return;
        busy = true;
        try {
            setStatus('Menganalisis petunjuk...');
            const res = await engine.analyze(obs.fen, 14, 6);
            if (res && res.lines && res.lines.length) {
                const threats = computeThreats(rd.board, obs.turn);
                ovRenderHints(rd.el, rd.flipped, res.lines, threats);
                lastLinesForPrev = res.lines;
                prevBoardBeforeMove = rd.board.slice();
                prevTurnBeforeMove = obs.turn;
            }
            setStatus('Siap');
        } catch (e) {
            setStatus('Error');
        } finally {
            busy = false;
        }
    }

    function tick() {
        if (enabled) {
            try {
                const rd = readBoard();
                if (!rd) {
                    ovClear();
                    lastSig = '';
                    lastLinesForPrev = null;
                    prevBoardBeforeMove = null;
                } else if (!engine && !engineLoading) {
                    engineLoading = true;
                    engineError = '';
                    refreshUI();
                    bootStockfish(setStatus).then((eng) => {
                        engine = eng;
                        engineLoading = false;
                        refreshUI();
                    }).catch((err) => {
                        engineLoading = false;
                        engineError = String(err);
                        refreshUI();
                    });
                } else if (engine) {
                    const obs = tracker.observe(rd.board, rd.last, rd.bottom);
                    if (obs) {
                        const sig = rd.board.join('') + obs.turn + (rd.flipped ? 'f' : 'n');
                        if (sig !== lastSig) {
                            lastSig = sig;
                            analyzeAndShow(rd, obs);
                        }
                    }
                }
            } catch (e) { /* silent */ }
        }
        setTimeout(tick, 350);
    }

    // =========================================================================
    // 9. INISIALISASI
    // =========================================================================
    if (document.readyState === 'loading') {
        document.addEventListener('DOMContentLoaded', () => document.body.appendChild(uiHost));
    } else {
        document.body.appendChild(uiHost);
    }
    refreshUI();
    setTimeout(tick, 600);

})();
      