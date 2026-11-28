// solve.js — a fast, dependency-free drop-in for makefun-diff 1.0.0.
//
// The rule it implements (kit RULES.txt, and the house baseline's
// vendor/makefun-diff/index.js header): a text is cut into lines after every
// '\n' (a last line without one is a line too); the common prefix of lines is
// kept, then the common suffix of what is left; between them Myers's greedy
// search runs from the first lines — on each diagonal the path reaching
// furthest into the old text wins, a deletion wins when deletion and insertion
// reach the same point, no move passes either text's end, no edge diagonal is
// pruned, and every run of lines equal in both is followed as far as it goes;
// the first path to reach both ends is the script. The patch is one line
// "makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I", then per hunk a
// "@ os ol ns nl" line and one line per line it covers ("=" kept, "-" deleted,
// "+" inserted); each change run lists deletions before insertions, a hunk
// shows up to 3 kept lines before and after each run, and two runs at most 6
// kept lines apart share a hunk; a line with no trailing newline is written
// with one and followed by a "%" line; identical texts are the header alone.
//
// Speed, against the reference's one path object per (depth, diagonal) plus
// string compares: lines are interned to small integers with one Map per call
// (never shared between cases) — the split parts themselves are interned, so
// no per-line string is built, and a bare last line (no trailing newline) is
// interned in a second Map so it never collides with a line that has one —
// the search runs over typed arrays, keeping every depth's furthest-x row
// (16-bit while the texts are short enough) so the script is rebuilt by
// walking the rows back down instead of carrying a history per path, and the
// patch is built by one linear scan.

/** The run kinds, and the character the patch writes for each. */
const KEEP = 0;
const DELETE = 1;
const INSERT = 2;
const OPCH = ['=', '-', '+'];

/** The patch's first word, and the kept lines a hunk shows around a run. */
const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

/**
 * The edit script of the middle slices A[aOff .. aOff+N) into B[bOff .. bOff+M),
 * as runs [{ kind, count }] in order. The forward search stores, per depth d,
 * one Int32Array row of the furthest old-lines-consumed count + 1 per diagonal
 * k (index k + d, 0 meaning no path reached that diagonal); the script is then
 * read back by walking those rows from the depth that first reached both ends.
 */
function editRuns(A, aOff, N, B, bOff, M) {
  // A furthest-x count fits in 16 bits while N < 65534 (the generator's texts
  // are far shorter); the narrower rows halve the memory the search writes.
  const RowT = N < 65534 ? Uint16Array : Int32Array;
  const aMid = A.subarray(aOff, aOff + N);
  const bMid = B.subarray(bOff, bOff + M);
  const Vs = [];
  let row = new RowT(1);
  let x = 0;
  let y = 0;
  while (x < N && y < M && aMid[x] === bMid[y]) {
    x++;
    y++;
  }
  row[0] = x + 1;
  Vs.push(row);
  let D = 0;
  let kEnd = 0;
  let done = x >= N && y >= M;
  for (let d = 1; !done && d <= N + M; d++) {
    const prev = Vs[d - 1];
    row = new RowT(2 * d + 1);
    const twoD = 2 * d;
    // Diagonal k = -d (j = 0): the insertion candidate alone, from prev[0].
    {
      const s = prev[0];
      if (s !== 0 && s <= M - d + 1) {
        x = s - 1;
        y = x + d;
        while (x < N && y < M && aMid[x] === bMid[y]) {
          x++;
          y++;
        }
        row[0] = x + 1;
        if (x >= N && y >= M) {
          D = d;
          kEnd = -d;
          done = true;
        }
      }
    }
    if (!done) {
      // The interior diagonals: both candidates exist, and the insertion's
      // stored value of this step is the deletion's of the next, so carry it.
      // Stored values are the furthest count + 1, so a deletion's result is
      // the stored value + 1 and an insertion's is the stored value itself;
      // the deletion wins when both reach the same point.
      let s1 = prev[0];
      for (let j = 2; j <= twoD - 2; j += 2) {
        const s2 = prev[j];
        const c1 = s1 !== 0 && s1 <= N ? s1 + 1 : 0;
        const c2 = s2 !== 0 && s2 <= M + j - d + 1 ? s2 : 0;
        const sx = c1 >= c2 ? c1 : c2;
        s1 = s2;
        if (sx === 0) continue;
        x = sx - 1;
        y = x - j + d;
        while (x < N && y < M && aMid[x] === bMid[y]) {
          x++;
          y++;
        }
        row[j] = x + 1;
        if (x >= N && y >= M) {
          D = d;
          kEnd = j - d;
          done = true;
          break;
        }
      }
    }
    if (!done) {
      // Diagonal k = d (j = 2d): the deletion candidate alone, from prev[2d - 2].
      const s = prev[twoD - 2];
      if (s !== 0 && s <= N) {
        x = s;
        y = x - twoD + d;
        while (x < N && y < M && aMid[x] === bMid[y]) {
          x++;
          y++;
        }
        row[twoD] = x + 1;
        if (x >= N && y >= M) {
          D = d;
          kEnd = d;
          done = true;
        }
      }
    }
    Vs.push(row);
  }
  if (!done) throw new Error('makefun-diff: the search ended without reaching both ends');

  // Walk back down from (D, kEnd), collecting runs in reverse order.
  const rev = [];
  let kind = -1;
  let count = 0;
  const push = (k2, c) => {
    if (k2 === kind) count += c;
    else {
      if (count > 0) rev.push({ kind, count });
      kind = k2;
      count = c;
    }
  };
  x = Vs[D][kEnd + D] - 1;
  let d = D;
  let k = kEnd;
  while (d > 0) {
    const prev = Vs[d - 1];
    let sPrev = 0;
    let sNext = 0;
    if (k > -d) sPrev = prev[k + d - 2];
    if (k < d) sNext = prev[k + d];
    const canRemove = sPrev !== 0 && sPrev <= N;
    const canAdd = sNext !== 0 && sNext <= M + k + 1;
    const del = canRemove && (!canAdd || sPrev + 1 >= sNext);
    let x0;
    let kPrev;
    if (del) {
      kPrev = k - 1;
      x0 = sPrev;
    } else {
      kPrev = k + 1;
      x0 = sNext - 1;
    }
    if (x > x0) push(KEEP, x - x0);
    push(del ? DELETE : INSERT, 1);
    x = prev[kPrev + d - 1] - 1;
    k = kPrev;
    d--;
  }
  if (x > 0) push(KEEP, x);
  if (count > 0) rev.push({ kind, count });
  rev.reverse();
  return rev;
}

/**
 * A line as the patch writes it: its op, the line's part, a newline, and "%"
 * on a line of its own when the line had none (bare is true only for a text's
 * last line when that text ends without a newline).
 */
function written(op, part, bare) {
  return bare ? op + part + '\n%\n' : op + part + '\n';
}

/** makefun-diff 1.0.0's answer for one case's input { old, new }. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  // Split both texts after every '\n'. parts[last] is '' when the text ends
  // with one (then it is no line) and the bare last line otherwise.
  const aParts = input.old.split('\n');
  const bParts = input.new.split('\n');
  const aLast = aParts.length - 1;
  const bLast = bParts.length - 1;
  const aBare = aParts[aLast] !== '';
  const bBare = bParts[bLast] !== '';
  const n = aBare ? aLast + 1 : aLast;
  const m = bBare ? bLast + 1 : bLast;

  // Intern every line to a small integer, one Map for both texts of this call;
  // a bare last line goes in a second Map, so it never collides with a line
  // that has the same part plus a newline.
  const ids = new Map();
  const bareIds = new Map();
  let nextId = 0;
  const A = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    const part = aParts[i];
    const map = aBare && i === aLast ? bareIds : ids;
    let id = map.get(part);
    if (id === undefined) {
      id = nextId++;
      map.set(part, id);
    }
    A[i] = id;
  }
  const B = new Int32Array(m);
  for (let i = 0; i < m; i++) {
    const part = bParts[i];
    const map = bBare && i === bLast ? bareIds : ids;
    let id = map.get(part);
    if (id === undefined) {
      id = nextId++;
      map.set(part, id);
    }
    B[i] = id;
  }

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;

  const mid = editRuns(A, prefix, n - prefix - suffix, B, prefix, m - prefix - suffix);
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  for (const r of mid) runs.push(r);
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written(OPCH[KEEP], aParts[at], aBare && at === aLast));
      for (let i = 0; i < c.dels; i++) out.push(written(OPCH[DELETE], aParts[c.o + i], aBare && c.o + i === aLast));
      for (let i = 0; i < c.ins; i++) out.push(written(OPCH[INSERT], bParts[c.p + i], bBare && c.p + i === bLast));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written(OPCH[KEEP], aParts[at], aBare && at === aLast));
  }
  return out.join('');
}
