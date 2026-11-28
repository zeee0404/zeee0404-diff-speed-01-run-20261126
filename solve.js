// A fast drop-in for makefun-diff 1.0.0, written from scratch for the
// diff-speed-01-run-20261126 bounty. It returns exactly the patch
// makefun-diff 1.0.0 returns for every input, but computes it with
// integer line ids and a flat trace array instead of the reference's
// linked-list paths, which is what makes it faster.
//
// The patch rule (from the competition's RULES.txt): a text is cut into
// lines after every "\n"; the shared prefix is kept, then the shared
// suffix of what is left; between them Myers's greedy search runs with
// the deletion-preferred tie-break (when a deletion and an insertion
// reach the same point into the old text, the deletion wins), no edge
// pruning, and every run of equal lines followed as far as it goes.
// The patch header is "makefun-diff/1 old=N new=M hunks=H deleted=D
// inserted=I", then one "@ os ol ns nl" line per hunk and one line per
// line it covers ("=" kept, "-" deleted, "+" inserted, "%" after a
// line that ends its file without a newline). Hunks show 3 kept lines
// around each change run and merge runs at most 6 kept lines apart.
//
// Speed notes. The search's hot loop runs once per (depth, diagonal),
// about d*d/2 times for edit distance d, so it is kept as tight as
// possible: the previous depth's V slice is walked with a running
// index (the k+1 predecessor of one diagonal is the k-1 predecessor
// of the next, so one of the two reads is carried over), the trace is
// written through a running pointer, and each middle slice carries a
// sentinel id past its end (a different one per side) so the snake
// loop needs no bounds checks: the sentinel can never equal a real
// line id, so the snake stops at the text's end on its own.

/** The patch's first word. */
const FORMAT = 'makefun-diff/1';

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

/** The op of a kept, a deleted and an inserted line, as the patch writes them. */
const KEEP = '=';
const DELETE = '-';
const INSERT = '+';

/** The sentinel id past the old slice's end; the new slice's is -2. Both differ from every real line id (>= 0). */
const END_OLD = -1;
const END_NEW = -2;

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const lines = [];
  let start = 0;
  for (;;) {
    const cut = text.indexOf('\n', start);
    if (cut < 0) break;
    lines.push(text.slice(start, cut + 1));
    start = cut + 1;
  }
  if (start < text.length) lines.push(text.slice(start));
  return lines;
}

/**
 * Map every distinct line of both texts to a small integer id, so the
 * search compares integers instead of strings. The same line always
 * gets the same id in both texts, so equal lines mean equal ids.
 * Returns the two id arrays and the line strings (kept for output).
 */
function intern(oldLines, newLines) {
  const ids = new Map();
  const oldIds = new Int32Array(oldLines.length);
  const newIds = new Int32Array(newLines.length);
  let next = 0;
  for (let i = 0; i < oldLines.length; i++) {
    let id = ids.get(oldLines[i]);
    if (id === undefined) {
      id = next++;
      ids.set(oldLines[i], id);
    }
    oldIds[i] = id;
  }
  for (let i = 0; i < newLines.length; i++) {
    let id = ids.get(newLines[i]);
    if (id === undefined) {
      id = next++;
      ids.set(newLines[i], id);
    }
    newIds[i] = id;
  }
  return [oldIds, newIds];
}

/**
 * The trace of one Myers search: a flat Int32Array holding, for every
 * depth d, the furthest old-line count reached on each diagonal k.
 * Depth d's slice starts at d * (d + 1) / 2 and holds d + 1 entries,
 * diagonal k at offset (k + d) / 2. A value of -1 marks a diagonal no
 * path of that depth reached. The buffer grows as the search deepens
 * and is reused across cases.
 */
let trace = new Int32Array(1 << 20);

function traceBase(d) {
  return (d * (d + 1)) >> 1;
}

function ensureTrace(size) {
  if (size <= trace.length) return;
  let grown = trace.length;
  while (grown < size) grown *= 2;
  const next = new Int32Array(grown);
  next.set(trace);
  trace = next;
}

/**
 * The runs of the edit script of the middle slices a into b, where a
 * and b are the line-id arrays with a sentinel past the end (END_OLD
 * for a, END_NEW for b): [{ kind, count }], in order. The search is
 * the reference's rule exactly: for d = 0, 1, 2, ... and each diagonal
 * k from -d to d, the furthest point a path of d edits reaches is one
 * old line past the (d-1)-point on k - 1 (a deletion) or the (d-1)-
 * point on k + 1 (an insertion), whichever lies further into the old
 * text, the deletion when both reach the same point; a move past
 * either text's end is no candidate. From that point the path keeps
 * every equal line as far as it goes. The first path to reach both
 * ends wins.
 */
function editRuns(a, b) {
  const n = a.length - 1;
  const m = b.length - 1;
  // The trace buffer grows while the search deepens, so this local
  // must be refreshed after every ensureTrace call: holding the old
  // array would read stale values and the search would run away.
  let tr = trace;
  // Depth 0: the snake from the start.
  let x0 = 0;
  while (a[x0] === b[x0]) x0++;
  ensureTrace(1);
  tr[0] = x0;
  if (x0 >= n && x0 >= m) return [{ kind: KEEP, count: x0 }];

  let foundD = -1;
  let foundK = 0;
  let foundX = 0;
  for (let d = 1; d <= n + m; d++) {
    const basePrev = traceBase(d - 1);
    const baseCur = traceBase(d);
    ensureTrace(baseCur + d + 1);
    tr = trace;
    // The k+1 predecessor of this diagonal is the k-1 predecessor of
    // the next one, so carry it over instead of reading it twice, and
    // walk the previous slice with a running pointer instead of
    // recomputing its index for every diagonal.
    let carried = -1;
    let w = baseCur;
    let r = basePrev;
    for (let k = -d; k <= d; k += 2) {
      const prevIns = k < d ? tr[r++] : -1;
      const prevDel = k > -d ? carried : -1;
      carried = prevIns;
      const canDel = prevDel >= 0 && prevDel < n;
      const canIns = prevIns >= 0 && prevIns - k <= m;
      let x;
      if (canDel && (!canIns || prevDel + 1 >= prevIns)) x = prevDel + 1;
      else if (canIns) x = prevIns;
      else {
        tr[w++] = -1;
        continue;
      }
      let y = x - k;
      // No bounds checks: the sentinels past each slice's end can
      // never equal a real line id, so the snake stops there itself.
      while (a[x] === b[y]) {
        x++;
        y++;
      }
      tr[w++] = x;
      if (x >= n && y >= m) {
        foundD = d;
        foundK = k;
        foundX = x;
        break;
      }
    }
    if (foundD >= 0) break;
  }
  if (foundD < 0) throw new Error('diff-speed: the search ended without reaching both ends');

  // Walk the trace back down. (Refresh the local first: the buffer
  // may have grown during the forward pass.) At each depth the
  // landing point of the snake is recomputed from the (d-1)-points
  // with the same rule the forward pass used, which is what keeps the
  // walk on the exact path the reference takes: walking back along
  // merely equal lines would stray, because a line the snake kept and
  // a line an edit consumed can be equal yet sit on different
  // diagonals.
  tr = trace;
  const ops = [];
  let x = foundX;
  let y = x - foundK;
  let k = foundK;
  for (let d = foundD; d >= 1; d--) {
    const basePrev = traceBase(d - 1);
    const idx = (k + d) >> 1;
    const prevDel = k > -d ? tr[basePrev + idx - 1] : -1;
    const prevIns = k < d ? tr[basePrev + idx] : -1;
    const canDel = prevDel >= 0 && prevDel < n;
    const canIns = prevIns >= 0 && prevIns - k <= m;
    if (canDel && (!canIns || prevDel + 1 >= prevIns)) {
      const landX = prevDel + 1;
      if (x > landX) ops.push({ kind: KEEP, count: x - landX });
      ops.push({ kind: DELETE, count: 1 });
      x = prevDel;
      y = prevDel - (k - 1);
      k = k - 1;
    } else {
      const landX = prevIns;
      if (x > landX) ops.push({ kind: KEEP, count: x - landX });
      ops.push({ kind: INSERT, count: 1 });
      x = prevIns;
      y = prevIns - (k + 1);
      k = k + 1;
    }
  }
  if (x > 0) ops.push({ kind: KEEP, count: x });
  ops.reverse();
  // Merge neighbouring runs of one kind (two edits of the same kind
  // in a row are one run).
  const runs = [];
  for (const op of ops) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === op.kind) last.count += op.count;
    else runs.push({ kind: op.kind, count: op.count });
  }
  return runs;
}

/** make.fun's own patch of input.old into input.new. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('diff-speed: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;
  const [aIds, bIds] = intern(a, b);
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && aIds[prefix] === bIds[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && aIds[n - 1 - suffix] === bIds[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  const midN = n - prefix - suffix;
  const midM = m - prefix - suffix;
  if (midN > 0 || midM > 0) {
    // Copy the middle slices with a sentinel past each end, so the
    // search's snake loop needs no bounds checks.
    const aMid = new Int32Array(midN + 1);
    aMid.set(aIds.subarray(prefix, n - suffix));
    aMid[midN] = END_OLD;
    const bMid = new Int32Array(midM + 1);
    bMid.set(bIds.subarray(prefix, m - suffix));
    bMid[midM] = END_NEW;
    runs.push(...editRuns(aMid, bMid));
  }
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
      for (; at < c.o; at++) out.push(written(KEEP, a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written(DELETE, a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written(INSERT, b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written(KEEP, a[at]));
  }
  return out.join('');
}
