"""Finite tests for the finite square grid firefighter proof, using only the Python standard library.

All calculations below are integer or rational. No search result is used to
infer a general statement. Run with assertions enabled.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("Enable assertions for this verifier.")

STATS = Counter()
DIRS = ((1, 0), (0, 1), (-1, 0), (0, -1))
ARMS = tuple((i, sign) for i in range(4) for sign in (-1, 1))
O = (0, 0)


def rad(p):
    return abs(p[0]) + abs(p[1])


def xy(i, x, y):
    a, b = DIRS[i % 4]
    return x * a - y * b, x * b + y * a


def nbrs(p):
    x, y = p
    for i, j in DIRS:
        yield x+i, y+j


def vertices(N, a, b):
    return set(product(range(-a, N-a+1), range(-b, N-b+1)))


def play(box, schedule, strict):
    """Spread fire one ordinary grid edge per step, then drain to extinction."""
    burned = {O: 0}
    placed = {}
    front = {O}
    t = 0
    while front or t < len(schedule):
        t += 1
        p = schedule[t-1] if t <= len(schedule) else None
        if p is not None:
            if p in box and p not in burned and p not in placed:
                placed[p] = t
            elif strict:
                raise AssertionError((p, t, "illegal move"))
        front = {q for v in front for q in nbrs(v)
                 if q in box and q not in placed and q not in burned}
        for q in front:
            burned[q] = t
    return placed, burned


def wall_x(y, b):
    return -y if y < 0 else 1 + min(y, b)


def wall(N, a, b):
    rows = [0] + [y for k in range(1, b+1) for y in (-k, k)]
    rows += list(range(b+1, N-b+1))
    return [(wall_x(y, b), y) if wall_x(y, b) <= N-a else None
            for y in rows]


@lru_cache(None)
def ring(t):
    return tuple(xy(i, t-j, j) for i in range(4) for j in range(t))


def classify(t, sh):
    """Find full cyclic components, by walking the diamond."""
    cyc = ring(t)
    start = next(k for k, p in enumerate(cyc) if p not in sh)
    blocks = []
    block = []
    for k in range(start+1, start+len(cyc)+1):
        if cyc[k % len(cyc)] in sh:
            block.append(k % len(cyc))
        elif block:
            blocks.append(block)
            block = []
    assert not block and sum(map(len, blocks)) == len(sh)
    P = dict.fromkeys(ARMS, 0)
    A = f = m = 0
    for run in blocks:
        roots = [k for k in run if k % t == 0]
        if not roots:
            m += 1
            f += len(run)
        else:
            assert len(roots) == 1
            k = roots[0]
            i = k // t
            P[i, -1] = run.index(k)+1
            P[i, 1] = len(run)-run.index(k)
            A += len(run)
    return A, f, m, P


def phi(h):
    return max(h, 0)**2//4


def audit(N, a, b, moves, strict=False, lower=False):
    assert 0 <= a <= b <= N//2
    c, d = N-b, N-a
    D = [d, c, a, b]
    box = vertices(N, a, b)
    placed, burned = play(box, moves, strict)
    optimum = (N+1)*d-b*c
    saved = len(box)-len(burned)
    if lower:
        assert saved == optimum
        assert all(x < wall_x(y, b) for x, y in burned)
    assert saved <= optimum
    effective, shadow, lost = set(), set(), set()
    prev = set()
    A, K, W, Q, F, m, Z, e, vis = ([0] for _ in range(9))
    P = [dict.fromkeys(ARMS, 0)]
    target = 0
    for t in range(1, N+1):
        now = set()
        for p in ring(t):
            arrives = any(rad(v) == t-1 and v not in prev for v in nbrs(p))
            if not arrives:
                now.add(p)
            elif placed.get(p, N+1) <= t:
                effective.add(p)
                now.add(p)
            if p in box:
                assert (p not in now) == (burned.get(p) == t)
        assert len(now) <= t
        ar, fr, mr, pr = classify(t, now)
        A.append(ar)
        F.append(fr)
        m.append(mr)
        P.append(pr)
        K.append(K[-1]+int(m[t-1] > 0))
        W.append(W[-1]+max(m[t-1]-1, 0))
        Q.append(t-len(effective))
        assert Q[t] >= 0 and ar+fr == t-Q[t]-K[t]-W[t]
        assert ar >= A[t-1]
        nv = 0
        for arm in ARMS:
            i, sign = arm
            assert 0 <= pr[arm]-P[-2][arm] <= ar-A[t-1]
            if t > d:
                nv += int(any(xy(i, t-j, sign*j) in box
                              for j in range(pr[arm])))
        vis.append(nv)
        Z.append(min(ar-pr[i, sig]+K[t]+d-D[i] for i, sig in ARMS))
        assert Z[t]-Z[t-1] >= K[t]-K[t-1]
        bt = t-2*max(t-d, 0)
        target += bt
        inside = now & box
        e.append(len(inside)-bt)
        shadow.update(inside)
        lost.update(inside.intersection(burned))
        prev = now
        if t <= d:
            assert e[t] <= -Q[t]-W[t]
        elif nv >= 2:
            assert e[t] <= 1-Q[t]-W[t]
        elif nv == 1:
            assert e[t] <= t-d-Z[t]-Q[t]-W[t]
        else:
            assert e[t] <= 2*(t-d)-ar-K[t]-Q[t]-W[t]
        if e[t] > 1:
            assert t > d and nv <= 1 and mr >= 2-nv
            STATS["late_one" if nv else "late_none"] += 1

    X = len(lost)
    tail = {p for p in box if rad(p) > N}
    assert len(tail) == ((c-a)*(c-a+1)+(b-a)*(b-a+1))//2
    assert target+len(tail) == optimum-a
    assert sum(e)-X == saved-len(tail.difference(burned))-target
    assert sum(e)-X <= a
    T = next((t-1 for t in range(d, N+1)
              if t-d > Z[t] or 2*(t-d) > A[t]+K[t]), N)
    C = sum(Q[:T+1])+sum(W[:T+1])
    assert sum(e[:T+1]) <= T-d-C
    STATS["plays"] += 1
    if T == N:
        STATS["no_transition"] += 1
        return sum(e)

    s, w, k = T-d, N-T, K[T+1]
    delta = A[T+1]+k-2*s
    H = T-k-A[T]
    assert 0 <= H == F[T]+Q[T]+W[T]-int(m[T] > 0)
    assert Z[T+1] >= s and delta >= max(w-H, 0)
    assert Z[T+1] == s or delta <= 1
    post = range(T+1, N+1)
    u = v = z = 0
    for t in post:
        assert K[t]-k+W[t] >= u+2*v
        if e[t] <= 1:
            z += 1
        elif vis[t] == 1:
            assert e[t]-1 <= z-v-(Z[T+1]-s)-Q[t]
            u += 1
        else:
            assert e[t]-1 <= 2*z+u+1-delta-Q[t]
            v += 1
    E = sum(e[T+1:])-w
    lam = min((Q[t] for t in post if e[t] > 1), default=0)
    assert E <= (w-z)*(z-lam)+v*(w+1-delta-v)
    assert E <= phi(w-lam)+phi(w+1-delta)
    assert E <= C+X
    if delta >= 1:
        assert e[T+1] <= 1
        if Z[T+1] > s:
            assert delta == 1 and 2*E <= w*(w-1)
            assert E <= (w-z)*(z-1)+v*(w-v)
            if m[T+1] == 0:
                assert e[T+1]-1 == s-d
            STATS["first_detached" if m[T+1] else "first_empty"] += 1
    cost = [max(0, r-A[r]-k) for r in range(T+1)]
    inactive = [r for r in range(1, T+1) if m[r] == 0]
    for r in range(k+1, T+1):
        h = inactive[r-k-1]
        assert h <= r and cost[r] <= Q[h]+W[h]
    assert 2*C >= 2*sum(cost) >= H*(H+1)
    assert sum(max(0, fr-(T-r)) for r, fr in enumerate(cost)) >= phi(H+1)
    if H >= w or Z[T+1] > s:
        assert E <= C
        STATS["early_paid"] += 1
        return sum(e)

    unused = {p for p in placed if placed[p] <= T+2 and p not in effective}
    L = len(unused)
    J = max(0, w-L)
    assert all(q >= L for q in Q[T+2:])
    assert E <= phi(J)+phi(H+1)
    if any(placed[p] > T for p in unused):
        STATS["extra_round_blocker"] += 1
    if J <= 1:
        assert E <= C
        STATS["short_budget"] += 1
        return sum(e)

    assert Z[T+1] == s and K[T] == k
    STATS["detour"] += 1
    for i, sig in ARMS:
        if A[T+1]-P[T+1][i, sig]+k+d-D[i] != s:
            continue

        def pos(x, y):
            return xy(i, x, sig*y)

        arm = [row[i, sig] for row in P]
        down = [max(0, row[i, -sig]-1) for row in P]
        q = down[T]
        assert down[T+1] == q
        U = A[T]-arm[T]-q
        assert s == q+U+k+d-D[i] and arm[T] == 2*d-D[i]-H
        marks = []
        for h in range(1, q+1):
            r0 = next(r for r in range(T+1) if down[r] >= h)
            choices = [x for x in range(1, r0-h+1)
                       if pos(x, -h) in effective]
            assert choices
            marks.append(choices[-1])
            for r in range(r0, T+1):
                if pos(r-h, -h) in effective:
                    assert r == r0 and r-h == marks[-1]
            if marks[-1] < r0-h:
                STATS["indirect_mark"] += 1
        if len(set(marks)) < q:
            STATS["repeated_mark"] += 1
        if L:
            STATS["late_blocker"] += 1
        free = [x for x in range(1, D[i]+1) if x not in marks and
                all(x != p[0]*DIRS[i][0]+p[1]*DIRS[i][1] for p in unused)]
        assert len(free) >= J
        selected = free[-J:]
        failures, observed = set(), set()
        heights = actual = 0
        for j, x in enumerate(selected, 1):
            left = sum(mx < x for mx in marks)
            assert D[i]-x >= J-j and x >= j+U+k+left
            height = min(j-1, J+1-j)
            heights += height
            yj = next((y for y in range(height) if arm[x+y-1] <= y), height)
            actual += yj
            if yj:
                h = next(h for h in range(1, q+2) if down[x+h] < h)
                assert burned[pos(x, -h)] == x+h
                assert T+2-x-h >= height
                segment = [pos(x, y) for y in range(1-h, yj)]
                assert all(p in shadow and rad(p) <= T and placed.get(p, T+3) > T+2
                           for p in segment)
                for p in segment[:yj]:
                    assert p in lost and burned[p] <= T+2 and p not in observed
                    if burned[p] > T:
                        STATS["burn_after_cut"] += 1
                    if x == D[i]:
                        STATS["last_column"] += 1
                    observed.add(p)
                STATS["detour_vertices"] += yj
            if yj < height:
                r = x+yj-1
                assert 0 <= r < T and r not in failures
                assert down[r] <= left+yj
                assert height-yj <= min(cost[r], T-r)
                failures.add(r)
                STATS["failed_rows"] += 1
        assert heights == J*J//4 and X >= len(observed) == actual
        assert actual >= heights-sum(min(fr, T-r) for r, fr in enumerate(cost))
        assert C+X >= phi(J)+phi(H+1)
    return sum(e)


def representatives(N):
    for b in range(N//2+1):
        for a in range(b+1):
            yield a, b


def prefixes(N, box, moves=(), fire=frozenset({O}), defended=frozenset()):
    """Every legal prefix of N rounds, including idle and post-containment moves."""
    if len(moves) == N:
        yield moves
        return
    near = {q for p in fire for q in nbrs(p) if q in box}
    for p in [None]+sorted(box-fire-defended):
        new_defended = defended if p is None else defended | {p}
        yield from prefixes(N, box, moves+(p,), fire | (near-new_defended),
                            new_defended)


def rectangle_total_times_eight(n, r):
    assert r in (1, 2)
    base = 5*n*n*(n+r)**2
    if r == 1:
        return base-3*n*n-4*n+(2*n+1)*(n % 2)
    return base+16*(n-2)-(4*n+1)*(n % 2)


def exact_optima(m, n):
    """Independent game DP on bit masks. Enumerate every useful move."""
    assert m >= n >= 2
    N = n-1
    full = (1 << (m*n))-1
    left = sum(1 << (j*m) for j in range(n))
    right = left << (m-1)

    def grow(f):
        return ((f << m) | (f >> m) | ((f & ~left) >> 1)
                | ((f & ~right) << 1)) & full

    @lru_cache(None)
    def best(fire, protected):
        options = full ^ (fire | protected)
        exposed = grow(fire) & options
        if not exposed or not (exposed & (exposed-1)):
            return m*n-bin(fire).count("1")
        opt = 0
        # An idle move is dominated by protecting an arbitrary free site.
        while options:
            bit = options & -options
            options -= bit
            opt = max(opt, best(fire | (exposed & ~bit), protected | bit))
        return opt

    values = {}
    sources = (representatives(N) if m == n else
               product(range((m+1)//2), range((n+1)//2)))
    for a, b in sources:
        c, d = N-b, m-1-a
        values[a, b] = best(1 << (a+b*m), 0)
        if m == n:
            assert values[a, b] == n*d-b*c
            continue
        # Compare the proposed wall with unrestricted play.
        board = set(product(range(-a, d+1), range(-b, c+1)))
        rows = [0] + [y for j in range(1, b+1) for y in (-j, j)]
        rows.extend(range(b+1, c+1))
        moves = [(wall_x(y, b), y) for y in rows]
        _, burned = play(board, moves, True)
        assert m*n-len(burned) == n*d-b*c
        assert (values[a, b] == n*d-b*c) == (a <= b+1)
        if a >= b+2:
            _, improved = play(board, moves+[(-a, c)], True)
            assert len(improved) < len(burned)
        if d >= c and a <= b+2:
            assert values[a, b] == n*d-b*c+int(a == b+2)
        if m <= n+2 and d < c:
            assert values[a, b] == m*c-a*d
    if m != n:
        if m <= n+2:
            total = sum(values[min(x, m-1-x), min(y, n-1-y)]
                        for x in range(m) for y in range(n))
            assert 8*total == rectangle_total_times_eight(n, m-n)
        print("exact rectangle %d x %d, S(a,b)=%s" % (m, n, values))
        best.cache_clear()
        return
    total = sum(values[tuple(sorted((min(x, N-x), min(y, N-y))))]
                for x in range(n) for y in range(n))
    assert 8*total == 5*n**4-4*n*n-n%2
    print("exact game n=%d, S(a,b)=%s, rate=%s" %
          (n, values, Fraction(total, n**4)))
    best.cache_clear()


def special_plays():
    # The explicit quadratic gap in the shortest-path relaxation in Section 3.2.
    for k in range(2, 13):
        line = [(1, y) for y in range(4*k)]
        line += [(5*k-j, -j) for j in range(k, 2*k)]
        excess = audit(8*k, 4*k, 4*k, line, strict=True)
        assert excess == k*(k+1)//2
    N = 48
    a = b = 24
    # One visible arm, followed by a bank of off-axis blocks.
    moves = [(1, y) for y in range(24)] + [(j, j-32) for j in range(9, 17)]
    audit(N, a, b, moves, strict=True)
    # None visible, with many entire intervals protected at the same radius.
    moves = [xy(i, 32-j, j) for i in range(4) for j in range(9, 17)]
    audit(N, a, b, moves, strict=True)
    # Several marks at the same abscissa and defenses on a delayed return path.
    for q in range(1, 8):
        line = [(1, -j) for j in range(q+1)]
        line += [(1, j) for j in range(1, 25)]
        # The first variant is allowed to skip illegal choices.
        audit(N, a, b, line)
        # Use a legal arm growth sequence for the second variant.
        line = [(1, -j) for j in range(q+1)]
        line += [(q+1, j) for j in range(1, 24)]
        audit(N, a, b, line, strict=True)
        audit(N, a, b, line[:q+5]+[(q+5, 0)]+line[q+5:])
    # Build a floating block in the lower quadrant, and later join the root.
    line = [(1, 0), (2, -2), (1, -3), (4, -1), (3, -2)]
    line += [(5, y) for y in range(1, 24)]
    audit(N, a, b, line, strict=True)
    # Delay the initial axis defense to force some missing rows.
    for start in range(2, 17):
        line = [None]*(start-1)+[(start, y) for y in range(25)]
        audit(N, a, b, line, strict=True)
    # Concentrate the short arm near the start or end of the build.
    for q in (1, 3, 8):
        for first in range(1, 21, 3):
            line = [(1, y) for y in range(first)]
            line += [(first, -j) for j in range(1, q+1)]
            line += [(q+1, j) for j in range(first, 24)]
            audit(N, a, b, line, strict=True)


def diverse_plays():
    rng = Random(252)
    for _ in range(500):
        N = rng.choice((8, 12, 18, 23, 30, 39))
        a, b = sorted((rng.randrange(N//2+1), rng.randrange(N//2+1)))
        box = vertices(N, a, b)
        ordered = sorted(box-{O})
        moves = []
        for t in range(1, N+1):
            if rng.randrange(4) == 0:
                moves.append(rng.choice(ordered))
            else:
                layer = ring(t+rng.randrange(3))
                moves.append(rng.choice(layer))
        audit(N, a, b, moves)
    # Schedules that keep a large rooted run, with bursts, idle rounds,
    # occasional ineffective protections, and a choice of local orientation.
    for _ in range(450):
        N = rng.choice((18, 26, 36, 47))
        a = rng.randint(N//3, N//2)
        b = rng.randint(a, N//2)
        i = rng.randrange(4)
        sig = rng.choice((-1, 1))
        front = [0, 0]
        moves = [xy(i, 1, 0)]
        for t in range(2, N+1):
            coin = rng.randrange(20)
            if coin == 0:
                moves.append(None)
            elif coin == 1:
                moves.append(xy(i, rng.randint(1, t), rng.randint(-3, 3)))
            else:
                side = int(coin <= 4)
                front[side] += 1
                j = front[side]
                moves.append(xy(i, t-j, sig*(1-2*side)*j))
        audit(N, a, b, moves)


def arithmetic():
    # Tail, wall, and average checks in exact integer arithmetic.
    for n in range(2, 102):
        N = n-1
        agg = 0
        for a, b in representatives(N):
            c, d = N-b, N-a
            predicted = n*d-b*c
            mult = (1 if 2*a == N else 2)*(1 if 2*b == N else 2)
            mult *= 1 if a == b else 2
            agg += predicted*mult
            assert N*(N+1)-2*a*(a+1)+(c-a)*(c-a+1)+(b-a)*(b-a+1) == 2*(predicted-a)
        assert 8*agg == 5*n**4-4*n*n-n%2
        for r in (1, 2):
            m = n+r
            rect = 0
            for x, y in product(range(m), range(n)):
                a, b = min(x, m-1-x), min(y, N-y)
                c, d = N-b, m-1-a
                saved = n*d-b*c+int(a == b+2) if d >= c else m*c-a*d
                assert saved == n*d-b*c+max(a-b-r, 0)*(a+b+1)+int(r == 2 and a == b+2)
                rect += saved
            assert 8*rect == rectangle_total_times_eight(n, r)
            k = (m-1)//2
            correction = sum((2*h-r)*(m-2*h)*2*(h-r) for h in range(r+1, k+1))
            if r == 1:
                assert 3*correction == (2*k*(k-1)*(k+1)**2 if n % 2 else k*(k-1)*(2*k*k+1))
            else:
                assert 3*correction == 2*(k-2)*(k-1)*k*(2*n+1-3*k)
            assert rect == (n*n*m*(m-1)-n*n*((m-1)**2//4)-m*n*(n-1)*(n-2)//6
                            +correction+(2*(n-2) if r == 2 else 0))
    # Exact integration of 8*(1-alpha-beta+beta^2) over the ordered triangle.
    value = 8*sum(c*Fraction(1, 2)**(k+1)/(k+1)
                  for k, c in [(1, 1), (2, Fraction(-3, 2)), (3, 1)])
    assert value == Fraction(5, 8)
    print("ordered-triangle integral =", value)


def main():
    arithmetic()
    for n in range(2, 6):
        exact_optima(n, n)
    for m, n in ((3, 2), (4, 3), (5, 4), (4, 2), (5, 3), (6, 4),
                 (5, 2), (6, 3), (7, 2), (7, 3)):
        exact_optima(m, n)
    for N in range(1, 4):
        count = 0
        for a, b in representatives(N):
            for moves in prefixes(N, vertices(N, a, b)):
                audit(N, a, b, moves, strict=True)
                count += 1
        print("n=%d exhaustive prefixes (symmetry representatives) = %d" % (N+1, count))
    for N in range(1, 23):
        for a, b in representatives(N):
            audit(N, a, b, wall(N, a, b), strict=True, lower=True)
    special_plays()
    diverse_plays()
    print("coverage:", sorted(STATS.items()))
    for key in ("no_transition", "late_one", "late_none", "early_paid", "detour",
                "detour_vertices", "failed_rows", "indirect_mark", "repeated_mark",
                "late_blocker", "first_detached", "first_empty", "last_column",
                "short_budget", "burn_after_cut", "extra_round_blocker"):
        assert STATS[key] > 0, key
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
