"""Finite checks for A finite group with divergent automorphism tower.

Use Python 3.10 or later with assertions enabled. No external dependencies.
This exhausts the two small automorphism calculations, checks their markings
and evaluates the order formulas. It does not prove the general induction.
"""
from collections import deque
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Use Python without -O")


def table(order, multiplication):
    elements = range(order)
    t = [[multiplication(g, h) for h in elements] for g in elements]
    assert all(t[0][g] == t[g][0] == g for g in elements)
    assert all(sorted(row) == list(elements) for row in t)
    assert all(t[t[g][h]][k] == t[g][t[h][k]]
               for g, h, k in product(elements, repeat=3))
    return t


def identity(n):
    return tuple(range(n))


def compose(p, q):
    return tuple(p[j] for j in q)


def inverse_perm(p):
    r = [0] * len(p)
    for i, j in enumerate(p):
        r[j] = i
    return tuple(r)


def generated_permutations(gens):
    result = {identity(len(gens[0]))}
    pending = deque(result)
    while pending:
        x = pending.popleft()
        for g in gens:
            y = compose(x, g)
            if y not in result:
                result.add(y)
                pending.append(y)
    return result


def extend(t, gens, images):
    # Traverse the labelled right Cayley graph. A bijection fixing
    # the identity and taking every labelled edge to its prescribed
    # edge is exactly an automorphism with those generator images.
    p = [None] * len(t)
    p[0] = 0
    used = {0}
    pending = deque([0])
    while pending:
        g = pending.popleft()
        for h, k in zip(gens, images):
            x, y = t[g][h], t[p[g]][k]
            if p[x] is None:
                if y in used:
                    return None
                p[x] = y
                pending.append(x)
                used.add(y)
            elif p[x] != y:
                return None
    assert len(used) == len(t)
    return tuple(p)


def automorphisms(t, gens):
    assert extend(t, gens, gens) == identity(len(t))
    candidates = []
    for g in gens:
        if t[g][g] == 0:
            candidates.append([i for i, row in enumerate(t)
                               if i and row[i] == 0])
        else:
            candidates.append(range(1, len(t)))
    group = set()
    for images in product(*candidates):
        p = extend(t, gens, images)
        if p is not None:
            group.add(p)
    return group


def center(t):
    return {g for g in range(len(t))
            if all(t[g][h] == t[h][g] for h in range(len(t)))}


def inner(t, x):
    xinv = t[x].index(0)
    return tuple(t[t[x][g]][xinv] for g in range(len(t)))


def central_shears(t, autos):
    z = center(t)
    return {p for p in autos if all(p[v] == v for v in z) and
            all(p[g] in {t[g][v] for v in z} for g in range(len(t)))}


# P elements are v x^i. Bits 0,1,2 give v, bits 3,4 give i.
def p_multiply(x, y):
    v, w = x & 7, y & 7
    for _ in range(x >> 3):
        w ^= w >> 1
    return (v ^ w) | ((((x >> 3) + (y >> 3)) % 4) << 3)


# UT4 elements use six raw off-diagonal entries in order
# (2,3), (1,2), (3,4), (1,3), (2,4), (1,4).
def x_multiply(x, y):
    result = x ^ y
    for i, j, k in ((1, 0, 3), (0, 2, 4), (1, 4, 5), (3, 2, 5)):
        result ^= (((x >> i) & (y >> j) & 1) << k)
    return result


def check_seed(P, PA, X, S):
    # Recover the representation in UT4 by conjugating the eight
    # automorphisms t_v and reading the translation part separately.
    translations = [extend(P, (8, 4), (8 | v, 4)) for v in range(8)]
    assert set(translations) <= PA
    matrix = {}
    for phi in PA:
        inv = inverse_perm(phi)
        cols = [translations.index(compose(phi, compose(translations[j], inv)))
                for j in (1, 2, 4)]
        assert cols[0] == 1 and 2 <= cols[1] < 4 and 4 <= cols[2] < 8
        exponent = phi[8] >> 3
        assert exponent in (1, 3)
        # t_v(x^3) = (v + Jv + J^2 v) x^3. Reading t_v on the
        # actual lift x^exponent handles inversion of the quotient.
        v = next(v for v, tv in enumerate(translations)
                 if tv[exponent << 3] == phi[8])
        matrix[phi] = ((cols[2] >> 1 & 1) | ((cols[1] & 1) << 1)
                       | ((v >> 2) << 2) | ((cols[2] & 1) << 3)
                       | ((v >> 1 & 1) << 4) | ((v & 1) << 5))
    assert set(matrix.values()) == set(range(64))
    for phi, psi in product(PA, repeat=2):
        assert matrix[compose(phi, psi)] == X[matrix[phi]][matrix[psi]]
    assert {matrix[phi] for phi in S} == {0, 8, 32, 40}
    change = extend(X, (1, 2, 4), (1, X[2][4], 4))
    assert {change[matrix[phi]] for phi in S} == D


def check_recurrence(X, XA):
    a, b, c, d, e, z = (1, 2, 4, 8, 16, 32)
    N = {g for g in XA if {g[x] for x in D} == D}
    assert len(XA) == 384 and len(N) == 128
    assert all((g[x] & 1) == (x & 1) for g in XA for x in range(64))
    swap = extend(X, (a, b, c), (a, c, b))
    shear = extend(X, (a, b, c), (X[a][z], b, c))
    assert swap in N and shear in N
    assert all(compose(g, shear) == compose(shear, g) for g in N)
    gens = (inner(X, c), compose(inner(X, a), swap), swap)
    copy = generated_permutations(gens)
    assert len(copy) == 64 and copy.isdisjoint({shear})
    assert copy | {compose(g, shear) for g in copy} == N
    # Extend equation (11) on the three generators to the full copy.
    f = {0: identity(64)}
    pending = deque([0])
    while pending:
        x = pending.popleft()
        for y, image in zip((a, b, c), gens):
            xy = X[x][y]
            ans = compose(f[x], image)
            if xy not in f:
                f[xy] = ans
                pending.append(xy)
            assert f[xy] == ans
    assert set(f.values()) == copy
    for x, y in product(range(64), repeat=2):
        assert f[X[x][y]] == compose(f[x], f[y])
    assert f[z] == inner(X, X[d][e])
    assert f[X[d][e]] == inner(X, d)
    assert {f[x] for x in D} | {compose(f[x], shear) for x in D} == central_shears(X, XA)
    for x in range(64):
        for g in (f[x], compose(f[x], shear)):
            assert g[z] == z
            assert g[X[d][e]] == (X[d][e] ^ (z if x & 1 else 0))


def gl(n):
    return prod(2**n - 2**i for i in range(n))


def print_orders():
    print(" m   center rank   bit length   order (if at most 150 bits)")
    G0 = 6 * 10 * 14 * 22 * 32 * 16
    print(f" 0         5       {G0.bit_length():6}       {G0}")
    assert G0 == 9461760
    K = prod(p * (p - 1) for p in (3, 5, 7, 11))
    Y, Q, u, n, h = 1, 64, 4, 4, 0
    previous = G0
    for i in range(16):
        m = i + 1
        G = K * (1 << ((u + 1) * n + u * (3 + h))) * gl(u) * Q
        assert n + 1 == (5 if m == 1 else 6 if m == 2 else m + 3)
        assert G > previous and G % previous == 0
        print(f"{m:2}        {n+1:2}       {G.bit_length():6}       "
              + (str(G) if G.bit_length() <= 150 else ""))
        previous = G
        Y *= (1 << (1 + u * (3 + h))) * gl(u)
        Q = 32 * Y
        h, u, n = u, n, 4 + max(i, 1)


P = table(32, p_multiply)
X = table(64, x_multiply)
D = {0, 24, 32, 56}
assert center(P) == {0, 1} and center(X) == {0, 32}
PA = automorphisms(P, (8, 4))
PS = central_shears(P, PA)
assert len(PA) == 64 and len(PS) == 4
check_seed(P, PA, X, PS)
print("Verified the seed as an isomorphism of marked groups.")
check_recurrence(X, automorphisms(X, (1, 2, 4)))
print("Verified the stabilizer, direct factors, shears and action on D.")
print("The following rows evaluate the proved recurrence.")
print_orders()
