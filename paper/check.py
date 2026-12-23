#!/usr/bin/env python3
"""Exact checks for "Lower bounds for the metric distortion of short lotteries".
Python 3 standard library only; all arithmetic is in integers or Fractions.
Run: python3 check.py   (about a minute)"""
import random
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement as multisets

# ---------- the metric of Lemma 2, built from the rankings ----------
def metric(rankings, Z):
    """rows d(v,.) : voter with Z on top: 0 on Z, 2 elsewhere; else 3 below all of Z, 1 elsewhere"""
    Z = set(Z); D = []
    for r in rankings:
        last = max(i for i, c in enumerate(r) if c in Z)
        top = last == len(Z) - 1
        d = [0] * len(r)
        for i, c in enumerate(r):
            d[c] = (0 if c in Z else 2) if top else (3 if i > last else 1)
        D.append(d)
    return D

def costs(rankings, weights, Z):
    """(cost of a member of Z, list of all costs), from the metric itself"""
    D = metric(rankings, Z)
    C = [sum(w * d[c] for w, d in zip(weights, D)) for c in range(len(rankings[0]))]
    assert len({C[z] for z in Z}) == 1
    return C[next(iter(Z))], C

def is_consistent_pseudometric(rankings, D):
    m = len(rankings[0])
    if any(d[r[i]] > d[r[i+1]] for r, d in zip(rankings, D) for i in range(m-1)): return False
    rows = {tuple(d) for d in D}
    # four-point condition d(v,c) <= d(v,c') + d(w,c') + d(w,c)
    return all(max(x - y for x, y in zip(d, e)) <= min(x + y for x, y in zip(d, e)) for d in rows for e in rows)

def blowup(types, L):
    """types = [(group order, weight)]; every group becomes a cycle of L candidates, group g = gL..gL+L-1"""
    R, W = [], []
    for order, w in types:
        for s in range(L):
            R.append([g*L + (s+i) % L for g in order for i in range(L)]); W.append(w)
    return R, W

def min_over_p(lines):
    """min over real p in [0,1] of max of the lines p*A+(1-p)*B"""
    P = {F(0), F(1)}
    for (a, b), (c, d) in combinations(lines, 2):
        if a-b != c-d:
            p = (d-b) / (a-b-c+d)
            if 0 <= p <= 1: P.add(p)
    return min(max(p*a + (1-p)*b for a, b in lines) for p in P)

# ---------- limit values of blown-up profiles (Lemma 4) ----------
def limit_value(types, K):
    """exact minimum over all K-lists of the bound given by zero sets {o} (limit L->oo) and unions of groups"""
    G = len(types[0][0]); W = sum(w for _, w in types)
    pos = [({g: i for i, g in enumerate(o)}, w) for o, w in types]
    q = [[F(sum(w for p, w in pos if p[g] < p[h]), W) for h in range(G)] for g in range(G)]
    unions = []
    for r in range(1, G):
        for I in combinations(range(G), r):
            s = F(sum(w for p, w in pos if all(p[g] < r for g in I)), W)
            if s < 1:
                unions.append([F(sum(w for p, w in pos if all(p[g] < p[h] for g in I)), W) / (1-s) for h in range(G)])
    best = None
    for lst in multisets(range(G), K):
        k = [lst.count(g) for g in range(G)]; occ = [h for h in range(G) if k[h]]
        v = max(max(F(k[g]+1, 2) + sum(k[h]*q[g][h] for h in occ if h != g) for g in occ),
                max(sum(k[h]*u[h] for h in occ) for u in unions))
        if best is None or v < best: best = v
    return 1 + 2*best/K

def finite_value(types, L, K):
    """exact minimum over all K-lists of candidates, zero sets {o} and unions of groups, from the rankings"""
    R, W = blowup(types, L); G = len(types[0][0]); m = G*L
    sets = [[o] for o in range(m)] + [[g*L+i for g in I for i in range(L)] for r in range(1, G) for I in combinations(range(G), r)]
    M = [(o, C) for o, C in (costs(R, W, Z) for Z in sets) if o > 0]
    return min(max(F(sum(C[c] for c in S), K*o) for o, C in M) for S in multisets(range(m), K))

def digits(t): return [(tuple(map(int, o)), w) for o, w in t]
def cyc(G): return [(tuple((g+i) % G for i in range(G)), 1) for g in range(G)]
def five(a, b): # weight a for types g,g+1,..,g+4 ; weight b for types g,g+3,g+1,g+4,g+2
    return [(tuple((g+i) % 5 for i in o), w) for o, w in (((0,1,2,3,4), a), ((0,3,1,4,2), b)) for g in range(5)]

W2 = digits([("0123",116417),("0231",91225),("1230",212548),("2301",250845),("3012",328965)])
W3 = digits([("021435",70164),("045321",125790),("104523",175980),("145023",79013),("214530",46777),("245103",233881),
             ("251034",21112),("450213",59622),("450231",14538),("451032",8268),("502134",164855)])
W4 = digits([("0123",51571),("0213",250725),("1023",37371),("2103",249727),("3102",410607)])
W5 = digits([("12430",288736),("14230",14197),("24130",211264),("34120",397555),("41203",88248)])
W6 = digits([("04321",96591),("10432",211101),("14302",182289),("23041",190154),("24301",179256),("30421",79077),("43021",61532)])

if __name__ == "__main__":
    # Lemma 2: random profiles, all zero sets
    rnd = random.Random(1); n = 0
    for _ in range(150):
        m = rnd.randint(2, 6); R = [rnd.sample(range(m), m) for _ in range(rnd.randint(1, 6))]
        for r in range(1, m+1):
            for Z in combinations(range(m), r):
                D = metric(R, Z); assert is_consistent_pseudometric(R, D)
                s = sum(set(v[:r]) == set(Z) for v in R); o, C = costs(R, [1]*len(R), Z); assert o == len(R)-s
                for c in set(range(m)) - set(Z):
                    assert C[c] == o + 2*sum(all(v.index(z) < v.index(c) for z in Z) for v in R)
                n += 1
    print("Lemma 2: checked on", n, "random (profile, Z) pairs")

    # Theorem 1: finite instances, t = 5/12 (weights 7 and 5); a = candidate 0 by symmetry
    for L, claim in ((5, F(713,283)), (40, F(87854,34029))):
        R, W = blowup(five(7, 5), L); best = None; memo = {}
        def line(Z, b):
            key = tuple(Z)
            if key not in memo:
                if L == 5: assert is_consistent_pseudometric(R, metric(R, Z))
                memo[key] = costs(R, W, Z)
            o, C = memo[key]; return F(C[0], o), F(C[b], o)
        for b in range(5*L):
            i, j = divmod(b, L)
            Zs = [[L-1], [i*L+(j-1) % L], range(4*L, 5*L), range((i+4) % 5*L, (i+4) % 5*L+L)]
            v = min_over_p([line(Z, b) for Z in Zs]); best = v if best is None else min(best, v)
        assert best == claim; print("Theorem 1, L =", L, ":", best, "=", float(best))
    f = lambda x: 23*x**3 - 52*x**2 + 27*x - 4; D = lambda x: 3 - 2*x*(1-x)
    lo, hi = F(2837586528,10**10), F(2837586529,10**10); assert f(lo)*f(hi) < 0
    print("root x in (%.10f, %.10f), D* in (%.9f, %.9f)" % (lo, hi, D(hi), D(lo)))

    # small example: 9 candidates, 9 voters
    R, W = blowup(cyc(3), 3); S = [costs(R, W, [o]) for o in range(9)] + [costs(R, W, range(3*g, 3*g+3)) for g in range(3)]
    v = min(min_over_p([(F(C[a], o), F(C[b], o)) for o, C in S]) for a in range(9) for b in range(a, 9))
    assert v == F(5,2); print("9 candidates, 9 voters:", v)

    # Theorem 5, and Proposition 7 (four groups, K = 3)
    for K in range(1, 9):
        c = 2 + F(3*K+2 if K % 2 == 0 else 3*K+1, 2*K*(K+1)); v = limit_value(cyc(K+1), K)
        assert v >= c; print("Theorem 5, K =", K, ": claimed", c, " value of the family", v)
    assert limit_value(cyc(4), 3) == F(5,2)

    # weighted profiles of Propositions 6 and 8
    for name, T, K, c in (("W2",W2,2,F(534207,200000)), ("W3",W3,3,F(3020101,1206069)), ("W4",W4,4,F(705304,294697)),
                          ("W5",W5,5,F(1617059,697067)), ("W6",W6,6,F(139339,60661))):
        v = limit_value(T, K); assert v == c; print(name, "K =", K, ":", v, "=", float(v))

    # Lemma 4 against full finite computations
    for T, K, L in ((cyc(3),2,3), (cyc(3),2,7), (W2,2,4), (W2,2,8), (cyc(4),3,3), (W4,4,2)):
        a, b = limit_value(T, K), finite_value(T, L, K); assert b >= a - F(2, L)
        print("Lemma 4: K =", K, "L =", L, "finite", float(b), ">= limit", float(a), "- 2/L")
    print("all checks passed")
