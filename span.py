"""Finite instances of the orbit test of Lemma 7.2, with both outcomes.
No inference to Galois images or arbitrary dimensions is made here.
"""
from itertools import product
from math import gcd


def check(test):
    if not test:
        raise ArithmeticError("Orbit test failed")


def span(generators, m):
    group = {(0, 0, 0, 0)}
    for v in generators:
        if v not in group:
            group = {tuple((x+k*y) % m for x, y in zip(a, v))
                     for a in group for k in range(m)}
    return frozenset(group)


def run(m):
    # Matrices are stored by columns. Pairs of column vectors use the same order.
    vectors = tuple(product(range(m), repeat=4))
    gl = {A for A in vectors if gcd(A[0]*A[3]-A[1]*A[2], m) == 1}
    identity = (1, 0, 0, 1)

    def act(A, v):
        a, b, c, d = A
        x, y, u, w = v
        return ((a*x+c*y) % m, (b*x+d*y) % m, (a*u+c*w) % m, (b*u+d*w) % m)

    elements = {A: {v: act(A, v) for v in vectors} for A in gl}
    groups = {frozenset([identity])}
    todo = list(groups)
    while todo:
        N = todo.pop()
        for A in gl-N:
            if m != 2 and len(N) != 1:
                continue  # cyclic subgroups only over Z/4
            group = set(N)
            pending = list(N)
            while pending:
                x = pending.pop()
                for y in N | {A}:
                    z = elements[y][x]
                    if z not in group:
                        group.add(z)
                        pending.append(z)
            S = frozenset(group)
            if S not in groups:
                groups.add(S)
                todo.append(S)
    if m != 2:
        groups.add(frozenset(gl))
    spaces = {span([], m)}
    if m == 2:
        pending = list(spaces)
        while pending:
            W = pending.pop()
            for v in set(vectors)-W:
                Z = W | {tuple(i ^ j for i,j in zip(v,w)) for w in W}
                if Z not in spaces:
                    spaces.add(Z)
                    pending.append(Z)
        check((len(gl),len(groups),len(spaces)) == (6,6,67))
    else:
        check(len(gl) == 96)
    spans = {N: span(sorted(N),m) for N in groups}
    stabilizers = {W: {A for A in gl if all(elements[A][v] in W for v in W)}
                   for W in spaces | set(spans.values())}
    passed = failed = 0
    for N in groups:
        orbit = span([elements[A][identity] for A in N],m)
        check(orbit == spans[N])
        for H in groups:
            if not N <= H:
                continue
            stable = H <= stabilizers[orbit]
            check(stable == (spans[H] == spans[N]))
            if m == 2:
                check(stable == all(H <= stabilizers[W] for W in spaces if N <= stabilizers[W]))
            if stable:
                passed += 1
            else:
                failed += 1
    check(passed > 0 and failed > 0)
    print("mod",m,"groups",len(groups),"inclusions",passed+failed,
          "equal spans",passed,"unequal spans",failed)


if __name__ == '__main__':
    run(2)
    run(4)
