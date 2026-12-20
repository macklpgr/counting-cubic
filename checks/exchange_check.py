"""Exhaustive check of tagged cycle inversion in Section 12 for J <= 6.

With no forbidden arcs, every rooted cycle of distinct indices is allowed.
This maximises preimages at fixed output for the chosen reserve convention.
No claims about safety or the proof of cut density are made by this test.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations


def test(n):
    letters = list(range(n))
    total = 0
    for p in letters:
        others = [i for i in letters if i != p]
        inverse = Counter()
        tours = []
        for length in range(2,n+1):
            for seq in permutations(others,length-1):
                cycle = (p,)+seq+(p,)
                stop = next(k for k in range(1,length+1) if cycle[k]>=p)
                tours.append((cycle,stop,length))
        for src in permutations(letters,p):
            for b in letters:
                if b in src:
                    continue
                reserve = tuple(i for i in letters if i not in src and i!=b)
                match = src+(b,)+reserve
                for cycle,stop,length in tours:
                    out = list(match[:p+1])
                    for j in range(stop):
                        out[cycle[j]] = match[cycle[j+1]]
                    assert len(set(out)) == p+1
                    inverse[tuple(out),stop,length] += 1
                    total += 1
        for (out,stop,length),count in inverse.items():
            assert count <= n**(length-1), (n,p,out,stop,length,count)
    return total


def thresholds():
    for h in range(8,206,2):
        c, m, cost = 2, 0, 0
        for j in range(1,h-2):
            assert 3*c == 2*(2**j-(-1)**j)
            if j%2:
                cost += c
                last = 2 + sum(2**(v-1) for v in range(3,j+1,2))
                assert 3*last <= 2*2**j+6
            c,m = c+2*m,c
        assert 9*cost <= 2**h+3*h
    assert 1-F(4,9)-F(1,2)>F(1,20)
    assert 1-2*F(4,9)>F(1,10)
    assert 1-F(2,3)*F(4,3)>F(1,10)
    assert 200 < 2**9
    print('Walk counts and final-step estimates through h = 204: pass')


if __name__ == '__main__':
    thresholds()
    print('Tagged exchange inversions through J = 6:',sum(test(j) for j in range(2,7)))
