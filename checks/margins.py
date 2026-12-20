"""Arithmetic checks for Sections 5, 12 and 13. No floating-point estimates."""
from fractions import Fraction as Q
from math import ceil


def parameters():
    # Sample both sides of dyadic breakpoints in s. All L in this replay
    # are integers. The paper proves estimates for real L and eta.
    count = 0
    for exp in (3, 4, 5, 8, 12, 32, 72):
        for scale in (Q(1), Q(999,1000), Q(2,3)):
            eta = scale/2**exp
            delta = eta**2/4096
            s = (ceil(1/delta)-1).bit_length()
            K, B = 5*s+2, 2**(s+2)
            cap = ceil(64/eta**2)+3
            assert cap*delta**2 < eta**2/64
            assert 1/((1-2*delta)*(1+eta)) <= 1-3*eta/4
            assert 3*delta+(1+6*delta)*(1-3*eta/4) <= 1-eta/2
            assert 3*eta**2/40-22*delta >= eta**2/16
            assert Q(3,B) < delta
            threshold = ceil(2**21/eta**2)
            for L in [threshold, threshold+1, 2*threshold-1, 2*threshold+1]:
                u = (L-1).bit_length()
                w = B*42*L
                d = 2**(K+s+6)*u
                A = (2*d+1)*w+1
                C = A+1
                assert 2**s <= L and delta*L >= 512
                assert C <= L**10 and 3*43*2**10*u+2 < L**2
                assert L-14 > 2048*(10*u+16)
                assert Q(168,L-2) < delta
                assert 24*2**K < delta*d
                assert Q(2*d*w,C) >= 1-delta
                # Compare to 2^L without allocating exponentially large n.
                assert ceil(8*C*(C+2)/delta).bit_length() < L
                assert ceil(32*6/delta**2).bit_length() < (L-2)//2
                # S = n/2 - 2 - r. The rounding remainder depends only
                # on these four residues, so use modular exponentiation.
                for r in (0, 1, 2):
                    R = sum(2*Q((pow(2,L-1,4*t)-2-r)%(4*t),4)+2*C*t
                            for t in (A,C))
                    assert R.denominator == 1 and R >= A*C
                    x = (int(R)*pow(A,-1,C))%C
                    y, z = divmod(int(R)-A*x,C)
                    assert y >= 0 and z == 0 and A*x+C*y == R
                    count += 1
    print('Long-exchange margins and exact rounding residues:', count)


def independent_tail(d):
    # Alternate implementation of the 12-step jump bound. The two cycle
    # directions are distinct, including on ordinary layers. pos is the
    # offset in L,R,l,r. Entry 0 means a link or a jump was just taken.
    n = d+1
    types = [(i,p,a) for i in range(n) for p in range(4 if i else 2)
             for a in (-1,0,1)]
    scores = {x:int(x[1]>=2) for x in types}
    for _ in range(12):
        new = {}
        for i,p,a in types:
            total = sum(scores[i,(p+j)%(4 if i else 2),j]
                        for j in (-1,1) if j != -a)
            if a and p<2:
                total += scores[(i+1-2*p)%n,1-p,0]
            elif a:
                total += max(scores[j,5-p,0] for j in range(1,n))
            new[i,p,a] = total
        scores = new
    return max(scores.values())


if __name__ == '__main__':
    for k, gamma in [(3,Q(11,10)),(8,Q(101,100))]:
        assert k*(k-1)*gamma/10000 + gamma**k/2 < Q(2,3)
    assert 2**63-4-2**18*(4*200*64+1) > (200*64)*(200*64+1)
    parameters()
    assert [independent_tail(d) for d in (4,5)] == [2051,2079]
    print('Both jump suffix maxima reproduced with oriented cycle slots.')

