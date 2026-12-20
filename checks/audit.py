"""Independent arithmetical tests. Python 3.10+, no third-party packages."""
from collections import Counter
from itertools import product
from math import gcd
import bounds

def independent(d):
    # Alternative unwrapping. A state is the type *and* incoming slot.
    # L,R,l,r have offsets 0,1,2,3 around a four-site period in a padded
    # cycle. In an ordinary layer use a two-site period. No type list is
    # shared with bounds.py. Slot +1 or -1 records the step just used.
    def run(i,side):
        a=i if side==0 else i+1
        sign=1-2*side
        F=Counter({(a,side,0):1})
        total=hits=0
        for length in range(1,90):
            G=Counter()
            for (layer,pos,last),cnt in F.items():
                period=4 if layer%(d+1) else 2
                for step in [-1,1]:
                    if last!=-step:
                        G[layer,(pos+step)%period,step]+=cnt
                if last and pos<2:
                    G[layer+1-2*pos,1-pos,0]+=cnt
            total+=sum(G.values())
            hits+=sum(G[a+sign,1-side,t] for t in [-1,1])
            if length>=59 and length%2:
                yield (length+3,hits,total)
            F=G
    for i in range(d+1):
        first=list(bounds.local_walks(d,i))
        assert first==list(run(i,0))
        backward=list(run(i,1))
        # Walk reversal preserves hits. All-target counts use the reflected
        # starting layer, which need not be in the same residue class.
        assert [r[1] for r in first]==[r[1] for r in backward]
        assert backward==list(bounds.local_walks(d,(-i-1)%(d+1)))
    print(f'Local: d={d}, forward and backward slot counts match through H=92.')

def minima():
    # Three slots at A, three at I. Distinguish the two AA slots.
    types=['AA','AI','IA','U','V']
    labels=['AA','AA','AI','IA','U','V']
    tails='AAAIII'
    reverse=[1,0,3,2,4,5]
    F=[[int(k==lab) for k in types] for lab in labels]
    for _ in range(5):
        F=[[sum(F[j][u] for j,t in enumerate(tails) if t==tails[r] and j!=r)
            for u in range(5)] for r in reverse]
    assert F[0]==F[1]
    assert F[1:]==[[13,5,6,4,4],[12,8,2,5,5],[10,2,8,6,6],[8,6,5,6,7],[8,6,5,7,6]]
    assert [min(col) for col in zip(*F)]==[8,2,2,4,4]
    assert [sum(col) for col in zip(*F)]==[64]+[32]*4
    print('Long exchanges: verified five-state fifth power by six slots.')

def orders():
    cases=0
    for L in [64,65,66,80,100,128,256,1024,4096]:
      b=42*L
      for base in [2**L,2**L+2,2**(L+1)-2]:
       for z in [b,b+1,b+42]:
        u=next(v for v in range(28*z,28*z+4) if v%11 and (v+1)%3)
        A,C=9*u,11*(u+1)
        assert gcd(A,C)==1
        S=base//2-2
        coeff=[A,A,C,C]
        m=[S//(4*t)-C for t in coeff]
        R=S-sum(t*j for t,j in zip(coeff,m))
        x=(R*pow(A,-1,C))%C
        y=(R-A*x)//C
        assert min(x,y)>=0
        m[0]+=x
        m[2]+=y
        assert all(100*j*8*t>=99*base for t,j in zip(coeff,m))
        assert 4+2*sum(t*j for t,j in zip(coeff,m))==base
        cases+=1
    for g in range(8,2001):
        short=g-g%2
        e=1 if short%4==0 else 2
        q=(short-2-2*e)//4
        assert q>=1 and 2*e+4*q+2==short
        if g%2: assert 2*(e-1)+1+4*q==g-4
    print(f'Orders: {cases} integer decompositions, cycle lengths g=8..2000.')

def blocks():
    # Allow both placements of the root relative to its own remaining
    # block. Verify the guarantee needed by the short-interval case.
    for n in range(4,40):
        for rev in [False,True]:
            order = list(range(n))[::(-1 if rev else 1)]
            for p,q in product(range(n),repeat=2):
                if (p-q)%n in (0,1,n-1): continue
                a,b=sorted([order.index(p),order.index(q)])
                assert b-a>=2
                assert a>0 or b<n-1
    print('Block separation: all allowed pairs and both directions for 4..39 blocks.')

if __name__=='__main__':
    for d in (4,5): independent(d)
    minima()
    orders()
    blocks()
