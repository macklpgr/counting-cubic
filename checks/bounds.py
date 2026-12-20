"""Integer certificates for the padded rings. Python 3.10+, no dependencies."""
from collections import Counter

def neighbours(d,vertex):
    # d padded layers after one ordinary. Keep actual layer, not its residue.
    i,x = vertex
    pad = i % (d+1)
    if x == 'L':
        return [(i,'R'), (i,'r' if pad else 'R'), (i+1,'R')]
    if x == 'R':
        return [(i,'L'), (i,'l' if pad else 'L'), (i-1,'L')]
    assert pad
    if x == 'l':
        return [(i,'R'), (i,'r')]
    assert x == 'r'
    return [(i,'L'), (i,'l')]

def arcs(d):
    return [((i,x),z) for i in range(d+1)
            for x in ('LRlr' if i else 'LR')
            for z in neighbours(d,(i,x))]

def forward(d,a,b):
    ns = neighbours(d,b)
    ns.remove(a) # subtract just one occurrence on ordinary layers
    return ns

def local_walks(d,i):
    start = (i,'L')
    paths = Counter((start,x) for x in neighbours(d,start)[:2])
    hits = total = 0
    for length in range(1,90):
        hits += sum(c for (a,b),c in paths.items() if b==(i+1,'R') and a[0]==b[0])
        total += sum(paths.values())
        h = length + 3
        if h>=62 and h%2==0:
            yield h,hits,total
        after = Counter()
        for (a,b),c in paths.items():
            for z in forward(d,a,b):
                after[b,z] += c
        paths = after

def continuations(d,a,b,n):
    if n == 0:
        return 1
    return sum(continuations(d,b,c,n-1) for c in forward(d,a,b))

def passive_bound(d):
    # State is (current vertex type, incoming slot). A passive vertex has
    # local slots 0 and 1, jump slot 2. Maximise over the next jump's layer.
    states = [((j,x),k) for j in range(d+1) for x in ('LRlr' if j else 'LR')
              for k in range(3)]
    score = {s:int(s[0][1].islower()) for s in states}
    def next_score(v,slot):
        if v[1].islower() and slot==2:
            y = 'r' if v[1]=='l' else 'l'
            return max(score[(j,y),2] for j in range(1,d+1))
        w = neighbours(d,v)[slot]
        rev = neighbours(d,w).index(v) # ordinary parallel slots interchangeable
        return score[(w[0]%(d+1),w[1]),rev]
    for _ in range(12):
        score = {(v,k): sum(next_score(v,i) for i in range(3) if i!=k)
                 for v,k in states}
    return max(score.values())

def check():
    for d in (4,5):
        four = max(continuations(d,a,b,4) for a,b in arcs(d))
        last = passive_bound(d)
        assert four<=14 and last*100<=51*4096
        print(f'd={d}, four-step max {four}, passive twelve-step max {last}/4096')
        all_starts = [list(local_walks(d,i)) for i in range(d+1)]
        for row in zip(*all_starts):
            h = row[0][0]
            use_total = h>=90
            D = max(entry[2 if use_total else 1] for entry in row)
            bad = 2*D + 2**(h//2) + 7
            lhs = 11*bad*100*8*(2*d+1)*28*(42*(h+2)+2)
            rhs = 99*2**(h+2)
            assert lhs < rhs
            print(f'  H={h} {"all" if use_total else "hits"}={D} '
                  f'11B/m_lower < {(1000000*lhs//rhs+1)/1000000:.6f}')
    # Arithmetic independent of H at the minimum b and H.
    assert 99*4*(22*2688-6)*1000 > 172*100*9*2*28*2688
    assert 2**31+2**14 < 2**62//1000
    for b in range(33):
        assert any((28*b+s)%11 and (28*b+s+1)%3 for s in range(4))
    print('All checks passed.')

if __name__=='__main__':
    check()
