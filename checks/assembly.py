"""Exhaust the two trees at the level of port pairings in Section 2."""
from collections import Counter
from functools import lru_cache
from itertools import product

# Centre and leaf vertices 0..11, pieces 0,1 for B and 2,3 for D.
# Incidences use 12+4*piece+port.
def half_edges(h):
    base = h*6
    yield base,base+1
    for row,col in product(range(2),repeat=2):
        leaf = base+2+2*row+col
        yield leaf,base+row
        d = row+2*(row ^ col ^ (1-h))
        b = (row if col else h)+2*(row ^ (h*col))
        yield leaf,12+4*(2+h)+d
        yield leaf,12+4*col+b


@lru_cache(None)
def options(h,missing):
    alive = set(range(6*h,6*h+6))-{missing}
    edges = [(a,b) for a,b in half_edges(h) if missing not in (a,b)]
    good = []
    for mask in range(1<<len(edges)):
        chosen = [(a,b) for i,(a,b) in enumerate(edges) if mask>>i & 1]
        degree = Counter(v for edge in chosen for v in edge)
        if all(degree[v]==2 for v in alive):
            good.append(chosen)
    return good


def connected(edges):
    adj = {}
    for a,b in edges:
        adj.setdefault(a,set()).add(b)
        adj.setdefault(b,set()).add(a)
    seen, stack = set(), [next(iter(adj))]
    while stack:
        u = stack.pop()
        if u not in seen:
            seen.add(u)
            stack.extend(adj[u])
    return seen == set(adj)


def pairings(i,used,hole):
    base = 12+4*i
    a = sorted(x for x in used if base<=x<base+4)
    if hole and hole[0]==i:
        need = base+2*(1-hole[1])
        if a==[need,need+1]:
            yield [(a[0],a[1])]
    elif len(a)==2 and a[0]<base+2<=a[1]:
        yield [(a[0],a[1])]
    elif len(a)==4:
        for x,y,z,t in ((0,1,2,3),(0,2,1,3)):
            yield [(a[x],a[y]),(a[z],a[t])]


def count(missing=-1,hole=None):
    result = 0
    left = options(0,missing if 0<=missing<6 else -1)
    right = options(1,missing if missing>=6 else -1)
    def contract(x):
        return x if x<12 else 12+(x-12)//4
    for u,v in product(left,right):
        edges = u+v
        used = {w for edge in edges for w in edge if w>=12}
        choices = [list(pairings(i,used,hole)) for i in range(4)]
        if not all(choices) or not connected([(contract(a),contract(b)) for a,b in edges]):
            continue
        result += 1
        assert any(connected(edges+sum(parts,[])) for parts in product(*choices))
    return result


if __name__=='__main__':
    assert sorted(v for h in (0,1) for a,v in half_edges(h) if v>=12)==list(range(12,28))
    assert count()==0
    trees = [count(i) for i in range(12)]
    pieces = [count(hole=i) for i in product(range(4),range(2))]
    assert min(trees+pieces)>0
    print('Connected balanced selections: intact 0, trees',trees,'pieces',pieces)

