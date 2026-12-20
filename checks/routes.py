"""Test actual cycles, not just terminal patterns. No girth assumption here.
Check all padded-layer deletions on one small width-five ring and its reverse.
Python 3.10+, standard library. No external data or calls.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from random import Random

m, blocks, units = 5, 4, 18
N = 2*blocks*units
I = range(m)
rng = Random(12019)
def vertex(h,x,i):
    return 4*m*h + 4*(i%m) + "LRlr".index(x)
def flip(v):
    h,v = divmod(v,4*m)
    i,r = divmod(v,4)
    return vertex(-h%N,"RLrl"[r],-i-(r>=2))
def edge(a,b):
    return (min(a,b),max(a,b))
def cycle(h):
    vs = [vertex(h,x,i) for i in I for x in ('LRlr' if h%2 else 'LR')]
    return {edge(u,v) for u,v in zip(vs,vs[1:]+vs[:1])}
def matching(h,p):
    return {edge(vertex(h,'L',i),vertex((h+1)%N,'R',p[i])) for i in I}
def make():
    E = set()
    for h in range(N):
        E.update(cycle(h))
        E.update(matching(h,rng.sample(list(I),m)))
    # Jumplinks across opposite blocks, permuting the padded slots.
    for b in range(blocks):
        def jump_slots(j,x):
            return [vertex(h,x,i) for h in range(2*j*units+1,2*(j+1)*units,2) for i in I]
        sinks = jump_slots((b+2)%4,'r')
        rng.shuffle(sinks)
        E.update(edge(x,y) for x,y in zip(jump_slots(b,'l'),sinks))
    return E
def check_cycle(E,vs):
    adj = [[] for _ in range(N*4*m)]
    for x,y in E:
        adj[x].append(y)
        adj[y].append(x)
    assert {x for x,a in enumerate(adj) if a}==vs
    assert all(len(adj[x])==2 for x in vs)
    x = start = min(vs)
    last = -1
    for j in range(len(vs)):
        last,x = x,next(a for a in adj[x] if a!=last)
        if x==start:
            assert j+1==len(vs)
            return
    raise AssertionError('not a cycle')

def run(E,reverse):
    adj = [[] for _ in range(N*4*m)]
    for x,y in E:
        adj[x].append(y)
        adj[y].append(x)
    vs = {x for x,a in enumerate(adj) if a}
    assert len(vs)==N*3*m and all(len(adj[x])==3 for x in vs)
    def external(h,x,i):
        return next(y for y in adj[vertex(h,x,i)] if y//(4*m)!=h)
    p = [[external(h,'L',i)//4%m for i in I] for h in range(N)]
    for h in range(N):
        assert sorted(p[h])==list(I) and matching(h,p[h])<=E and cycle(h)<=E
    # Intervals of layers, no boundary link included.
    U = [tuple(range(max(1,2*b*units),2*(b+1)*units)) for b in range(blocks)]
    if reverse:
        U = [tuple(-h%N for h in reversed(u)) for u in reversed(U)]
    def strip(a,b):
        return next((u for u in U if a<u[0] and u[-1]<b),())
    @lru_cache(None)
    def transfer(h,X,rule):
        # Compute the labelled map by following the paths on the real layer.
        cuts = {edge(vertex(h,'R',i),vertex(h,'L',i+rule)) for i in X}
        assert cuts <= cycle(h)
        layer = cycle(h)-cuts
        ans = []
        for i in X:
            y = vertex(h,'R',i)
            while True:
                f = next((e for e in layer if y in e),None)
                if f is None:
                    break
                layer.remove(f)
                y = sum(f)-y
            assert y%4==0
            ans.append(p[h][y//4%m])
        assert not layer
        return tuple(ans)
    routing = {}
    for u in U:
        for k in (1,2,3):
            slots = list(permutations(I,k))
            for X in slots:
                seen = {X:()}
                for h in u:
                    seen = {transfer(h,Z,r):seq+(r,) for Z,seq in seen.items()
                            for r in range(1 if h%2 else 2)}
                assert len(seen)==len(slots)
                routing[u,X] = seen
    def fixed(a,b,X):
        Z = tuple(p[a][i] for i in X)
        for h in range(a+1,b):
            Z = transfer(h,Z,0)
        return Z
    def realise(a,b,X,Y):
        u = strip(a,b)
        rules = {}
        if u:
            Z = fixed(a,u[0],X)
            T = next(t for t in routing[u,Z] if tail(t,u[-1]+1,b)==Y)
            rules = dict(zip(u,routing[u,Z][T]))
        cuts = []
        Z = tuple(p[a][i] for i in X)
        for h in range(a+1,b):
            r = rules.get(h,0)
            cuts.append((h,Z,r))
            Z = transfer(h,Z,r)
        assert Z==Y
        return cuts
    def tail(Z,start,b):
        for h in range(start,b):
            Z = transfer(h,Z,0)
        return Z
    def apply_cuts(h,ins,r):
        result = cycle(h).copy()
        for i in ins:
            result.remove(edge(vertex(h,'R',i),vertex(h,'L',i+r)))
        return result
    def links(h,outputs):
        return {edge(vertex(h,'L',i),external(h,'L',i)) for i in outputs}
    def active(h,i):
        return vertex(h,'L',i)
    def special(h,aux):
        L = apply_cuts(h,aux,0)
        if h==hole:
            L = {e for e in L if gone not in e}
        else:
            L.remove(edge(jump_r,active(h,f[h])))
        return L
    def qzero(Q,aux):
        M = special(Q,aux)
        ends = {active(Q,i) for i in (*aux,f[Q])}
        # Trace all three outputs. q0 goes to the jump, or is the single
        # output not paired with another ordinary output.
        through = []
        for a in ends:
            y = a
            prev = None
            while True:
                e = next((e for e in M if y in e and e!=prev),None)
                if e is None: break
                y,prev = sum(e)-y,e
            if y in (jump_l,jump_r):
                return a//4%m
            if y not in ends:
                through.append(a)
        assert len(through)==1
        return through[0]//4%m
    stats = Counter()
    for hole in range(1,N,2):
      for typ in 'Rr':
       for i in I:
        gone = vertex(hole,typ,i)
        jump_l = vertex(hole,'l',i)
        jump_r = external(hole,'l',i)
        recv = jump_r//(4*m)
        P,Q = sorted((hole,recv))
        f = {hole:(i+(typ=='r'))%m, recv:(jump_r//4+1)%m}
        assert strip(P,Q)
        assert strip(0,P) or strip(Q,N)
        rootfix = (0,m-1)
        if strip(Q,N):
            z = next(z for z in range(1,m-1) if fixed(0,P,(z,))[0]!=f[P])
            rule = 0
            pa = fixed(0,P,(z,))
            qa = tuple(j for j in I if j!=f[Q])[:2]
            qo = (f[Q],)+qa
            q0 = qzero(Q,qa)
            destination = next(Y for Y in permutations(rootfix+(z,)) if Y[qo.index(q0)]!=0)
            stats['free three']+=1
        else:
            required = {next(y for y in I if fixed(Q,N,(y,))[0]==r) for r in rootfix}
            required.add(f[Q])
            if len(required)<3: required.add(min(set(I)-required))
            qa = tuple(sorted(required-{f[Q]}))
            qo = (f[Q],)+qa
            q0 = qzero(Q,qa)
            destination = fixed(Q,N,qo)
            z, = set(destination)-set(rootfix)
            # Cutting L_z R_z gives through input R_0.
            rule = int(destination[qo.index(q0)]==0)
            pa = (next(j for j in I if j!=f[P]),)
            stats['fixed three',rule]+=1
        po = (f[P],)+pa
        B = {e for e in apply_cuts(0,[z],rule) if active(0,0) not in e}
        base = B|special(P,pa)|special(Q,qa)|{edge(jump_l,jump_r)}
        def across(a,b,X,Y):
            paths = links(a,X)
            for h,S,r in realise(a,b,X,Y):
                paths |= apply_cuts(h,S,r)|links(h,[(j+r)%m for j in S])
            return paths
        base |= across(0,P,(z+rule,),pa)|across(Q,N,qo,destination)
        for perm in permutations(qa):
            candidate = base|across(P,Q,po,perm)
            assert candidate<=E
            try:
                check_cycle(candidate,vs-{active(0,0),gone})
            except AssertionError:
                continue
            break
        else:
            raise AssertionError((reverse,P,Q,gone))
        stats['total']+=1
    print('reverse' if reverse else 'forward',dict(stats))
    assert stats['total']==m*N and stats['fixed three',0] and stats['fixed three',1]

if __name__=='__main__':
    G=make()
    print('Ring vertices',N*3*m,'edges',len(G),'width',m)
    run(G,False)
    run({edge(flip(x),flip(y)) for x,y in G},True)
    print('All padded-layer deletions passed.')
