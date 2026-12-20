"""Finite audits of Sections 6 to 9. Python 3.10+, no dependencies.
The tests cover the local cuts, actual path components of a linear run and
the two arbitrary bijections supplied by its universal strips. No girth
or strip-universality claim is inferred from these toy widths.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

rng = Random(20261219)


def subsets(a):
    for k in range(len(a)+1):
        yield from map(set, combinations(sorted(a), k))


def paths(adj, ends):
    # Return the pairing of the ends. Reject isolated vertices and circuits.
    assert all(len(es) in (1, 2) for es in adj.values())
    assert ends == {v for v, es in adj.items() if len(es) == 1}
    walked, pair = set(), {}
    for u in sorted(ends):
        if u in walked:
            continue
        v = u
        while True:
            assert v not in walked
            walked.add(v)
            nxt = adj[v] - walked
            if not nxt:
                break
            v, = nxt
        assert v != u and v in ends
        pair[u] = v
        pair[v] = u
    assert len(walked) == len(adj)
    return pair


def cycle(n, hole=None):
    return {i: {(i-1) % n, (i+1) % n} - {hole} for i in range(n) if i != hole}


def cut(adj, a, b):
    adj[a].remove(b)
    adj[b].remove(a)


def padded(w, hole, extra, incoming):
    # Sites are an optional R/r hole and zero, one or two r-L cuts.
    a = cycle(4*w, hole)
    jumps = {4*t+3 for t in extra}
    fixed = {(t+1) % w for t in extra}
    if hole is not None:
        jumps.add(4*(hole//4)+2)
        fixed.add(((hole+1)//4) % w)
    assert len(fixed) == len(jumps) and not (fixed & incoming)
    for t in extra:
        cut(a, 4*t+3, (4*t+4) % (4*w))
    for i in incoming:
        cut(a, 4*i, 4*i+1)
    ins, outs = {4*i+1 for i in incoming}, {4*i for i in incoming | fixed}
    pair = paths(a, ins | outs | jumps)
    assert all(pair[u] not in ins for u in ins)
    return a, jumps, fixed


def root(w, j, I, pos):
    a = cycle(2*w, 2*j)
    order = [(j+i) % w for i in range(w) if (j+i) % w in I]
    assert order[0] == j and order[-1] == (j-1) % w
    out = set()
    for index, p in enumerate(order[1:-1], 1):
        t = (p + int(index > pos)) % w
        cut(a, 2*p+1, 2*t)
        out.add(t)
    assert len(out) == len(I)-2
    ins = {2*i+1 for i in I}
    pair = paths(a, ins | {2*i for i in out})
    assert pair[2*order[pos]+1] == 2*order[pos+1]+1
    assert sum(pair[x] in ins for x in ins) == 2
    return a, out


def local_tests():
    count = 0
    w = 6
    for hole in [None] + list(range(1, 4*w, 2)):
        for d in (1, 2):
            for extra in combinations(range(w), d-int(hole is not None)):
                fixed = {(t+1) % w for t in extra}
                if hole is not None:
                    fixed.add(((hole+1)//4) % w)
                if len(fixed) != d:
                    continue
                for incoming in subsets(set(range(w))-fixed):
                    padded(w, hole, extra, incoming)
                    count += 1
    print('Padded local systems:', count)
    assert count == 1776
    count = 0
    w = 9
    for j in range(w):
        for k in (6, 7, 8):
            for I in combinations(range(w), k):
                if j in I and (j-1) % w in I:
                    for pos in range(k-1):
                        root(w, j, set(I), pos)
                        count += 1
    print('Root local systems:', count)
    assert count == 3150


def components(adj):
    cc = {}
    for x in adj:
        if x in cc:
            continue
        todo = [x]
        while todo:
            v = todo.pop()
            if v not in cc:
                cc[v] = x
                todo.extend(adj[v])
    return cc


def add(adj, x, y):
    assert x != y and y not in adj[x]
    adj[x].add(y)
    adj[y].add(x)


def middle_case(w, sites, hole_site, hole_kind):
    # P O O P O O B O O P O O P. Each O can shift by 0 or 1.
    labels = set(range(w))
    pads = (0, 3, 9, 12)
    pre = sum(t < 6 for t in sites)
    post = len(sites)-pre
    d = len(sites)
    Fset, extra, hole = {}, {}, {}
    for t in pads:
        fs = rng.sample(range(w), sites.count(t))
        Fset[t] = set(fs)
        hole[t] = None
        if t == hole_site:
            f = fs.pop()
            hole[t] = 4*((f-(hole_kind == 3)) % w)+hole_kind
        extra[t] = [(f-1) % w for f in fs]
    j = rng.randrange(w)
    link = [rng.sample(range(w), w) for _ in range(12)]
    inverse = [[p.index(t) for t in range(w)] for p in link]
    # Search for the shifts used in the proof and construct a legal root set.
    for bits in product((0, 1), repeat=8):
        shift = dict(zip((1,2,4,5,7,8,10,11), bits))
        req = set()
        for t in range(6):
            req.update(Fset.get(t, ()))
            req = {link[t][(i+shift.get(t,0)) % w] for i in req}
        ban = set()
        for t in range(12,6,-1):
            ban = {(i-shift.get(t,0)) % w for i in ban}
            ban.update(Fset.get(t, ()))
            ban = {inverse[t-1][i] for i in ban}
        if len(req) != pre or len(ban) != post:
            continue
        avoid = ban | {(i-1) % w for i in ban}
        if req & avoid:
            continue
        I = req | {j, (j-1) % w}
        avail = sorted(labels - avoid - I)
        if len(avail) >= 8-post-len(I):
            I.update(rng.sample(avail, 8-post-len(I)))
            break
    else:
        raise AssertionError('index feasibility')
    incoming = {6:I}
    for t in reversed(range(6)):
        out = {inverse[t][i] for i in incoming[t+1]}
        assert Fset.get(t,set()) <= out
        incoming[t] = {(i-shift.get(t,0)) % w for i in out-Fset.get(t,set())}
    assert len(incoming[0]) == 8-d
    # Test the actual paths at the two possible root pairings.
    for pos in (0, 1):
        adj, jumps, pending = {}, [], []
        for t in range(13):
            inp = incoming[t]
            if t == 6:
                a, out = root(w, j, inp, pos)
            elif t in pads:
                a, J, fixed = padded(w, hole[t], extra[t], inp)
                jumps.extend((t,i) for i in sorted(J))
                out = inp | fixed
            else:
                a = cycle(2*w)
                for i in inp:
                    cut(a, 2*i+1, 2*((i+shift[t]) % w))
                out = {(i+shift[t]) % w for i in inp}
            stride = 4 if t in pads else 2
            adj.update({(t,x):{(t,y) for y in n} for x,n in a.items()})
            for x, i in pending:
                add(adj, x, (t,stride*i+1))
            if t < 12:
                pending = [((t,stride*i),link[t][i]) for i in sorted(out)]
                incoming[t+1] = {y for _,y in pending}
        assert len(out) == 6
        first = [(0,4*i+1) for i in sorted(incoming[0])]
        last = [(12,4*i) for i in sorted(out)]
        assert len(jumps) == d
        cc = components(adj)
        if len(set(cc.values())) == (len(first)+len(last)+d)//2:
            paths(adj, set(first+last+jumps))
            break
    else:
        raise AssertionError('root alternatives both closed a circuit')
    # Realise a random allowed local pairing for Z. Give each end its own
    # vertex and randomise both strip bijections, then join the circuits.
    ends = [(-1,i) for i in range(14)]
    a, b, js = ends[:len(first)], ends[len(first):len(first)+6], ends[14-d:]
    adj.update({x:set() for x in ends})
    add(adj, a[0], b[0])
    pool = a[1:]+b[1:]
    rng.shuffle(pool)
    for x,y in zip(jumps,js):
        add(adj,x,y)
        add(adj,y,pool.pop())
    while pool:
        add(adj,pool.pop(),pool.pop())
    rng.shuffle(first)
    rng.shuffle(last)
    match = dict(zip(a+b,first+last))
    for x,y in match.items():
        add(adj,x,y)
    assert all(len(neigh)==2 for neigh in adj.values())
    merges = 0
    while True:
        cc = components(adj)
        if len(set(cc.values())) == 1:
            return pos, merges
        x,y = next((strip[0], y) for strip in (a,b) for y in strip if cc[strip[0]]!=cc[y])
        cut(adj,x,match[x])
        cut(adj,y,match[y])
        match[x], match[y] = match[y], match[x]
        add(adj,x,match[x])
        add(adj,y,match[y])
        assert len(set(components(adj).values())) == len(set(cc.values()))-1
        merges += 1


def middle_tests():
    stats = Counter()
    for d in range(3):
        for sites in product((0,3,9,12), repeat=d):
            for hs, hk in [(None,None)] + [(s,h) for s in sorted(set(sites)) for h in (1,3)]:
                for _ in range(12):
                    pos, merges = middle_case(12, sites, hs, hk)
                    stats['total'] += 1
                    stats['second root pair'] += pos
                    stats['merges'] += merges
    print('Linear runs with strip interfaces:', dict(stats))
    assert min(stats.values()) > 0


def arithmetic():
    ratio = F(405,1000)
    assert 1-ratio-ratio/F(72,100) > F(1,40)
    assert 1-2*ratio > F(18,100)
    assert F(72,100)*F(4,3) == F(96,100)
    assert F(18,100)/40 > F(1,2**8)
    for h in range(8, 206, 2):
        assert 6 * sum(2**i for i in range(1,h-2,2)) < 2**h
    print('Sharper constants and odd-ball sums through h = 204: pass')


if __name__ == '__main__':
    local_tests()
    middle_tests()
    arithmetic()
