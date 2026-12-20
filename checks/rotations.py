"""Stress normal, split and reversed starts on an explicit alternating cycle.
We prescribe a feasible sequence of chord/jump answers. No assertion that
these are typical answers, nor that there is a high-girth completion.
This exercises the path operations, not the probability estimates.
"""
from collections import Counter
from random import Random
from check import cycle, paths, add, cut

rng = Random(600194)
stats = Counter()
n = 4096
gap = 8
marked = {2*i + b for i in range(0,n//2,gap) for b in (0,1)}
marked_pairs = {x for x in marked if x % 2 == 0}


def order(adj, start):
    result = [start]
    prev = None
    while True:
        u = result[-1]
        nxt = adj[u] - {prev}
        if not nxt:
            break
        prev = u
        result.append(nxt.pop())
        assert len(result) <= len(adj)
    return result


def orientations(adj, a):
    ends = {x for x in adj if len(adj[x]) == 1}
    assert a in ends
    links = paths(adj, ends)
    seq = [order(adj, a)]
    rest = ends - {a,links[a]}
    if rest:
        seq.append(order(adj,min(rest)))
    assert sum(map(len,seq)) == len(adj)
    return seq


def step(adj, a, t, retry=False):
    seq = orientations(adj, a)
    p = next(p for p in seq if t in p)
    assert t % 2 == 1 and a % 2 == 0 and t not in marked and a not in marked
    assert adj[t] == {(t-1)%n,(t+1)%n}
    if len(seq) == 2 and p != seq[0]:
        stats['cross-path'] += 1
    i = p.index(t)
    if retry:
        assert len(seq) == 1
        b = next(v for v in p[2:i-2] if v in marked_pairs)
        assert b+1 in p[:i]
        cut(adj,b,b+1)
        z = p[i+1]
        stats['split'] += 1
    else:
        z = p[i-1]
    cut(adj,t,z)
    add(adj,a,t)
    assert z % 2 == 0
    paths(adj, {u for u in adj if len(adj[u]) == 1})
    return z


def audit_last(adj, a, pivots):
    # Check the candidate-specific last-step argument on the edited path
    # orders, including the case of a pivot in a different component.
    pred = {v:u for p in orientations(adj,a) for u,v in zip(p,p[1:])}
    release = {pred[t]:t for t in pivots}
    assert len(release) == len(pivots)
    for u in range(1,n,2):
        options = [release[z] for z in ((u-1)%n,(u+1)%n) if z in release]
        if len(options)==2:
            stats['two neighbours before deletion'] += 1
        assert sum(t != u for t in options) <= 1


def exercise(kind, retry, two_jumps):
    # Retrying discards a trial. Keep both the pre-exposed pivot and the
    # identity of its ordinary release, which must differ from the reserve.
    adj = cycle(n, 7 if kind=='large' else None)
    starts = [6,8] if kind=='large' else []
    taken = {0}
    def pivot():
        while True:
            t = rng.randrange(1,n,2)
            if t%16 in (1,15):
                continue
            if all(min((t-x)%n,(x-t)%n)>55 for x in taken):
                taken.add(t)
                return t
    initial = [pivot() for _ in starts]
    jumps = []
    if kind=='padded':
        t = pivot()
        jumps.append(t)
        starts = [t+1 if retry==0 else t-1]
        cut(adj, t, starts[0])
        if retry==0:
            stats['padded retry'] += 1
    for index, a in enumerate(starts):
        if kind=='large':
            if retry==index:
                trial = {x:set(vs) for x,vs in adj.items()}
                other = step(trial,a,initial[index])
                step(trial,other,pivot())
            a = step(adj,a,initial[index],retry==index)
            if retry==index:
                assert a != other
        for _ in range(3):
            a = step(adj,a,pivot())
        # Simulate the target exit by a jump or a legal release to a mark.
        if two_jumps or (kind=='large' and index==0):
            jumps.append(a)
        else:
            seq = orientations(adj,a)
            pred = {v:u for p in seq for u,v in zip(p,p[1:])}
            cand = [t for t in pred if t%16==15 and pred[t] in marked
                    and all(min((t-x)%n,(x-t)%n)>55 for x in taken)]
            if not cand:
                jumps.append(a)
            else:
                t = rng.choice(cand)
                taken.add(t)
                assert step(adj,a,t) in marked
                stats['marked exits'] += 1
    ends = {x for x in adj if len(adj[x])==1}
    pair = paths(adj,ends)
    assert ends-set(jumps) <= marked
    ordinary_r = sum(x%2 for x in ends-set(jumps))
    cuts = []
    if len(jumps)==2 and pair[jumps[0]]==jumps[1]:
        p = order(adj,jumps[0])
        b = next(v for v in p[2:-2] if v in marked_pairs and v+1 in adj[v])
        cuts.append(b)
        stats['separation cuts'] += 1
    # Consecutive undisturbed marks supply a through path.
    clean = [b for b in sorted(marked_pairs) if b+1 in adj.get(b,())
             and b not in ends and b+1 not in ends and b not in cuts]
    z = next(b for b in clean if b+16 in clean and all(x+1 in adj.get(x,()) for x in range(b,b+17)))
    cuts += [z,z+16]
    cuts += [b for b in clean if b not in cuts][:6-ordinary_r-len(cuts)]
    for b in cuts:
        cut(adj,b,b+1)
    ends = {x for x in adj if len(adj[x])==1}
    pair = paths(adj,ends)
    assert all(pair[x] not in jumps for x in jumps)
    assert pair[z+1]==z+16
    assert len(ends)==14
    assert sum(x%2 for x in ends-set(jumps))==6
    assert ends-set(jumps)<=marked
    # Reverse the colours and layer direction, and retest the mirrored cover.
    flip = lambda x:(1-x)%n
    mirror = {flip(x):{flip(y) for y in vs} for x,vs in adj.items()}
    assert paths(mirror,{flip(x) for x in ends})=={flip(x):flip(y) for x,y in pair.items()}
    stats['covers including mirrors'] += 2


def last_step_test():
    adj = cycle(n,7)
    a = step(adj,6,709,True)
    for t in (273,1307,2509,3007,3553):
        eligible = {v for v,vs in adj.items() if v%2 and v not in marked and
                    all(len(adj.get((v+d)%n,()))==2 and
                        adj[(v+d)%n]=={(v+d-1)%n,(v+d+1)%n} for d in range(-3,4))}
        audit_last(adj,a,eligible)
        if t%16 in (1,15):
            t += 4
        a = step(adj,a,t)


if __name__ == '__main__':
    last_step_test()
    for _ in range(4):
        for two in (False,True):
            for retry in (-1,0,1):
                exercise('large',retry,two)
            for retry in (-1,0):
                exercise('padded',retry,two)
    print('Rotation and reversal checks:',dict(stats))
