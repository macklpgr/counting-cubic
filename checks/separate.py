"""Test the preliminary move and its weighted inverse in Section 12.
Allow every arc between distinct indices, ignoring the graph constraints.
The subsequent augmentation is checked separately in exchange_check.py.
"""
from itertools import permutations
from collections import Counter


def check(n):
    left = range(n)
    trials = 0
    for a in left:
        directs, moves = Counter(), Counter()
        for old in permutations(left, a):
            for b in left:
                if b in old:
                    continue
                reserve = tuple(x for x in left if x not in old and x != b)
                paired = old + (b,) + reserve
                for q in left:
                    if q == a:
                        continue
                    trials += 1
                    mid = list(old) + [paired[q]]
                    if q > a:
                        assert tuple(mid[:-1]) == old
                        assert b not in mid
                        assert paired.index(mid[a]) == q
                        directs[tuple(mid)] += 1
                    else:
                        mid[q] = None
                        assert b not in mid and len(set(mid)) == a + 1
                        restored = mid[:-1]
                        restored[q] = mid[a]
                        assert tuple(restored) == old
                        moves[tuple(mid), b, q] += 1
        assert max(directs.values(), default=0) <= n
        assert max(moves.values(), default=0) <= 1
    return trials


if __name__ == '__main__':
    print('Preliminary moves and inversions through J = 7:', sum(map(check, range(2, 8))))
