"""Independent finite regressions for the seven-cycle label-list argument."""
from itertools import combinations, product


COLORS = frozenset(range(10))
BANDS = [COLORS.intersection((x - 1, x, x + 1)) for x in range(10)]
THREES = tuple(frozenset(t) for t in combinations(range(10), 3))
FOURS = tuple(frozenset(t) for t in combinations(range(10), 4))


def check_long_paths():
    """For 4,3,4 lists on e-d-c count distinct (e,c), not fillings."""
    center_triples = tuple(combinations(range(10), 3))
    checked = 0
    for left, right in product(FOURS, repeat=2):
        masks = []
        for d, band in enumerate(BANDS):
            bits = 0
            for e, c in product(left - band, right - band):
                if e != c:
                    bits |= 1 << (10 * e + c)
            masks.append(bits)
        for a, b, c in center_triples:
            pairs = masks[a] | masks[b] | masks[c]
            assert pairs and pairs & (pairs - 1), (left, right, a, b, c)
            checked += 1
    assert checked == 5_292_000
    return checked


def check_short_paths():
    """Relax outside constraints; each pair of short lists has at most one bad endpoint pair."""
    bad = {}
    blocked = 0
    checked = 0
    for xlist, ylist in product(THREES + FOURS, repeat=2):
        # xlist and ylist are what remains after excluding e and c respectively.
        legal = [(x, y) for x, y in product(xlist, ylist) if abs(x - y) >= 2]
        assert legal, (xlist, ylist)
        checked += 1
        # A four-label side list can be entirely forbidden only when it is
        # exactly the band around its adjacent short label plus the other one.
        left = [BANDS[x] | {y} for x, y in legal]
        right = [BANDS[y] | {x} for x, y in legal]
        assert len(set(left)) != 1 or len(left[0]) < 4
        assert len(set(right)) != 1 or len(right[0]) < 4
        for f, g in product(set(left), set(right)):
            if len(f) != 4 or len(g) != 4:
                continue
            if not all(l == f or r == g for l, r in zip(left, right)):
                continue
            assert len(xlist) == 3 and len(ylist) == 3, (xlist, ylist, f, g)
            blocked += 1
            for e, c in product(COLORS - xlist, COLORS - ylist):
                if e == c or BANDS[e] & f or BANDS[c] & g:
                    continue
                tables = (xlist | {e}, ylist | {c})
                pair = (e, c)
                assert bad.setdefault(tables, pair) == pair, (tables, bad[tables], pair)
    assert (checked, blocked, len(bad)) == (108_900, 38, 408)
    return checked


if __name__ == "__main__":
    print("Long-path list triples checked:", check_long_paths())
    print("Short-path residual list pairs checked:", check_short_paths())
