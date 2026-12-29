from itertools import combinations, product
from collections import Counter, defaultdict

P = set(range(10))
N = {i: P & {i - 1, i, i + 1} for i in P}


def K(k):
    return list(map(frozenset, combinations(sorted(P), k)))


four = K(4)
three = K(3)
small = three + four

# Long path e-d-c: every 4,4,3 table choice has >=2 distinct endpoint pairs.
long = 0
min_pairs = 99
for E, C in product(four, repeat=2):
    H = {
        d: {(e, c) for e in E - N[d] for c in C - N[d] - {e}}
        for d in range(10)
    }
    for D in three:
        pairs = set().union(*(H[d] for d in D))
        assert len(pairs) >= 2, (E, C, D, pairs)
        min_pairs = min(min_pairs, len(pairs))
        long += 1
assert long == 210 * 210 * 120

# For each short pair X,Y, identify all F,G lists that block every
# legal pair (x,y), then count endpoint (e,c) table collisions under a
# relaxation of all other real constraints.
count = Counter()
bad = defaultdict(set)
blocked_patterns = set()
records = 0
short_pairs = 0
no_legal_short_pair = 0
left_alone_covers = 0
right_alone_covers = 0
for X, Y in product(small, repeat=2):
    legal = [(x, y) for x in X for y in Y if abs(x - y) >= 2]
    short_pairs += 1
    if not legal:
        no_legal_short_pair += 1
        continue

    left_blocks = {frozenset(N[x] | {y}) for x, y in legal
                   if len(N[x] | {y}) == 4}
    right_blocks = {frozenset(N[y] | {x}) for x, y in legal
                    if len(N[y] | {x}) == 4}

    if any(all(frozenset(N[x] | {y}) == F for x, y in legal)
           for F in left_blocks):
        left_alone_covers += 1
    if any(all(frozenset(N[y] | {x}) == G for x, y in legal)
           for G in right_blocks):
        right_alone_covers += 1

    # Iterate over the exact pairs of candidate boundary blocking sets. This
    # also handles an empty set of pairs that must be killed by one side.
    for F in {None} | left_blocks:
        for G in {None} | right_blocks:
            if all(
                (F is not None and frozenset(N[x] | {y}) == F)
                or (G is not None and frozenset(N[y] | {x}) == G)
                for x, y in legal
            ):
                assert F is not None and G is not None
                assert len(F) == len(G) == 4
                assert len(X) == len(Y) == 3
                count[len(legal)] += 1
                blocked_patterns.add((frozenset(X), frozenset(Y), F, G))

                # Relax real constraints but retain the necessary conditions
                # on fixed end colors and boundary lists. Every actual bad
                # long-path pair is represented in this superset.
                for e in P - X:
                    for c in P - Y - {e}:
                        if N[e] & F or N[c] & G:
                            continue
                        records += 1
                        bad[(frozenset(set(X) | {e}),
                             frozenset(set(Y) | {c}))].add((e, c))

assert sum(count.values()) == 38
assert dict(count) == {2: 14, 3: 24}
expected_patterns = set()
for i in range(10):
    X = frozenset({i, i + 1, i + 2} & P)
    if len(X) != 3:
        continue
    for F in (frozenset({i - 1, i, i + 1, i + 2} & P),
              frozenset({i, i + 1, i + 2, i + 3} & P)):
        if len(F) == 4:
            expected_patterns.add((X, X, F, F))

def add_type_ii(i):
    X = frozenset((i, i + 1, i + 2))
    Y = frozenset((i, i + 1, i + 3))
    F = frozenset((i, i + 1, i + 2, i + 3))
    G = frozenset((i, i + 2, i + 3, i + 4))
    expected_patterns.add((X, Y, F, G))
    expected_patterns.add((Y, X, G, F))
    reflect = lambda S: frozenset(9 - x for x in S)
    expected_patterns.add((reflect(X), reflect(Y), reflect(F), reflect(G)))
    expected_patterns.add((reflect(Y), reflect(X), reflect(G), reflect(F)))

for i in range(6):
    add_type_ii(i)
assert blocked_patterns == expected_patterns
assert records == 456
assert len(bad) == 408
assert all(len(pairs) <= 1 for pairs in bad.values())
assert no_legal_short_pair == 0
assert left_alone_covers == right_alone_covers == 0
print("long tables:", long, "minimum endpoint pairs:", min_pairs)
print("short table pairs:", short_pairs, "blocked patterns:", dict(count))
print("relaxed endpoint records:", records, "distinct table pairs:", len(bad), "max bad pairs/table pair:", max(map(len, bad.values())))
print("no-legal-short-pair tables:", no_legal_short_pair,
      "single-side full blockers:", left_alone_covers, right_alone_covers)
