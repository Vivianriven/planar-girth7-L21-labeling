from itertools import combinations, product
from collections import defaultdict
P=set(range(10)); N={i:P&{i-1,i,i+1} for i in P}; four=[frozenset(s) for s in combinations(sorted(P),4)]
# Exact fixed 4-lists A,B. For each possible long endpoints e,c, compute
# X=A\{e}, Y=B\{c}; every blocking F/G must equal one of the candidate 4-block sets.
max_bad=0; bad_keys=0; total_test=0; example=None
for A,B in product(four,repeat=2):
    bad=set()
    for e,c in product(P,repeat=2):
        if e==c: continue
        X=set(A)-{e}; Y=set(B)-{c}
        legal=[(x,y) for x in X for y in Y if abs(x-y)>=2]
        if not legal: continue
        left={frozenset(N[x]|{y}) for x,y in legal if len(N[x]|{y})==4 and not (N[e] & (N[x]|{y}))}
        right={frozenset(N[y]|{x}) for x,y in legal if len(N[y]|{x})==4 and not (N[c] & (N[y]|{x}))}
        # Actual F must be disjoint N[e], G disjoint N[c]. A bad pair exists iff
        # some F and G block every legal pair.
        for F,G in product(left,right):
            if all(f==F or g==G for x,y in legal
                   for f,g in [(frozenset(N[x]|{y}),frozenset(N[y]|{x}))]):
                bad.add((e,c)); break
    total_test+=1
    if len(bad)>max_bad:
        max_bad=len(bad); example=(A,B,bad)
    if bad: bad_keys+=1
print('fixed (A,B) pairs',total_test,'bad-key count',bad_keys,'maximum bad (e,c) pairs',max_bad)
print('example',example)
