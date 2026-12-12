import itertools
# reflected pairs at centre x are disjoint; falsifier: different centres share
for x in range(-5,20):
    pairs=[(a,2*x-a) for a in range(-20,40) if a<2*x-a]
    seen=[v for p in pairs for v in p]
    assert len(seen)==len(set(seen)), x
assert 1+9==2*5 and 1+11==2*6 and 9!=11  # falsifier control
print("reflected-pairs check OK")
