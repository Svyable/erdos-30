from itertools import product

count = 0
for xs in product(range(4), repeat=7):
    p, e, h = sum(xs), sum(x*x for x in xs), sum(x > 0 for x in xs)
    assert p*p <= h*e
    for k in range(-1, 8):
        assert (2*k+1)*p - e <= k*(k+1)*h
        count += 1
xs = [1]*80 + [2]*10
assert (sum(xs), sum(x*x for x in xs), len(xs)) == (100, 120, 90)
assert 100**2 <= 84*120 and 3*100 - 120 == 2*90
print(f"{count} exact checks, including a strict integer-capacity gain")
