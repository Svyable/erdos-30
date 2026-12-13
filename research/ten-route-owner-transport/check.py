from itertools import combinations
from math import comb
from collections import Counter


def require(ok, msg):
    if not ok:
        raise AssertionError(msg)


def owner(A):
    pairs = [(b-a, (a,b)) for a in A for b in A if a != b]
    D = dict(pairs)
    return D if len(D) == len(pairs) else None


def occupancy(A, u):
    return [sum(t <= a <= t+u for a in A) for t in range(min(A)-u, max(A)+1)] if A else []


def moment(A,u,j):
    return sum(comb(n,j) for n in occupancy(A,u))


def check(A):
    D = owner(A)
    if D is None:
        return 0,0
    k = len(A)
    span = max(A)-min(A) if A else 0
    positive = sorted(d for d in D if d > 0)
    require(len(D) == k*(k-1),'signed entropy cardinality')
    require(len(positive) == comb(k,2),'positive cardinality')
    # 1: finite translate Gram, tested with a signed integer vector.
    shifts = range(5)
    v = [2,-3,1,0,4]
    gram = sum(v[i]*v[j]*(k if i == j else int(i-j in D)) for i in shifts for j in shifts)
    counts = Counter()
    for i in shifts:
        for a in A:
            counts[a+i] += v[i]
    require(gram == sum(x*x for x in counts.values()) >= 0,'Gram')
    # 3: modular quadratic constraints are exactly difference data.
    for q in range(1,7):
        n = Counter(a%q for a in A)
        require(sum(comb(t,2) for t in n.values()) == sum(d%q==0 for d in positive),'modular')
    # 4 and 5: gaps and mixed geometry.
    gaps = [b-a for a,b in zip(A,A[1:])]
    require(sorted(sum(gaps[i:j]) for i in range(len(gaps)) for j in range(i+1,len(gaps)+1)) == positive,'gaps')
    P = [(a+b,b-a) for a,b in combinations(A,2)]
    require(len(set(s for s,d in P)) == len(P),'sum projection')
    require(all((s-d)%2==0 and 2*min(A)+d<=s<=2*max(A)-d for s,d in P),'sum geometry')
    require(sum(d*d for s,d in P) == k*sum(a*a for a in A)-sum(A)**2,'moment')
    # 2,7: local transport, checked against actual two-sided owner relation.
    cases=0
    for h in positive:
        b,c = D[h]
        left = {b-a for a in A if a not in (b,c)}
        right = {a-c for a in A if a not in (b,c)}
        common = {d for d in D if d+h in D}
        src = {d for d in common if D[d][0] == D[d+h][0]}
        tgt = {d for d in common if D[d][1] == D[d+h][1]}
        require(src==left and tgt==right and not (src&tgt),'exact owners')
        for lo,hi in [(-span,span),(-4,4),(1,4),(-span,-1),(0,0)]:
            I = set(range(lo,hi+1))
            require(len(left&I)+len(right&I)<=len(common&I),'localized capacity')
            cases += 1
    # 8,9: third window moment and short-distance graph triangles.
    for u in range(span+1):
        require(moment(A,u,2)==sum(max(0,u+1-d) for d in positive),'second moment')
        require(moment(A,u,3)==sum(max(0,u+1-(c-a)) for a,b,c in combinations(A,3)),'third moment')
        # rank-weighted owner representation of the third moment
        rank = {a:i for i,a in enumerate(A)}
        require(moment(A,u,3)==sum(max(0,u+1-d)*(rank[D[d][1]]-rank[D[d][0]]-1) for d in positive),'rank moment')
        triangles=sum(c-a<=u for a,b,c in combinations(A,3))
        require(triangles==moment(A,u,3)-(moment(A,u-1,3) if u else 0),'graph triangle trace / window derivative')
    # 10: conditioned Sidon exclusion.
    for j in A:
        for d in range(1,span+1):
            require(sum(a+d in A for a in A)<=1,'conditioned exclusion')
    return 1,cases


def main():
    total=cases=0
    for mask in range(1<<12):
        A=tuple(i for i in range(12) if mask>>i&1)
        n,c=check(A); total+=n;cases+=c
    A=(0,1,4,10,12,17); B=(0,1,8,11,13,17)
    for S in (A,B):
        n,c=check(S); total+=n;cases+=c
    require(set(owner(A))==set(owner(B)), 'homometry')
    require(moment(A,4,2)==moment(B,4,2)==10,'same pair moment')
    require((moment(A,4,3),moment(B,4,3))==(1,0),'third moment separates')
    require(sum((a+b)*(b-a)**2 for a,b in combinations(A,2)) != sum((a+b)*(b-a)**2 for a,b in combinations(B,2)), 'mixed moment separates')
    require(owner((0,1,2)) is None,'non-Sidon rejection')
    # Tight capacity: A=(0,1,3), h=3; two images fill {-2,-1}.
    S=(0,1,3); D=owner(S); require({d for d in D if d+3 in D}=={-2,-1},'tight control')
    # Half non-Sidon triple, half empty: averaged lag constraints hold,
    # but the conditional inequality at j=0,d=1 fails (scaled by 2).
    S=(0,1,2); require(all(sum(a+d in S for a in S)<=2 for d in (1,2)),'relaxed average')
    require(sum(a+1 in S for a in S)>int(0 in S),'conditional falsifier')
    print('Sidon sets checked', total, 'localized owner windows', cases)
    print('homometric pair: width 4 pair moment 10 / 10; triple moment 1 / 0')
    print('mixed, graph, entropy, modular, gap, Gram, conditional and boundary controls pass')

if __name__=='__main__': main()
