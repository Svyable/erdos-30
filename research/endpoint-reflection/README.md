# Endpoint reflection energy: an exact middle-fill constraint

## Spec and ownership

Canonical AGENTS.md main blob 45b838c2db91db075136deffb4e611bf683f4241 read.
Base 6a269d88f4e871840e68c346b33e1e5f8d3b56cd; Challenge.lean blob dd7bb4c364293124f44a67499aa939a243679dc3 and Erdos30.lean blob 4ef6d0b35450883aae6352dc6c2c62b5c5f6150b.
The pinned campaign target is one fixed epsilon>0 and N0 such that every
integer Sidon A in [1,N], N>=N0, satisfies
|A| <= sqrt(N) + (2 sqrt(2)/3 - epsilon) N^(1/4).
This is a coefficient improvement, not full resolution of the main
Erdos 30 asymptotic question. No upstream submission.

Backwards skeleton: uniform coefficient improvement <- inverse completeness
plus a uniform D-gap <- obstruction to every near-ceiling profile
<- exact constraints on joint endpoint/middle realizability. This branch
attacks the last node via a three-block reflection-energy identity.
It does not duplicate PR 10's four-point collision involution or PR 9's
endpoint difference owner test. The profile D and inverse-completeness
adapter remain open. No Fang theorem is imported.

## Exact theorem (written proof)

Let L,M,R be nonempty finite subsets of a genuine integer Sidon set A,
ordered L<M<R (each element of one block precedes every element of the next).
Let P=|L||M||R|. For x in Z let f(x) count (l,m,r) with x=l+r-m.
Let D_B={b-b': b,b' in B, b != b'} be the signed nonzero difference set.
Define Q=#{(u,v) in D_L x D_R: u+v in D_M}.

1. Every x with f(x)>0 lies outside A. Otherwise l+r=m+x is a
   nontrivial sum collision since l<m<r, including the possibility x=m.
2. Distinct triples with equal reflection change all three coordinates:
   if l is unchanged, uniqueness of nonzero signed differences r-m
   recovers r and m; similarly for r. If m is unchanged, uniqueness
   of unordered sums l+r and the ordering recover l,r.
3. An ordered pair of unequal colliding triples maps to the signature
   (u,v)=(l-l',r-r'), with u+v=m-m'. All three differences are nonzero.
   Sidon uniqueness of signed owners gives injectivity. Conversely each
   signature counted by Q has its three unique owners in the specified
   blocks, which produce the ordered collision. This is a bijection.
   Thus sum_x f(x)^2=P+Q, with the diagonal P counted exactly.
   Also Q <= min(|D_L||D_R|,|D_L||D_M|,|D_R||D_M|), since any two
   of u,v,u+v determine the third. No independence assumption.
4. If all reflections lie in a finite integer interval J, its available
   positions number V=|J minus A|. Cauchy-Schwarz on that finite set
   gives P^2 <= V(P+Q).
   In particular take J=[min L+min R-max M, max L+max R-min M].
   Equivalently, for P>0,
       |A intersect J| <= |J| - P^2/(P+Q).
   For empty blocks the multiplied inequality is trivially true.
   The proof works for any finite containing set J, not only an interval.

The new bridge is that the collision energy of reflected triples is
controlled exactly by an additive incidence of three disjoint signed-gap
owner sets, rather than by an independent-density model. The capacity
inequality couples actual endpoint and middle occupancy to these gaps.
It is not merely an averaged difference cap. To use it asymptotically,
one needs a bound on Q and a lower bound on P at the correct scales, both
uniform over the inverse-complete near-ceiling profile class. Neither is
established. No claim that the resulting constraint is independent of
all existing full cover-zero constraints.

## Adversarial replay

python3 research/endpoint-reflection/replay.py

Executed locally: 2036 Sidon-set occurrences (ambient lengths 1..13),
3102 nonempty contiguous three-block partitions, with exact signature
bijection, energy, cardinality and capacity checks. All those small cases
had Q=0, so a larger genuine control was included:
A={0,1,100,103,1000,1002}, L={0,1}, M={100,103}, R={1000,1002};
P=8, Q=2, 7 distinct forbidden points. This prevents silently
assuming collision-free reflection.

PR 9 control {8,11,16,23,26,32,42,45,54} at cutoffs 19 and 38 has
forbidden hits 26,32,42. PR 8/10 control {4,10,19,22,23,26,43,51,53}
has no hit at those cutoffs; using L={4,10,19}, M={22,23},
R={26,43,51,53} produces hits 22,23. A single fixed split is insufficient.
These are non-Sidon controls from our repository, not extremal profiles.
The full cover-zero predicate has not been tested.

## Certification and next target

EndpointReflection.lean uses the existing IsSidon definition, proves
the signed-owner, forbidden reflection, coordinate-change, signature
equation, injectivity, exact-image, and finite collision cardinality
interfaces (candidate proof source). It does not yet formalize the
summed energy or Cauchy-Schwarz capacity inequality. The counting proof
above is written mathematics. Lean/lake not installed in the local
execution environment; pinned CI is required before any kernel claim.
No admissions introduced.

Next: formalize the finite energy via the bijection, then derive a
localized capacity inequality using intervals or multiple cutoffs
that survives normalization at the actual boundary-profile scale.
Do not substitute the global capacity bound for a uniform D-gap.
The missing adapter must carry the exact signed-gap owner information
into inverse completeness, rather than assuming it survives weak limits.
