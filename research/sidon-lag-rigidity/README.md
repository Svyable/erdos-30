# Signed lag rigidity and quartet pair recovery

**CI status controls the theorem label.** The initial scalar spine is certified at
`3172507520f2c00a14a6a5b9788eed6ca03ab522` (run 51605780380).
Extensions in this folder must pass their own exact-head warning-fatal build,
independent kernel replay, and named standard-axiom audit.

This package uses arbitrary finite integer Sidon sets, with Sidon stated as
uniqueness of unordered pair sums including diagonal pairs. At every occurrence,
each lag is positive and represented by a signed displacement. No assumption
about the lag being globally unspent is required: the result in particular
applies to the stricter unspent-lag reading. There is no bounded search premise.

1. At two distinct occurrences, same-sign pairs share the same nonzero
   difference and hence there is at most one. Opposite-sign pairs share the
   same unordered sum and hence there are at most two; if there are two they
   swap their endpoints. Three distinct lags therefore force exactly 1+2.
2. These pairs recover four distinct marks with half-sum t and both occurrences
   are mirrors t-d of a mark d. Pair recovery is exact: p+q and |p-q| identify
   the two disjoint positive-difference owners and therefore the quartet.
3. The center and full signed lag signature follow, all other occurrences
   lie in the same mirror quartet, and any shared two-lag subset determines
   the whole quartet triple.
4. Finset adapter: `finset_rigidity` and `hpair` state the finite-set
   conclusions directly in terms of `RealizesFin`, `LagTripleAt`, and
   `QuartetTriple`. These are the local adapter definitions, not imports of
   Muse's private packet. A separate vocabulary adapter is needed if its
   definitions differ.

Independent controls: {0,3,4,11} has lag triple {2,5,6} at exactly
{-2,5,6,9}. Without Sidon, {0,1,2} realizes three positive lags at two points
but has no 4-mark quartet. Also {0,1,2,5,7} has two quartet triples {1,2,3}
and {2,3,4} sharing {2,3}. The exact checker runs both ordinary and optimized
Python, with non-assert failure guards.

Related to the classical Sidon distinct-difference / unordered-sum property
and Svyable's reflected-quartet research, but no priority or improved asymptotic
coefficient claim. No upstream or registry action.
