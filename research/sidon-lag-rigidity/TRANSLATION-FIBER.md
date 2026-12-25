# Translation/glide saturation fibers (finite integer Sidon model)

Stacked on the already-certified signed lag split (#103) and reverse owner construction (#104), preserving their heads. This packet does not claim the asymptotic coefficient or original extremal theorem of Erdős #30.

## Exact mechanism

For a finite integer Sidon set A and distinct centers y,z, the positive common lag set is the union of two owner images: same signed displacement (translation) and opposite signed displacement (reflection followed by the required translation, called glide here). A translation has at most one ordered owner and a glide has at most two ordered orientations of one unordered owner. The union need not be disjoint. Common cardinality is at most three, with equality iff the two classes use four distinct old marks u,v,c,e satisfying
```
v-u = z-y
c+e = y+z
```
The exact shared signature is the set of three absolute displacements from u,c,e at y.

For a fixed positive step d with actual old owner (u,v), sorted complementary pairs c<e disjoint from u,v with c+e-d even are in bijection with all saturated centers, via y=(c+e-d)/2. The inverse is unique by Sidon pair-sum ownership. For globally unspent saturation, filter these pairs by the three induced lags not belonging to the complete old positive difference set. Both iffs and both cardinality equalities are proved. Thus the unspent fiber has size at most choose(|A|-2,2).

This cap is **sharp for every n=|A|-2**: construct A={0,2} plus n nonnegative multiples of four, inserting each new mark above twice the previous maximum. Sidon is preserved. At step two all complementary pair centers are odd, all old marks are even, and every induced lag is odd, so no induced lag is an old positive difference. Every complementary pair is admissible. These arguments are in TranslationFiber.lean and TranslationSharp.lean; the exact-head workflow is the certification gate.

Common translation shifts both centers and every old mark together; the signed difference stays fixed, the sum axis shifts by twice the translation, and the inverse center shifts once. The parity and owner tests, not a mere unsigned difference shadow, determine the saturated fiber.

## Actual packing consumer

If a pool P of prospective insertion points has pairwise unspent positive displacements and all its unspent lag sets lie in a finite pool U, the three-lag subsets are pairwise disjoint across insertion points:
```
sum_{y in P} choose(|unspentLags(A,y)|,3) <= choose(|U|,3).
```
The homogeneous form is |P| choose(k,3) <= choose(|U|,3). This does not assume P is a legal simultaneous insertion; only its pairwise old-difference compatibility and the stated lag-pool condition. Dropping compatibility makes even the inequality false: old Sidon A={0,3,4,11}, y=-2,z=5, unspent lag sets {2,5,6,13} and {2,5,6}, total 5 triples into a pool admitting only 4. Displacement 7 is spent.

## Controls and limits

- The classical doubled Bloom homometric examples used by #104 have identical old difference sets. At step 16 their raw fiber cardinalities are both six, but their unspent fibers have sizes 4 and 0. At step 32 the inequality reverses. This kills a difference-shadow-only cardinality prediction, not merely a point prediction.
- Old A={-1,2,3} with y=0,z=1 is a genuine overlap of translation and glide owner images; adding the cardinalities would overcount.
- Old A={0,1,4,10} with step 1 has a disjoint complementary pair but no valid integral parity center. Truncating the half-integral center gives raw overlap one, not three.
- Independent integer checker: 205 Sidon subsets of [0,12] containing zero, 141245 (A,d,y) cases, 540 raw maximal overlaps, 60 unspent maximal overlaps and 684 parity-rejected complementary pairs, all exact. A separate all-n construction control checks sizes n=0..20 and 1330 actual saturated unspent pairs. The same checker is run with normal and optimized Python; these are controls, not a proof.

No claim of first priority or an asymptotic Sidon bound. No merge or Palomar registration.
