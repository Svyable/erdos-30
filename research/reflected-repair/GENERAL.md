# Arbitrary-cardinality reflection repairs (new written theorem; Lean upper candidate)

Assume A is an integer Sidon set with global individual safety for the reflection t-a: mirrors disjoint from A, and each mirror individually insertable. For any k≥1 designated mirrors, the sharp universal deletion cost is

    k-1 + binom(k,2).

For k=0 the cost is 0. This result is different from the sharp four-old-mark tariff in the companion README. No asymptotic coefficient or priority claim.

## Upper book proof
Keep at most one original index corresponding to a chosen mirror. Each pair of distinct new marks may have at most one old-pair representation, by Sidon uniqueness. If so delete one of its old marks. Doubled-new sums cannot match any retained old sum, by individual insertability. This deletes at most k−1 plus the number of unordered distinct pairs, and the general repair criterion proves the final union Sidon.

## Sharp examples for all k, simultaneously on all subsets
In a free abelian group with independent x_i (1≤i≤K) and u_ij (i<j), use v_ij=−x_i−x_j−u_ij. Old set consists of x_i, u_ij, v_ij; its cardinality is K². Every nontrivial coefficient relation of length≤4, counting repeated occurrences, is (up to overall sign) x_i+x_j+u_ij+v_ij=0: each private coordinate forces coefficients on u,v equal. Two nonzero private pairs exhaust the length budget and cannot cancel x-coordinates for different edges; a single active private pair must be accompanied by its two x's. Zero active private pairs give independent x-coordinates. Thus all 2+2 sum collisions are trivial, no two old marks are opposites, and adding the negative of any single old mark preserves Sidon: one occurrence leads to a 3+1 relation, two occurrences on one side would give a repeated-index four-positive relation, and one occurrence on each side cancels trivially.

Embed each independent coordinate as successive powers of 5: coefficients of absolute value ≤4 cannot cancel the highest nonzero digit. This preserves all short relations and the exact geometry. Translating the whole set, if desired, makes integers positive and just changes the reflection center. No restriction on interval size is claimed.

For the mirrors −x_i of any chosen k labels, at least k−1 corresponding old x_i must disappear (the mixed sums 0 otherwise repeat). Each distinct selected pair forces a deletion from its own disjoint private pair {u_ij,v_ij} since their sum equals (−x_i)+(−x_j). Costs add exactly k−1+binom(k,2), so the repaired set with this many deletions exists by the upper theorem. The bound is sharp for every k. K=4 yields 16 old marks and tariff 0,0,2,5,9.

## Verification scope
The general upper theorem is a Lean candidate using the previously green exact repair equivalence. The free-coordinate construction and short-relation proof are written, with independent exact integer controls. K=1..8 and all 510 chosen subsets, plus exhaustive all 16 chosen masks x 65,536 retained-old masks for K=4; 1,048,576 exact subset tests. Do not call the sharp lower bound Lean-verified before a separate witness lift proof.
