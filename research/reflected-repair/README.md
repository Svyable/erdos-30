# Reflected Sidon repair: exact pair-sum criterion and quartet tariff

Status: written mathematical proof, Lean candidate pending exact-head CI. No claim to resolve Erdős 30 or improve its constant. Initial novelty search did not establish priority.

Use the usual strong Sidon condition: sums of two members (with repetition allowed) determine their unordered pair. Let A be a Sidon set of integers, t an integer, and assume t-a lies outside A and is individually insertable for every a in A. Choose reflected indices I and retained old indices J, both subsets of A. The actual repaired set is B=J ∪ (t-I).

**Theorem.** B is Sidon iff (1) |I ∩ J|≤1 and (2) no two new members (allow repetition) have a sum equal to the sum of two retained old members.

Proof: old-old sums and new-new sums are separately unique (reflection is a bijection). A collision involving just one reflected value would contradict individual insertability; a collision involving three reflected values reflects to exactly the preceding case. Two mixed sums t-i+p and t-j+q coincide iff p+j=q+i. Sidon in A makes either p=q,i=j (same unordered pair), or p=i,q=j (both equal t). The latter is excluded exactly by (1). The only remaining case is new-new versus old-old, excluded exactly by (2). Necessity follows from the corresponding actual collisions and disjointness.

**Sharp quartet corollary (written bridge).** Let A be four distinct old marks, t=ΣA/2 integral, all four mirrors individually insertable and disjoint. A sum of two distinct mirrors equals the sum of the complementary two old marks. Since old pair sums are unique, this is the only possible distinct-new/new versus old/old collision. Doubled new sums are already excluded by individual admissibility. Hence Feasible(I,J) is exactly the finite model in the Lean source: at most one shared index and no complementary pair retained when both opposite indices are inserted.

For k chosen new marks the maximum number of retained old marks equals 4,4,2,1,1 for k=0,1,2,3,4. For k=2 retain one in each of the two complementary pairs (four choices); for k≥3 retain any singleton (four choices). At k≤1 keep all four. Thus the exact minimum number of deletions is **0,0,2,3,3**. The lower bound holds for every larger A containing the quartet whenever the four mirrors are disjoint; attainability is asserted only for A equal to the quartet. Example A={0,1,7,12}, t=10, X={10,9,3,-2}; all individually safe.

Independent search: all 4,470 individually-safe even-sum quartets {0,b,c,d}, 0<b<c<d≤45, six two-mirror choices each, and four predicted optimal retained pairs per choice; no failure. The checker below verifies all 16 subsets of measured quartets, both lower and upper, against actual sum/difference Sidon, not just the index model.

Lean `repair_iff` is the general set criterion, and `quartet_exact_budget` is the finite index model. The geometric identification of the model with complementary pairs is written above; do not call the full quartet corollary kernel-verified until that adapter is also checked. Standard pair-sum uniqueness is classical; this exact repair mechanism is a candidate for reuse, not a novelty or priority claim.
