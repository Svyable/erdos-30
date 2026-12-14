# Sidon batch insertion: codegree-two arithmetic core

Let `A` and `B` be disjoint, and suppose every one- or two-element insertion from `B` into `A` preserves uniqueness of unordered pair sums, including doubles. If `B` is itself Sidon, a batch subset fails precisely when it contains distinct `x,y,z` satisfying `x+y=a+z` for some old point `a`.

The Lean core proves that fixing two of the three newcomers leaves at most two possible third points. The fixed pair can occupy both positive slots in at most one collision, or opposite slots in at most one collision (the reverse orientation is also excluded). The proof does not assume that `B` is Sidon, because it only handles collisions of the displayed form.

Written consequence only: the resulting 3-uniform conflict hypergraph has maximum pair codegree two, so Kostochka–Mubayi–Verstraëte, [On independent sets in hypergraphs, Thm. 1](https://arxiv.org/abs/1106.3098), gives a zero-deletion sub-batch of size Ω(√(k log k)) from k pairwise-compatible newcomers. The hypergraph equivalence and independence bound are not formalized here. No bound on h(N) or priority claim.

Replay: `lake env lean -DwarningAsError=true research/batch-codegree/SidonBatch.lean`. The file prints four transitive axiom lists. Local compatibility replay used Lean 4.33.1; dedicated CI uses repository-pinned Lean.
