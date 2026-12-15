# Private-witness circuits and weighted repair of Sidon owner maps

Unconditional finite Lean statements. No new bound on h(N), no uniform
Joint-2 gap, no solution of #30, no historical priority claim.
Parent main 0a4075a5d7a265186bdb8613768003dd4990fc97.
The earlier written four-owner completeness and sharp example in
research/joint2-owner-coupling/README.md are the donor. They are not
claimed as a new mathematical result. The private-mark refinement and
exact weighted repair interface here extend that written program.

Let E be a mandatory set of integer marks and P_i finite owner blocks.
For a family J define A(J)=E union union_{i in J} P_i. A collision witness
is x+y=z+t with different unordered pairs, including the three-mark AP
case. The exact sum-Sidon formulation is equivalent to absence of such
witnesses (sidon_iff_sums). A circuit is an inclusion-minimal bad J.

For any finite mark set M contained in A(J), cover_small chooses a subset
K of J of size at most |M minus E| with M contained in A(K).
Consequently every collision witness W of a circuit obeys
    |J| <= |marks(W) minus E| <= 4.
For every owner i in a minimal circuit and EVERY collision witness,
at least one witness mark is outside E, belongs to P_i and belongs to
no P_j with j != i in J. Otherwise deletion of i leaves that witness.
At rank four the private-mark injection exhausts the entire witness:
all four marks are distinct, outside E, each owned by exactly one of
the four labels in J. This rules out rank-four collisions using a base
mark or a three-term AP. "Circuit" is minimal forbidden hyperedge;
no matroid circuit-exchange axiom is claimed.

For a fixed candidate map J, enumerate its minimal bad subsets C(J).
Deleting D yields a Sidon union iff D intersects every C in C(J).
The empty circuit is permitted if E itself is non-Sidon; then no repair
is possible, as it should be. For any disjoint family F of these circuits,
with nonnegative integer weights w(i) and prices p(C)<=w(i) for all i in C,
    sum_{C in F} p(C) <= sum_{i in J intersect D} w(i)
for every successful deletion D. The proof chooses one deleted owner
per circuit and injects these into J intersect D. The price is a
certificate and need not be the true minimum deletion cost.
This is an exact hitting-set reduction for FIXED owner positions.
It is not a uniform bound over alternative owner choices, not a proof
that such a packing exists at positive asymptotic density, and not
a new maximum-weight matching theorem. Distinct lag occupancy and
near-extremal profile requirements are separate constraints.

The written donor's sharp example has four distinct-lag pairs
{0,100}, {1,1000}, {10,10000}, {11,100000}. Every proper subfamily is
Sidon, but 0+11=1+10. Lean now checks the full rank-four circuit using
bounded finite quantification and kernel decide, with no native evaluation
bypass. This falsifies all rank-three-only compatibility tests.

Next flip: on the actual forced Joint-1 profile, price circuits that
remain unavoidable under every legal owner translation, or find a
profile-matched assignment avoiding them. The new private-witness
condition narrows the rank-four search to transversal witnesses, and
the weighted packing bound prevents double-counting deletions. It does
not close the uniform demand-versus-capacity gap.

Isolated research build: Lean 4.36.0, Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Main's older toolchain unchanged.
No classical port imported. Verify with
ERDOS30_MATHLIB=/path/to/pinned/mathlib bash research/private-witness-circuits/check.sh.

