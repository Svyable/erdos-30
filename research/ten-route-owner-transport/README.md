# Ten-route Sidon attack — December 13, 2026

Scope: beat the coefficient 2 sqrt(2)/3 by a fixed absolute positive amount, uniformly over actual integer Sidon sets. This is not a resolution of Erdős #30, even if achieved. Base 84696efc42cd905cfb5103b13ce218b486c0d199. Prior art: Umaru, registered Dec 5, https://github.com/hhmm-umr/finite-sidon-upper-bound/tree/d0fed5eb17a0426516170aabfd993b93ab1614cd ; COT https://arxiv.org/abs/2610.36207 ; Fang https://hexagonmath.org/2612.01079v1 . Do not infer that any smoothing barrier optimality remark has been machine verified. This file is an independently derived supporting attack; no priority/novelty assertion.

## Results and tests

* [Lean-local] SignedUnique follows from ordinary unordered-sum Sidon (including repeated marks). For h=c-b nonzero with b,c in A, let D=(A-A) without zero. Each a outside {b,c} supplies b-a and a-c in D intersect (D-h). The first family is injective, the second injective, and their images disjoint by signed difference uniqueness. For any finite I, the two populations restricted to I sum to at most |I intersect D intersect (D-h)|. Exact equality example A={0,1,3}, h=3, I={-2,-1}. Global bound |D intersect (D-h)| >= 2(k-2). The Lean theorem localized_transport proves the more general subset-count formulation. SumUnique adapter bridges to standard mathematical Sidon. No ambient interval assumption needed.
* [Lean-local] If every nonzero lag between distinct shift indices is occupied, its translate Gram matrix is (k-1)Id+J. Its quadratic form is (k-1) sum v_i^2+(sum v_i)^2 >= 0 for k>=1. Consequently short-band PSD tests alone cannot reject the all-lags-occupied relaxation (not a claim about full global Fourier feasibility).
* [Exact computation, written identities] Homometric A={0,1,4,10,12,17}, B={0,1,8,11,13,17}; both actual Sidon. All pair difference statistics identical. Inclusive sliding-window occupancy X_t at width 4 has sum choose(X_t,2)=10 for both, but sum choose(X_t,3)=1 vs 0. Homometric witness already used in repo's joint2-hole-frontier; new use here is the third-moment/graph separator, no novelty claimed. Mixed moment sum (a+b)(b-a)^2 also distinguishes them.
* [Exact computation, written] A law choosing {0,1,2} or empty with probability 1/2 each satisfies every averaged positive-lag capacity E[r_d]<=1, yet E[x_0 r_1]=1 > E[x_0]=1/2. Conditional polynomial inequalities eliminate this averaged relaxation. This is not a feasible Sidon law.
* Python check.py and python -O check.py replay: 465 genuine Sidon instances (all 463 Sidon subsets of 0..11 plus the two controls), 9230 localized owner windows, all checks pass. Non-Sidon and tight controls. These are exact finite computations, not asymptotic evidence.
* Local Lean v4.35.0-rc2, pinned compatible Mathlib cache, warningAsError exit 0 after fixing two unnecessary sequence-focus lints; localized_transport, full_band_quadratic, signedUnique_of_sumUnique each reported only propext, Classical.choice, Quot.sound. GitHub exact-head CI is a separate gate.

## Ten routes: attack outcomes, not ten conjectures silently assumed

1. Fourier: full-band Gram positivity no-go above. Global PSD still open; local positivity does not force a short-lag hole.
2. Triangles: for h occupied, same-source pairs d,d+h are exactly b-a, same-target pairs exactly a-c. Both disjoint. Preserve actual owners; an arbitrary additive triple in D is not a geometric triangle.
3. Modular variance: sum choose(n_r,2)=#{d>0 in D:q divides d}. Thus all quadratic residue population energies are functions of D; homometry is a precise limitation, not a disproof of stronger mixed modular constraints.
4. Gap packing: interval sums recover exactly D, but rank difference of the owner of d is extra information. Need rank-sensitive, not merely interval-sum histogram, control.
5. Mixed moments: sum d^2=k sum a^2-(sum a)^2 is difference-only, mixed sum s*d^2 is not (exact separator).
6. Entropy: signed difference entropy log(k(k-1)) is automatic by injectivity for k>=2. Entropy without nontrivial conditional geometry cannot improve the cardinality bound.
7. Transport: localized_transport proved; both endpoint images consume a common lag-intersection capacity. Do not double count capacity across different h.
8. Higher moments: sum choose(X_t,3)=sum_{d>0 in D} (u+1-d)_+ r(d), where r(d) is the number of marks strictly inside the unique owner pair. First differences in u equal short-distance graph triangle counts. Exact tests above. No uniform lower bound on defect proved.
9. Graph: triangle trace is not determined by the difference set; width 4 witness. Degree and nested interval structure must be retained in any useful spectral certificate.
10. Polynomial exclusion: x_j*r_d<=x_j rejects the explicit averaged-law witness; seek a scaled certificate rather than isolated finite SDP bounds.

## Precise next flip and scaling

Use Umaru's notation M~sqrt(2) N^(3/4), T=N-1+M; k~sqrt(N). His exact inner product is k M; the upper energy budget is M^2+(4/3)(k-1)M+1/3. To improve the coefficient, sufficient to prove a uniform c>0 loss of order k M in the sum of the missing-difference energy and the Cauchy-Schwarz residual, under near-ceiling k. Strict positivity at each finite N is not enough. This bridge must preserve same A, same M, same normalization.

For u comparable to M, the third moment involves interior-owner ranks. A direct bound r(d)<=O(sqrt(d)) by the elementary Sidon pair count yields at best O(u^(5/2)) on the third window moment, versus the natural uniform-occupancy scale N*(u*k/N)^3 = Theta(N^(7/4)); at u~N^(3/4) the direct upper bound is O(N^(15/8)), too weak. Thus the rank-sensitive bound must couple ranks with the same boundary/interior geometry rather than use diameter alone. Localized transport on a full short band has slack, so do not claim it alone provides this uniform loss.

Next theorem: an explicit quantitative incompatibility between the rank-weighted third-moment profile and the renewal equality profile plus short-lag saturation, or a concrete realizable/fractional counterexample that retires the proposed constraint. Any polynomial dual certificate must be verified at the above scale and on the actual Sidon domain. Fang's analytic adapter and inverse completeness are not discharged here. No coefficient improvement, no Palomar/FC submission.

Replay: lake env lean -DwarningAsError=true research/ten-route-owner-transport/OwnerTransport.lean; python3 research/ten-route-owner-transport/check.py; python3 -O research/ten-route-owner-transport/check.py.
