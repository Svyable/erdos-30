# Front 1 — Erdős #30 uniform ε / ML-OWN=JCO gate: wrap-ownership attack

**Verdict: no uniform ε, no δ, no coefficient improvement claimed.**
New exact content: a container-free necessary condition for any
D-gap falsifier (wrap-present density → 1 at atom scale, and at every
fixed profile scale τ), proved written + finite core Lean-checked
(`WrapOwnership.lean`, see §6 for certification status), plus a kill
of the wrap route as a *standalone* argument (present horn is not
contradictory by slot counting when cluster width s ≫ √N), plus
exact falsification data. ML/OWN remains the single open gate;
JCO = scalar ML under 𝒫 (Front D), not two routes.

Labels: [proved-written], [Lean], [exact-computation], [input],
[open], [killed]. Referee corrections carried: C* is limsup-only;
2√2/3 source chain = CHO 0.98183 last refereed, Hou–Zhao arXiv,
Umaru Palomar Lean-verified not peer-reviewed; quadrant = additive
identity, both summands ≥ 0, no max-share condition.

## 1. Beginners-backwards skeleton (assume solved, read off missing lemmas)

Target: ∃ε>0, ∀ large N, Sidon A⊆[1,N] ⇒ |A| ≤ √N+(2√2/3−ε)N^{1/4}.
Backwards: saturation c_N→2√2/3 forces, via boxcar identity
c_N = 1 − d_N − v_N + o(1) [input b87f092], V-LSC liminf v_N ≥
budget=1−2√2/3 [input, renewal tightness exact], and inverse
completeness (saturating ⇒ profile class 𝒫) [input written]:
d_N→0, v_N→budget jointly on one family. So the whole theorem is
corner exclusion in the (d, v−budget) quadrant: ML/OWN =
liminf d_N ≥ δ>0 in 𝒫 [open]. Everything else is pinned; the
missing lemma is exactly one quantitative joint-ownership deficit
at √N scale. Model-B certificate route (9ab<8) is the same gate
priced differently [input PR#16 implication written; best exact
9ab−8=+4.38e-5, candidate-only losses, dual obstructions are tests
not class evidence].

## 2. New constraint: wrap ownership [proved-written]

Setup: A⊆[0,N) Sidon, L = first w points, R = last w points,
w=(1/√2+o(1))N^{1/4} (atom mass in 𝒫), L⊆[0,s_L], R⊆[N−1−s_R,N−1],
s=max(s_L,s_R)=o(N^{3/4}) in 𝒫. Wrap set
W = {l+N−r : l∈L, r∈R} (complements of cross-cluster differences).

**Lemma W1.** |W| = w², and W ⊆ [1, s_L+s_R+1].
*Proof.* l+N−r = l'+N−r' ⇒ l−r = l'−r'; Sidon difference form gives
(l,r)=(l',r') or (l,r)=(r',l'), the latter impossible since L∩R=∅
(for w<k/2). Range: 1≤N−r≤s_R+1, 0≤l≤s_L. ∎ [Lean: card_wrapSet]

**Lemma W2 (dichotomy).** With Δ = positive differences of A,
H=⌊N^{3/4}⌋, boxcar d_N = N^{1/4}Σ_{d<H, d∉Δ}(1−d/H)/H:
each missing wrap value contributes ≥N^{1/4}(1−(s_L+s_R+1)/H)/H,
so d_N ≥ (|W∖Δ|/w²)·(w²/√N)·(1−o(1)) in 𝒫, since
s=o(N^{3/4}), w²/√N→1/2. Hence in 𝒫:
  liminf d_N ≥ (1/2)·liminf |W∖Δ|/w².
So **any D-gap falsifier in 𝒫 has wrap-present density
|W∩Δ|/w² → 1**: almost every wrap value is owned by a short pair.
[Lean: wrap_dichotomy + missing_weight_ge are the finite core;
asymptotic assembly written-only.]

**Lemma W3 (all scales).** Same with L_τ,R_τ = points within
τM*_N of each end, M*=⌊√2N^{3/4}⌋: |L_τ|,|R_τ|=(U(τ)/√2+o(1))N^{1/4}
in 𝒫, |W_τ|=(U(τ)²/2+o(1))√N, W_τ⊆[1,2τ√2N^{3/4}+1]. For τ<1/(2√2)
weights (1−u/H) are ≥1−2√2τ>0 on W_τ, so falsifier needs
wrap-present density →1 at every such fixed τ simultaneously.
Nested: W_τ increasing in τ. [proved-written from W1/W2 + (P1)]

This is container-free: W is defined from A itself, no kernel,
no cover scaffold. Container-dispensed check for this constraint:
**yes for the constraint, no for the proof** — the ledger entry is
kernel-free, but excluding the present horn still needs a mechanism
not yet found (§4). Cyclic sets fail the constraint maximally:
W∩Δ=∅ exactly (wrap pair is the cyclic owner), giving
liminf d_N≥1/2 — recovering the known cyclic lemma as W2's
extreme case, not new.

## 3. Cheap falsification first [exact-computation]

`falsify.py` / `falsify-results.json` / `noncyclic.json`, N=10200,
H=1015, w=7, exact integer Sidon/difference checks:
- Bose–Chowla cyclic p=101, **all 10200 translates**: max
  wrap_present = **0** exactly (W1/W2 extreme horn verified);
  best joint (d_N + endpos penalty) d_N=0.212, endpos≈540≈0.53H;
  no translate has both endpos ≤0.3H. Clustered cyclic ⇒ d_N large,
  consistent with ≥1/2 asymptotically (finite N, w²/√N=0.49).
- Annealing swaps from best translate (60k steps): no improving
  Sidon-preserving swap found — maximal-size rigidity at k=101.
- Delete-and-regrow non-cyclic (60 trials, seed 11): 52/60
  non-cyclic (wrap_present>0, max 14/49) but only at k≤84
  (c≤−1.69) with d_N≥1.78. Present horn at near-maximal size with
  clusters was **not** realised; greedy completion from 80/101
  points returns exactly to the cyclic set (unique completion in
  these trials). Builder failure = bound on builder, not obstruction.
- Fang block-law control (m=16, 20 samples): wrap_present≈73/119
  but 0/20 Sidon, d_N≈2.89, c≈0.51 — wrap presence without Sidon
  is cheap; unique ownership is the whole content, as before.
- Singer/profile families: prior exact census stands (D=0 only
  anti-profile; clustered Singer d_N≥0.367 at p=97) [input].

No falsifier constructed. Falsification criterion unchanged:
𝒫 family + d_N→0 kills ML/OWN; saturation needs d,v joint vanishing
on the same family.

## 4. Kill: wrap route standalone [killed, with obstruction]

Present horn is **not** contradictory by slot/pair counting:
owners of W are pairs with difference ≤s_L+s_R+1=o(N^{3/4});
slots below that bound number s_L+s_R+1 which may be ≫√N
(s=N^{5/8} admissible in 𝒫 — atom has no rate), while |W|≈√N/2.
Cluster-internal differences Δ(L)∪Δ(R) (size w(w−1)≈√N/2, disjoint
by Sidon) force only s≥(1/2−o(1))√N. At s=Θ(√N) constants tighten
(W and cluster differences both ≈√N/2 in [1,O(√N)], near-rigid
sumset-vs-difference-set coincidence would be needed), but 𝒫 does
not force s=O(√N), and strengthening 𝒫 reopens inverse
completeness (quantitative inverse stability) — the strength dial.
Owner-location restriction is weak: owner (x,x+u), u∈W, touches
R only if u≤s_R and lands in L only if u≤s_L; bulk owners are
unrestricted by any counting tried (energy/Fourier identities
tautologise: ∫|B̂|²|Ĉ|²=|B||C| is Sidon restated). Dead routes
not reopened: bulk-budget extension, first-moment λ(σ)≡0,
qualitative finite tests, soft ownership survival, Fang location,
finer/asymmetric grids without 9ab<8 certificate.

## 5. Adversarial ledger entry

Constraint **C-WRAP(τ)**, τ∈(0,1/(2√2)): next candidate (kernel
certificate or profile family) must exhibit wrap-present density
→1 at atom scale and every fixed τ, with owners at difference
≤2τ√2N^{3/4}, while keeping v_N→budget. Dual obstructions from
adversarial-kernel loop (54 rounds, cuts exact per (m,L,R)) remain
tests for the next candidate, not class evidence; ML-DUAL open.
Failed attempts leave: C-WRAP (this), λ(σ)≡0, quadrant additivity,
cyclic exclusion. Container dispensed? Constraint yes, proof no.

**Next flip lemma (exact):** owner-transversal deficit — prove
∃τ,δ>0 such that in 𝒫, owners of W_τ∩Δ force either
|W_τ∖Δ|≥δ√N or bulk-V excess ≥δ (i.e. present horn pays in v,
not d). Equivalent strength to ML/OWN by quadrant additivity
(η=d+(v−budget)); its value is the concrete owner structure
(W_τ nested, owners short) versus abstract d. Falsifiable by a
𝒫 family with wrap-present density→1 and v_N→budget.

## 6. Certification / gate

- `WrapOwnership.lean`: finite core only (cross-injectivity,
  |W|=|L||R|, dichotomy, weighted missing payment). Status:
  EXIT=0, axioms propext/Classical.choice/Quot.sound only, zero
  sorry (lean-verify.log; toolchain v4.35.0-rc2).
  NOT a D-gap/coefficient proof; internal
  reduction brick, labelled as such. No sorry intended; standard
  axioms only (printed in file).
- Asymptotic W2/W3, kill §4: written-only.
- Computation: exact integer checks, scripts + JSON in this dir.
- No merges, no Palomar, no upstream, no external, no new repos.
  Draft PR to erdos-30 only if Lean brick lands clean via API
  route; otherwise staged here PR-ready. Submission gate binding:
  nothing here is submission-ready (conditional/internal only).
