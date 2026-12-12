# Two-block quadratic-ruler endpoint counterexample — replay and audit

Status: internal research note. **Novelty is not established** (the
construction is the standard Erdős–Turán quadratic ruler in signed /
transposed form, plus a standard separation trick, plus standard
quadratic-residue discrepancy). Nothing here has been sent to Tao or
anyone else. No Sidon bound is claimed or improved.

## Verdict in one paragraph

The qualitative separation is **verified** for the explicit
label-paired endpoint matching defined below: endpoint matching is
`Θ(k³)` while sorted matching is `O(k^{5/2} log k) ⊆ O(k^{5/2} log³ k)`,
for a genuine Sidon union of two blocks of size `k = (p-1)/2`.
The quoted exact figure **4.90% at k = 4095 is not reproduced** under
any of the natural normalizations (see the table); as transmitted it
is either a different definition/normalization or wrong. Also, if
"endpoint matching" is meant intrinsically (sorted profiles only, no
labels), then the `Θ(k³)` claim is **false** for this construction —
sorted matching is the small quantity. The counterexample kills only
proof steps that pair endpoints by a prescribed label/correspondence
and then bound that pairing by sorted matching or by a
Gauss-sum/lag-averaging discrepancy estimate. Rearrangement gives
`sorted ≤ label-paired`, never the reverse.

## Construction

Let `p` be an odd prime, `k = (p-1)/2`, `r_i = i² mod p` for
`1 ≤ i ≤ k` (the nonzero quadratic residues, each once). Two blocks:

- left block `L_i = 2p·r_i + i`,
- right block `R_i = C + 2p·r_i − i` (reflected low digit, rebased),
  with `C = 5p²`.

`L ∪ (R − C)` is the signed quadratic ruler
`x(t) = 2p·(t² mod p) + t`, `t ∈ [−k, k] ∖ {0}`.
It is Sidon: from `x(a) + x(b) = x(c) + x(d)` with `2|t| < p`, the
quotient/remainder split at `2p` recovers `a + b = c + d` and
`(a² mod p) + (b² mod p) = (c² mod p) + (d² mod p)`; reducing the
latter mod `p` gives `a² + b² ≡ c² + d²`, so `c` is a root of
`(X−a)(X−b)` over `ZMod p`, and the range lifts `c ≡ a` or `c ≡ b`
to equality over `ℤ`. Translating the right block by `C > 2M`
(`M` a bound for both blocks) preserves Sidon, because the three
pair-sum ranges `L+L`, `L+R`, `R+R` become disjoint and
representatives/status are recovered from the sum range plus
disjointness of the blocks. Both steps are formalized in
`EndpointCounterexample.lean` (`quadRuler_pair_sum`,
`sidon_union_translate`), 0 sorry. The analytic sorted bound below
is **not** formalized in Lean.

Note the reflection is in the low digit / index sign only. Reflecting
or translating a whole block would repeat internal differences and
destroy Sidon; that naive version is false.

## The two matchings

Endpoint (label-paired mirror) matching, pairing the `i`-th left
point with the `i`-th right point measured from the right endpoint:

```
E = Σ_i | (L_i − min L) − (max R − R_i) | = Σ_i | 4p·r_i − D |,
    D = min L + max(R − C).
```

(The `i` cancels exactly.) The `r_i` are `k` distinct integers in
`[0, p)`, so `Σ_i |r_i − c| = Ω(k²)` for every center `c` (an interval
of length `k/2` around `c` contains fewer than `k/2 + 1` integers, so
`Ω(k)` residues lie at distance `Ω(k)`), and trivially `O(kp)`.
Hence `E = Θ(p·k²) = Θ(k³)`, with `E/k³ → 4` along this family
(exactly: `E = Σ_i |4p r_i − D|`, `D/(4p) ≈ p/2`).

Sorted (rearrangement) matching of the same two profiles:

```
M = Σ_j | L_(j) − min L − (max R − R)_(j) |,
```

`(j)` = sorted order. Claim: `M = O(k^{5/2} log k)`.

Proof audit (Gauss sums / lag averaging). Sorted profiles are
determined by the sorted residues `r_(1) < … < r_(k)` and, from the
top, by `p − r_(k+1−j)`, up to `O(k)` low-digit terms. So it suffices
to bound the residue displacement `Σ_j |r_(j) − 2j|`. With
`N(t) = #{j : r_(j) ≤ t}`, L¹ matching against the uniform profile is
`∫₀^p |N(t) − t/2| dt + O(p)`. Now
`N(t) = t/2 + ½ Σ_{s≤t} χ(s) + O(1)` for the Legendre symbol `χ`,
and the incomplete character sum is `O(√p log p)` by
Pólya–Vinogradov: writing `χ(s)` through its Gauss sum
`χ(s) = τ(χ)⁻¹ Σ_a χ(a) e(as/p)` and summing the geometric series
over `s ≤ t` (equivalently, averaging over lags/shifts with a Fejér
kernel) gives `Σ_a min(t, ‖a/p‖⁻¹) = O(p log p)`, and
`|τ(χ)| = √p` leaves `O(√p log p)`. Therefore
`Σ_j |r_(j) − 2j| = O(p^{3/2} log p)`, the same from the top end, and
`M ≤ 2p · O(p^{3/2} log p) + O(k²) = O(k^{5/2} log k)`.

Where the audited proof step fails: Gauss-sum/lag averaging bounds a
**sorted/profile discrepancy** — it averages over lags and thereby
destroys the label pairing. The label-paired cost `E` sees the
pseudorandom position `r_i` of each labeled point at full scale
`Θ(p)` per point after the `2p` encoding, i.e. `Θ(k³)` total, and no
cancellation is available because the pairing `i ↔ i` is coherent
(the same residue appears on both sides with opposite orientation,
giving `4p·r_i − D`, not a character sum). Any argument of the form
"endpoint matching ≤ sorted matching + O(k^{5/2} log³ k)" is therefore
false in this label-paired sense, by a factor `Θ(√k / log³ k)`.

Scope warning: the labels are part of the data here (equivalently,
the pairing is by shared residue `r_i`). For a bare Sidon set with
only intrinsic sorted endpoint profiles, `M` is the matching and it
is small; this construction does **not** give intrinsic
`Θ(k³)` endpoint matching, and does not touch the Erdős #30 bound,
the `2√2/3` kernel floor, or near-extremal endpoint profiles
(the blocks here have diameter `Θ(k²)` each and the union is far
from extremal in `[0, C + Θ(k²)]`).

## Exact replay at k = 4095 (p = 8191)

`python3 replay.py` (exact integer arithmetic; brute-force Sidon for
`p ∈ {7, 11, 13, 101, 1009}`, exact matching values at `p = 8191`;
`--full` brute-forces Sidon at 8191 too):

```
p=8191 k=4095
  min L = 16383, max L = 134135997, diam L = 134119614
  endpoint index matching  E = 274708355630
    E / k^3 = 4.0004620143
  sorted mirror matching   M = 7245267950
    M / k^3 = 0.1055097838   (10.5510% of k^3)
    M / k^(5/2) = 6.7518018192
    M / E = 2.6374%
  sorted L vs endpoint AP  = 3614989570.1700  (5.2644% of k^3)
```

None of these is 4.90%. The closest natural quantity is the sorted
left profile against its endpoint arithmetic progression, 5.2644% of
`k³`. So the transmitted "k = 4095 replay 4.90%" is **not verified**;
it needs its exact definition/normalization supplied, or it is wrong.
The qualitative claims (`Θ(k³)` vs `O(k^{5/2} log³ k)`, union Sidon)
are verified as above.

## Files

- `replay.py` — exact replay script.
- `EndpointCounterexample.lean` — Lean finite core: signed-ruler
  pair-sum uniqueness + separated-translate Sidon preservation.
  Not wired into the lakefile; check with
  `lake env lean research/endpoint-counterexample/EndpointCounterexample.lean`
  in a checkout with Mathlib built. The discrepancy bound is
  written-proof only.
