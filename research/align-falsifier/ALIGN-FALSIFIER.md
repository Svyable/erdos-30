# Erdős #30 C-ALIGN — scale-selection falsifier (Dec 11, cook front 6)

**Verdict: the scale-selection lemma of `research/ALIGN-DEFICIT.md` §5
(PR #24) is FALSE as stated. No uniform ε, no δ, no coefficient for
#30 claimed; ML/OWN = JCO remains the single open gate; container not
dispensed.** Labels: [Lean] [proved-written] [killed] [open] [input].

## 1. The falsifier [Lean: `AlignFalsifier.lean`]

For `m ≥ 1`, `B = 4m² + 1`, points

```
point m i = i + B·i² + B²·3^i,   i < m.
```

- `pair_sum_inj` [Lean]: pair sums are injective — base-`B` digits of
  `point i + point j` recover `i + j` and `i² + j²` (both `< B`),
  hence `{i, j}`. The family is Sidon, size `m`, in `[0, D]`,
  `D ≈ B²·3^{m-1}`.
- `point_bounds` [Lean]: `loc i ≤ point i ≤ (3/2)·loc i`,
  `loc i = B²·3^i` — geometric locations, ratio `3`.
- `card_loc_window_le` [Lean]: at most four locations lie in
  `(t/2, 2t]` for any threshold `t`.
- `tail_le_two_mul_shell_add` [Lean]: for **every** subcluster
  `A' ⊆ {0, …, m-1}`, threshold `t`, and shell cap `S` covering `A'`
  (in particular the §5 cap `S_q = 2·max A'`),

  ```
  #{a + b > t : a, b ∈ A'} ≤ 2·|Δ ∩ (t, S]| + 9m,
  ```

  where `Δ` is the distinct-difference set of the whole family.
  Proof shape: off-diagonal tail pairs whose larger index lies
  outside the location window `(t/2, 2t]` are already ordered
  difference pairs (larger point `> 2t` in location, smaller point
  `≤ loc/2`); the window has ≤ 4 indices (≤ `8m` pairs); diagonal
  ≤ `m`; difference pairs inject into shell differences by Sidon.
- `not_exists_uniform_deficit` [Lean]: no `c > 0` forces deficit
  `≥ c·m²` at some scale/threshold for every Sidon cluster of size
  `m` without a width hypothesis. Here deficit `≤ 9m` at **every**
  scale `q` and threshold `t`, with `L₀ = R₀' =` this family.

Exact computation check (not load-bearing): max deficit `= 2m - 1`
for `m = 4, 6, 8, 10, 12` (tail pairs through the top point, shell
empty), ratio `~2/m`.

## 2. What this kills / does not kill

- [killed] Scale-selection from the atom cluster alone with no width
  hypothesis (§5 as stated, candidate `c = 1/32` included).
- [killed] Any proof of C-ALIGN internal horn using only: `L₀, R₀'`
  Sidon, size `m`, contained in `[0, D]` with `D = o(M*)`. Here
  `D/m²` is unbounded (exponential in `m`), and `D = o(M*)` permits
  `D/m² → ∞` at any rate up to `o(N^{1/4})` [input: profile scales
  from PR #24]. Width must be priced, not just bounded by `o(M*)`.
- Not killed: C-ALIGN itself, alignment deficit in profile class
  `𝒫`, bulk-owner location pricing, ML/OWN. The falsifier family is
  **not** exhibited inside a near-extremal Sidon set with renewal
  profile; coexistence with bulk/cont ends is exactly the extra
  input a revived argument may use.

## 3. Constraint left (adversarial loop)

Width–deficit tradeoff along the falsifier: `log(D/m²) ~ m·log 3`
and deficit `≤ 9m`, so any valid scale-selection constant must obey

```
c(W) = O(1 / log W),   W := D/m²,
```

in particular `c(W) → 0` as `W → ∞`. Next flip, exact alternatives:

1. **Width-priced scale selection** [open]: prove deficit
   `≥ c(W)·m²` for Sidon clusters of width `D ≤ W·m²`, with
   `c(W) > 0` for each fixed `W` (candidate sharp rate
   `c(W) ≍ 1/log W` by §1). Then C-ALIGN needs the atom width
   `D = O(m²)` in `𝒫`, or a separate price for `W → ∞`.
2. **Atom-width pricing from coexistence** [open]: show a
   geometrically spread atom (`W` large) inside a near-extremal
   `A ∈ 𝒫` already pays in `d_N`/`v_N` (its internal differences
   occupy short lags at geometric scales), so the falsifier shape
   cannot sit in `𝒫` for free.
3. Bulk-owner location pricing vs `v_N` remains the second horn
   (= OT/ML-OWN) [input, PR #24 §5], unchanged.

Container-dispensed check: constraint yes (width parameter `W`
defined from `A` itself, no kernel/cover scaffold); proof no
(width-priced selection and coexistence pricing both open;
certificate win condition `9ab < 8` exact, best `9ab - 8 = +4.38e-5`
[input], unchanged). No Palomar/upstream/external/new repos.
Draft PR stacked on PR #24; do not merge as certified landing
(Lean standalone, not in lake targets).

## 4. Bridge intersections (arXiv × MSC)

math.NT (11B75 Sidon, 11N37) × math.CO (sum/difference shell
alignment, geometric location windows) × math.CA (boxcar variance
`v_N`, quadrant identity) × math.OC (adversarial constraint loop,
width–deficit tradeoff optimisation) × math.PR (renewal profile atom
width) × 68V15 (Lean finite core). Code stack NT×CO×CA×OC×PR:
NT×CO = digit-separated Sidon vs shell counting; CO×OC = location
window `(t/2, 2t]` charging; PR×CA = atom width vs profile budget
(the open coexistence price).
