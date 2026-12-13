# Joint 2 pair-location gate at W=floor(kappa N^(3/4)): exact wall + control test

**Verdict: gate J-O >= U+eta*W (eta>0) is IMPOSSIBLE under actual-overlap
definitions, for every Sidon set and every lag-matched formal pair system
[Lean]. Computationally union/W ~ 0.65-0.75 at kappa in {1/4,1/2,1,2} on
Bose-Chowla, and pair location does NOT reject lag-matched or random
non-Sidon controls (union matches within 0.1W); lag collisions do.
No eta, no delta, no coefficient claimed. Joint 2 remains open; the
missing implication is isolated exactly below.**

Labels: [Lean] [proved-written] [exact-computation] [open].

## Spec (exact)

A Sidon in [0,N], W=floor(kappa*N^(3/4)), two block partitions width W,
shifts 0 and W/2. Short pairs = pairs with lag<=W. Multiplicity
mu(x,y) in {0,1,2} = #partitions putting x,y in a common block.

```
J     = sum_blocks C(occ,2) over both partitions = sum_short mu
O     = #{short pairs: mu=2}          (actual overlap)
union = J - O = #{short pairs: mu>=1}
U     = W                              (lag capacity)
Gate: J - O >= U + eta*W, eta>0 fixed.
```

Negation: union <= short <= W = U, since Sidon short lags are distinct.
So the gate as stated can never fire on the demand side if O is actual
overlap -- it is a capacity identity, not a demand. [Lean:
`gate_impossible_actual_overlap`.]

## Where eta could still live [Lean + open]

Demand-side version: profile (Joint 1) predicts occupancy demand J_dem
and an overlap *upper bound* O' (pairs the profile allows to be double
counted). Gate J_dem - O' >= U + eta*W is equivalent to
O' + U + eta*W <= J_dem [`gate_iff_overlap_bound`], and the actual
capacity shortfall satisfies U - union <= (O - O') - etaW
[`union_shortfall_of_overlap_excess`]. In other words the overlap excess
must pay for both the demand margin and the shortfall. Also J<=2W always [`demand_ceiling`], so eta>=1
is dead before profile input; computationally J/W~0.94-1.01 and
O/W~0.25 on Bose-Chowla, so a profile bound O'/W < J/W-1-eta <= ~0
would be needed at these kappa -- i.e. demand J_dem must exceed the
Bose-Chowla realization by a positive fraction of W, from endpoint+
middle profile occupancy, before overlap pricing even starts.

**Smallest missing implication:** from Joint-1 profile P->0, prove
J_dem >= (1+eta)W + O' at some fixed kappa, with O' a profile overlap
bound. Equivalently demand excess E+Q-H>=delta*H of joint2-middle,
now with pair location (mu) pricing the overlap. Not proved here.

## Computation [exact-computation]

`check_pair_location.py` (python3 and python3 -O), Bose-Chowla
p=101,199,401, kappa=1/4,1/2,1,2, W=floor(kappa N^(3/4)):

```
short/W 0.85-0.99   J/W 0.89-1.01   O/W 0.236-0.259   union/W 0.648-0.748
```

Controls, same W:
- **Lag-matched formal system** (same short lags, locations reassigned
  deterministically): union/W within 0.02 of Sidon on every row.
  Pair location alone does not reject it. This kills the hope that
  mu-location at block scale sees what lag counts miss -- at this
  scale short-pair locations are equidistributed enough that J is a
  function of the lag multiset up to o(W) on these families.
- **Random non-Sidon set**, same size: union/W within 0.08 of Sidon
  (not rejected by location), short-lag collisions 90..5495
  (rejected by lag distinctness = Sidon itself, no new information).
- **Clustered interval** falsifier: union=12400 > W=100, gate passes.
  The statistic detects clustering, not lag-matched spread.
- Boundary: union=U gives gate equality at eta=0 only.

Anchored endpoint windows (joint2-anchored statistic) were also
measured in exploration: capacity sum_d M_d is 8-25x W while
union/W<=0.28 at kappa<=2 -- that budget is looser, not sharper;
block partitions are the binding pair-location scale tested here.

## Lean

`PairLocationCore.lean`, core-only, `lean -DwarningAsError=true`
exit 0, zero sorry, axioms subset of [propext, Classical.choice,
Quot.sound] (printed). Hypotheses are the written identity/capacity
inputs; profile demand is explicit open hypothesis, not formalized.

## Residual / next flip [open]

1. Profile demand excess J_dem-(1+eta)W-O' at fixed kappa, or a
   profile-realizing family with J_dem/W->1 and O/W->1/4 at every
   kappa killing this route (not Joint 2).
2. Finer location: mu at sub-block scale W'=o(W) or endpoint-anchored
   mu with capacity sum_d M_d after endpoint-spent lags excluded
   (joint2-anchored residual 1) -- block-scale location is now
   measured blind to lag-matched controls, so refinement must change
   the statistic, not the constants. Container not dispensed.

## Update 2026-12-13: coupled template [Lean]

Uncoupled PL demand is retired (above). Replacement, proved in
`PairLocationCore.lean` (core-only, exit 0, axioms ⊆ standard):
`coupled_demand_budget` — demand excess decomposes exactly as
profile gap + overlap excess − capacity shortfall, no fourth term;
`coupled_demand_payment` — excess ≥ ηW forces combined defect ≥ ηW,
so one defect ≥ ηW/2; `demand_excess_le_of_small_defects` — the
retirement test: an o(W)-defect profile-realizing control kills this
route at that κ. Joint 2 now needs uniform combined defect, not a
per-family penalty. Floor 2√2/3 untouched (framework floor).
