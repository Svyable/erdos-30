-- Joint 2 pair-location gate: arithmetic core, core-only Lean.
-- J = sum over two shifted block partitions (width W, shifts 0, W/2)
--     of C(occupancy,2)  [= sum over short pairs of multiplicity mu]
-- O = #{short pairs counted in both partitions} (actual overlap)
-- U = W (lag capacity: short lags are distinct for Sidon A)
-- union = J - O = #{short pairs in a common block in >=1 partition}

/-- Exact identity + capacity: J = O + union and union <= U force
    J - O <= U.  The gate J - O >= U + eta*W with eta*W > 0 is
    therefore impossible under the actual-overlap definition, for
    every Sidon set and every lag-matched formal pair system. -/
theorem gate_impossible_actual_overlap (J O union U etaW : Nat)
    (hJ : J = O + union) (hcap : union <= U) (heta : 0 < etaW) :
    ¬ (U + etaW <= J - O) := by omega

/-- The exact missing implication, isolated: a demand-side gate
    J - O' >= U + etaW (O' = profile overlap *upper bound*, not actual
    overlap) is equivalent to O' + U + etaW <= J.  Joint 2 via this
    route must supply a profile overlap bound O' strictly below the
    actual overlap O = J - union >= J - U. -/
theorem gate_iff_overlap_bound (J O' U etaW : Nat) (hO : O' <= J) :
    (U + etaW <= J - O') ↔ (O' + U + etaW <= J) := by omega

/-- Overlap shortfall is the defect: if profile demand gives
    J >= U + etaW + O' but actual overlap O > O', then union falls
    short of capacity by at least the overlap excess minus etaW.
    (Integer form; hypotheses are the written profile inputs.) -/
theorem union_shortfall_of_overlap_excess
    (J O O' union U etaW : Int)
    (hJ : J = O + union)
    (hdemand : U + etaW + O' <= J) :
    U - union <= (O - O') - etaW := by omega

/-- Two partitions, multiplicity at most 2: J <= 2 * short and
    short <= W (Sidon lag distinctness, written input) give J <= 2W;
    demand J >= U + etaW + O' with O' >= 0 therefore needs etaW <= W,
    and any eta >= 1 is ruled out before profile input. -/
theorem demand_ceiling (J short W etaW O' : Nat)
    (hJ : J <= 2 * short) (hshort : short <= W)
    (hdemand : W + etaW + O' <= J) :
    etaW <= W := by omega

#print axioms gate_impossible_actual_overlap
#print axioms gate_iff_overlap_bound
#print axioms union_shortfall_of_overlap_excess
#print axioms demand_ceiling

/-- **Coupled template (demand budget, exact).**  Couple the three
quantities the pair-location route actually has: profile demand
`Jdem`, profile overlap bound `O'`, capacity `U = W`, against the
actual `J = O + union` with Sidon capacity `union <= U`.  The demand
excess `E = Jdem - O' - U` decomposes *exactly* as

  `E = (Jdem - J) + (O - O') - (U - union)`,

i.e. profile-realization gap + overlap excess − capacity shortfall.
No fourth term exists; any proof of demand excess must pay it into
exactly these accounts. -/
theorem coupled_demand_budget
    (Jdem J O O' union U : Int) (hJ : J = O + union) :
    Jdem - O' - U = (Jdem - J) + (O - O') - (U - union) := by omega

/-- **Coupled template, payment form.**  If profile demand excess is
at least `etaW > 0` (`U + etaW + O' <= Jdem`) and Sidon capacity holds
(`union <= U`), then the excess is paid by the two named defects:
profile-realization gap plus overlap excess is at least `etaW`, so at
least one of them is at least `etaW / 2` (stated as `etaW <= 2 * max`).
Equivalently: if both defects are `< etaW / 2` — profile realized and
overlap priced — demand excess `etaW` is impossible.  This retires
the uncoupled demand `J - O >= U + etaW` (see
`gate_impossible_actual_overlap`) and replaces it with the only
coupled form that can fire: Joint 2 via pair location must produce
`etaW` of *combined* defect, uniformly, at fixed kappa.  The floor
`2*sqrt(2)/3` is untouched: this is accounting, not a coefficient. -/
theorem coupled_demand_payment
    (Jdem J O O' union U etaW : Int)
    (hJ : J = O + union) (hcap : union <= U)
    (hdemand : U + etaW + O' <= Jdem) :
    etaW <= (Jdem - J) + (O - O') ∧
      etaW <= 2 * max (Jdem - J) (O - O') := by
  constructor <;> omega

/-- Contrapositive, the retirement test: a family (Sidon or control)
with profile gap and overlap excess both at most `delta` and capacity
respected has demand excess at most `2 * delta`.  A control family
realizing the profile with `delta = o(W)` therefore kills the
pair-location demand route at that kappa, whatever its lag structure;
conversely Joint 2 needs `delta >= etaW / 2` for *every* near-extremal
Sidon family — the uniform statement, not a per-family penalty. -/
theorem demand_excess_le_of_small_defects
    (Jdem J O O' union U delta : Int)
    (hJ : J = O + union) (hcap : union <= U)
    (hgap : Jdem - J <= delta) (hover : O - O' <= delta) :
    Jdem - O' - U <= 2 * delta := by omega

#print axioms coupled_demand_budget
#print axioms coupled_demand_payment
#print axioms demand_excess_le_of_small_defects
