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
