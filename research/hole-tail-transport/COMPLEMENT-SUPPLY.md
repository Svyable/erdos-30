# Complementary slot capacity and exact endpoint-only obstruction (Dec 13)

**Scope: unconditional finite theorems, no asymptotic coefficient improvement or solution of Erdős #30.** Stacked on #75.

## Two occupied slots per non-diagonal protected row

For a fixed missing positive shift t, a positive protected charge has
a+b+t=c+e, a-b>t, c<=e. Its lag d=a-b-t is missing.
The four marks lie in the actual terminal interval E=A intersect [M-2W,M]
when t<=W and b+t>=M-W.

If c=e, select the positive difference c-b. Otherwise select c-b,e-b
when b<c, and e-b,e-a when c<=b. They are distinct positive differences.
Each selected slot q has a realized complement t-q. Since t is missing,
neither ordered owner is a zero difference. The two unique ordered
difference owners recover the sorted old pair (b,a) and child pair (c,e),
hence the entire row. No selected slot can be reused by another row.

Let Q be the positive differences of E with t-q also a difference of E.
Let D be the possible diagonal-child centers c in E for which
2c-t=a+b with a,b in E and a-b>t. A diagonal center determines its old
pair uniquely. Thus, for the actual count R of positive protected charges,

    2R <= |Q| + |D|.

This is not a replacement for the located transition budget of #75: take
the smaller of the two capacities. protected_charge_complement_capacity
lifts the complete enumerations from #75 into actual terminal rows, with
no witness-list assumption. complement_weight_packing also prices the
sum of a-b+t over any such rows by the sum of Q plus the explicit
diagonal bonus c-b.

The strict control A={0,1,7,9}, t=3, W=6 has old located count 3,
|Q|=3, |D|=0, and one actual non-diagonal row (a,b,c,e)=(7,0,1,9).
complement_control_sidon and complement_control_strict check the
positive witness and budgets in Lean. Occupied t cannot be substituted:
A={0,1,4,6}, t=1, rows (4,0,1,4) and (6,0,1,6) reuse slot 1.

## Exact endpoint-only supply obstruction

For x>=M-W and a>x, the occupied-sum part of a protected parent is
determined by the terminal set E. Its remaining requirement is that
a-x is globally missing. This proves protected_localization and
protected_antitone_same_terminal: adding marks below the terminal cut
without changing the upper bound can only remove positive protected parents.

fill_lags_below_cut proves that any bounded Sidon set admits a bounded
Sidon extension agreeing above any specified cut, retaining any fixed
missing positive shift t, and realizing every member of any finite list
of positive lags different from t. If d is still missing, add a pair
p,p+d sufficiently far to the left. Cross differences dominate all
old internal differences, the new pair difference, and t. Equality
between two cross differences with different new lower owners would
realize d in the old set. Thus uniqueness and missing t survive.
Induction fills the whole list. The upper bound is preserved; the new
lower bound is existential and may be extremely far away.

suppress_short_protection fills all lags from 1 to W except t, so every
remaining positive protected lag in that window is t. At the fixed
translation x=b+t, the remaining pair would have a-b=2t. Sidon uniqueness
permits at most one (surviving_protected_pair_unique). If the original
terminal marks have no difference 2t, even that exception disappears:
endpoint_zero_supply_extension gives exactly zero positive protected
supply in the right-edge window with the terminal marks unchanged.

**Exact wall:** no lower supply theorem based only on terminal marks and
a missing shift t can overcome this extension freedom in general. The
construction is not diameter-controlled and is not a counterexample to
a near-extremal profile in [1,N]. The next proof must couple the
available middle positions, the actual missing-lag targets, and the
fixed global diameter/size constraint. Neither a stronger coefficient
nor full subpolynomial error is claimed. No literature-priority claim.

## Verification

Pinned Lean 4.35.0-rc2, warnings as errors, 44 named standard-only
transitive axiom reports. The whole source builds with no Mathlib import,
admissions, or custom axioms. Both exact replay modes:
203 normalized genuine sets; 1,509 missing shifts; 902 strict count-cap
improvements; 604 suppression constructions; 26 residual survivors.
All 10 Ruzsa/Bose-Chowla controls at p=17,31,61,127,251 pass. On these
controls the new capacity strictly improves 20 tested shifts (1+10+9,
all Bose-Chowla); at p=251 the sum of the combined counts falls from
987 to 959. The new count capacity is often weaker than the located
capacity by itself. Finite controls are not near-ceiling extremizers.
