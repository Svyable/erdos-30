# Difference-definition repair

This follow-up extends the definition correction already recorded in PR #48 at
`4e1604c3600f139995e06d19c8a3ca0fc9837c3e` to the four original Joint-2
modules. It is a correctness repair, with no new coefficient or uniform gap claim.

For equality of differences, the second case is
`a = b ∧ c = d`: both differences are zero. The former swapped-pair case
`a = d ∧ b = c` incorrectly rejected two different zero pairs. Taking
`a=b=x` and `c=d=y` showed that the former hypothesis forced `x=y`
for every two points of the set.

All four source modules now use the corrected condition. Their existing proofs
are rebuilt from these corrected statements, not certified using older green
runs. DefinitionAudit proves agreement with the assembled mechanism, equivalence
with sum uniqueness on the same integer set, acceptance of the six-point Sidon
control, rejection of a three-term progression, and rejection of the control by
the historical condition.

The mathematical gap remains: the actual near-extremal family must provide a
uniform excess over the complete anchored budget, including unseen and
localization terms, together with the independent inverse-completeness input.
Neither is supplied here. No grid search, registry action, merge, or upstream
submission is part of this change.

Verification: the `Sidon definition repair` workflow checks out the exact PR
head, rebuilds all four source modules plus the assembled mechanism, rejects
admissions, and checks every named transitive-axiom report. Local execution was
unavailable after the shared workspace went offline; CI is the certification
source for this follow-up.
