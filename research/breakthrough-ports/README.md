# Port 01: location-preserving four-point switching

Donor: DeepMind's formally proved Erdős 152 quadratic variant,
https://github.com/mo271/formal-conjectures/blob/ff58c933d53bb807bf85d98a47402703f9f14ed3/FormalConjectures/ErdosProblems/152.lean
(quad_upper, quad_lower, H_val). This is an independent derivation
of its switching argument with a localized common-budget interface,
not a copy of the proof or a priority claim.

For a finite Sidon set A in any additive commutative group, h a shift,
S a sum-window and D a lag-window, let Q consist of ordered quadruples
(a,b,c,d) of A with a+b+h=c+d, a+b in S, u=a-c in D, and u,u+h nonzero.
Switch (a,b,c,d) to (a,c,d,b). This is an exact bijection to the
difference-quadruple family with both masks retained, since
(a-c)+h=d-b. Both nonzero differences determine their ordered pair
uniquely using the actual repository IsSidon definition.
Therefore |Q| <= |D|, with no separate maximization of the two masks.
The 4-bit stencil is also formalized independently from H_val.

All eight named declarations passed strict local Lean 4.35.0-rc2
compilation (exit 0, standard axioms only, no admissions).
The donor's full quadratic isolated-sum theorem is NOT imported;
its complete proof and its analytic implications do not cross
by this finite port. The additional diagonal exceptions and a
uniform profile-forced lower demand for |Q| are still owed.
This does NOT establish a new coefficient or Joint 2.

Reproduce:
  lake build Erdos30
  lake env lean -DwarningAsError=true research/breakthrough-ports/Port152.lean
  python3 research/breakthrough-ports/check_port152.py
  python3 -O research/breakthrough-ports/check_port152.py
