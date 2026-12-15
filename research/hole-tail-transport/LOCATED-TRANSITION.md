# Located transition packing (2026-12-13)

**PURE finite theorem, not a resolution or asymptotic improvement of Erdős #30.** Stacked on #74.

For a genuine Sidon set A, duplicate-free B subset A, positive t absent from A-A, and b+t>=M-W for every b in B, with M an upper bound for A, define

    D_loc = {1<=d<=W : d absent from A-A,
                       exists a in A, b in B, a-(b+t)=d}.

Thus d+t is occupied by the unique positive owner (a,b), with a>=M-W+d. This retains actual owner location. The Lean theorem actual_located_transition_packing proves

    sum_{b in B} (O(b+t,L)-K(b+t,L))_+
      <= sum_{d in D_loc} (d-L)_+.

Complete, duplicate-free row enumerations exist for every finite list (complete_rows_exists), so there is no additional row-existence premise. The proof has actual finite weighted subset packing, not merely injectivity of individual charges.

At zero cut net_zero_exact proves that clipped net equals the positive protected mass minus the positive diagonal child mass, clipped at zero. Mixed-side loss is exact; it does not itself force protected mass. The next open step is a profile-specific protected-parent supply theorem, or a different way to force the located budget to contradict the required demand.

## Reproducible finite controls

probe_transition.py independently constructs and verifies Ruzsa and Bose-Chowla integer Sidon sets. With N=max(A)+1 after translation, W=floor(N^(3/4)), L=0, test every missing shift 1<=t<=W and all b with M-W<=b+t<=M. Exact integer checks: zero-cut identity and net<=protected<=located<=raw. Maxima of located and net are taken independently over t.

| family | p | raw | max located | max net |
| --- | ---: | ---: | ---: | ---: |
| Ruzsa | 17 | 480 | 253 | 0 |
| Bose | 17 | 734 | 244 | 41 |
| Ruzsa | 31 | 610 | 217 | 0 |
| Bose | 31 | 2019 | 423 | 92 |
| Ruzsa | 61 | 23176 | 4643 | 648 |
| Bose | 61 | 19959 | 1666 | 762 |
| Ruzsa | 127 | 48678 | 3262 | 504 |
| Bose | 127 | 89015 | 10374 | 1266 |
| Ruzsa | 251 | 321064 | 24862 | 3605 |
| Bose | 251 | 510461 | 25084 | 3588 |

Largest Bose control: max located/raw=4.91%, max net/raw=0.70%. These controls are not hypothetical near-ceiling extremizers. Neither extrapolated decay nor failure of the profile-specific target follows from this finite grid.

Strict core Lean local run exit 0, 18 audited declarations, standard axioms only. Independent exact-head CI required. No claim of priority.
