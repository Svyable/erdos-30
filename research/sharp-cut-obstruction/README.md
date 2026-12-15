# Sidon: certify the sharp obstruction size for simultaneous cut demands

For any finite set C of cuts and any infeasible system of orientation demands, there is an infeasible subfamily of size at most |C|. This is sharp using clockwise successor demands. The integer-gap adapter and the exact feasible cut set are proved in Lean. This does not certify the covering-radius formula, improve the unrestricted Sidon bound, or claim priority. Four exact perfect-difference-set controls used v=7,13,21,31 and checked 5,440 demand/cut subsets.

This is a standalone research packet. AI assisted proof development and checking. No historical priority claim.

## Replay

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true SidonCutObstruction.lean
```

The CI audit requires 18 named results to use only permitted standard axioms. The proof source has no admissions or native evaluation.

`SidonCutRadius.lean` separately proves the exact crossing count and the general majority/parity covering certificate, with an exact antipodal-trace minimum. The closed-form cyclic covering radius remains a written result: the cyclic rank-majority total and realization of the sharp trace still need composition in Lean. Replay with `lake env lean -DwarningAsError=true SidonCutRadius.lean`.
