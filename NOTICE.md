# Attribution and license scope — DRAFT, scope audit incomplete

This file is proposed, not yet merged: this repository is a research
tree (191 files, many open draft branches), not only the
Erdos-Turan package described by `formalization.yaml` /
`comparator.json`. Do not treat a top-level LICENSE as settled until
the vendored/adapted material below is audited file by file or the
Turan package is split into its own repository.

Known third-party / adapted material (retains original attribution
and license; nothing here relicenses it):
- `Challenge.lean` / Sidon API: copied verbatim from
  google-deepmind/formal-conjectures (Apache License 2.0).
- `Erdos30.lean` Lindstrom counting proof: adapted from
  aimer-qz/erdos-406-lean4-certified (Apache-2.0), registered as
  PALOMAR-2026-11-29-000061; that registration is not duplicated.
- `PrimeNumberTheoremAnd/` and `PrimeNumberTheoremAnd.lean`:
  vendored PrimeNumberTheoremAnd material (e.g. Auxiliary.lean:
  Copyright (c) 2024 Michael Stoll, Apache 2.0 header); per-file
  provenance audit still outstanding.
- Original additions by Sven Hardy Benson are intended to be
  Apache License 2.0 (see proposed `LICENSE`), subject to the audit
  above.
