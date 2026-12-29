#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
m="$(cd "${F3_MATHLIB:?set F3_MATHLIB to pinned Mathlib}" && pwd)"
test "$(git -C "$m" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
l="${SIDON_LEAN:-lean}"
export LEAN_PATH="$m/.lake/build/lib/lean"
if [[ -n "${F3_EXTRA_LEAN_PATH:-}" ]]; then LEAN_PATH="$LEAN_PATH:$F3_EXTRA_LEAN_PATH"; fi
for d in "$m"/.lake/packages/*; do LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"; done
w="$(mktemp -d)"
trap 'rm -rf "$w"' EXIT
"$l" --version | grep -F 'version 4.33.1'
for f in ReflectionAveraging RectangleInvolution; do
  if grep -En '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$src/$f.lean"; then exit 1; fi
  "$l" -DwarningAsError=true "$src/$f.lean" | tee "$w/$f.log"
done
python3 - "$w" <<'PY'
import pathlib,re,sys
withs = {'SidonReflectionAveraging': {'two_sided_budget','uniform_two_sided','no_loss_outside',
    'nested_loss_sharp','reflected_owner','available_pair_count','weighted_available',
    'aggregate_two_sided','no_common_top','finite_exit_balance'},
    'SidonRectangleInvolution':{'swap_paired','exchange_escape_iff'}}
expected = {f'{ns}.{lemma}' for ns, ls in withs.items() for lemma in ls}
logs = '\n'.join(p.read_text() for p in pathlib.Path(sys.argv[1]).glob('*.log'))
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",logs)
if len(rows)!=len(expected) or {name for name,_ in rows}!=expected:
    raise SystemExit('missing or duplicate named declaration')
for name,ax in rows:
    if {x.strip() for x in ax.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit((name,ax))
print('12 named standard-only audits')
PY
python3 "$src/replay.py" > "$w/normal"
python3 -O "$src/replay.py" > "$w/optimized"
diff -u "$w/normal" "$w/optimized"
cat "$w/normal"
echo SIDON_RECTANGLE_REPLAY_EXIT=0
