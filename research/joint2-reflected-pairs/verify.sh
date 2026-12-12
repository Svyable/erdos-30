#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake env lean -DwarningAsError=true research/joint2-reflected-pairs/ReflectedPairs.lean | tee /tmp/joint2-reflected-pairs.log
! grep -Eq "sorry|error" /tmp/joint2-reflected-pairs.log
python3 -O research/joint2-reflected-pairs/check.py
echo "joint2-reflected-pairs VERIFY OK"
