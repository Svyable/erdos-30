#!/usr/bin/env python3
"""Extract ONLY the integer data tables from the Hou-Zhao certificate file.

The certificate .py file is treated here purely as a text data source: this
script reads it as text and regex-extracts integer literals (lambda ints,
kernel half ints, boundary ints, expected a/b/slack). It never imports or
executes the file. Output is a plain JSON data file for the independent
checker in check_cert.py (which I wrote from the paper's definitions).
"""
import json
import re
import sys
from pathlib import Path

SRC = Path(__file__).parent / "refs-houzhao" / "sidon_certificate_8kernel.py"
OUT = Path(__file__).parent / "hz_baseline_data.json"


def extract_int_list(text: str, name: str) -> list[int]:
    m = re.search(rf"^{name} = \[([^\]]*)\]", text, re.M)
    if not m:
        raise SystemExit(f"table {name} not found")
    return [int(x) for x in re.findall(r"-?\d+", m.group(1))]


def extract_frac(text: str, name: str) -> list[int]:
    m = re.search(rf"^{name} = F\((-?\d+),\s*(-?\d+)\)", text, re.M)
    if not m:
        raise SystemExit(f"fraction {name} not found")
    return [int(m.group(1)), int(m.group(2))]


def main() -> None:
    text = SRC.read_text()
    data = {
        "source": "HbZhao1/sidon-vector-smoothing sidon_certificate_8kernel.py "
                  "(SHA-256 957a5afadd849ac4f97c2b71252abb5c796c2db3c91a608ab35097e3c49292a8)",
        "R": 8, "m": 32, "L": 4,
        "DL": 100000000, "DP": 1000000000000, "DQ": 1000000000,
        "ETA": [17, 250000000000],
        "EXPECTED_A": extract_frac(text, "EXPECTED_A"),
        "EXPECTED_B": extract_frac(text, "EXPECTED_B"),
        "EXPECTED_LEAST_SLACK": extract_frac(text, "EXPECTED_LEAST_SLACK"),
        "EXPECTED_LEAST_SLACK_INDEX": 127,
        "LAMBDA_INTS": extract_int_list(text, "LAMBDA_INTS"),
        "P_HALF_INTS": {
            r: extract_int_list(text, f"P{r}_HALF_INTS") for r in (1, 3, 4, 5, 6, 7, 8)
        },
        "W_INTS": {
            r: extract_int_list(text, f"W{r}_INTS") for r in range(1, 9)
        },
    }
    # Kernel 2 is the uniform kernel (all 1/m); no P2 table in the file.
    for r, half in data["P_HALF_INTS"].items():
        assert len(half) == 16, (r, len(half))
    for r, w in data["W_INTS"].items():
        assert len(w) == 128, (r, len(w))
    assert len(data["LAMBDA_INTS"]) == 8
    OUT.write_text(json.dumps(data, indent=1))
    print(f"wrote {OUT} ({OUT.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
