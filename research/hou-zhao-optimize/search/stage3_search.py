#!/usr/bin/env python3
"""Stage 3: finer grids m=64 and m=96 (R=8), upsampled from the m=48 optimum.
"""
import json
import numpy as np
from stage2_search import load, save, run, upsample

if __name__ == "__main__":
    d48, k48, l48 = load("stage2_m48_L6_R8.json")
    print("m48 gamma:", d48["gamma"], flush=True)

    # m=64, L=6, R=8
    k64 = upsample(k48, 64)
    from gradqp import pack_free
    x, g, k, l = run(8, 64, 6, pack_free(k64, l48), 600, "m64-L6-R8")
    save("stage3_m64_L6_R8.json", 8, 64, 6, k, l, g)

    # m=64, L=8, R=8 (same kernels, deeper boundary)
    x, g, k, l = run(8, 64, 8, pack_free(k, l), 400, "m64-L8-R8")
    save("stage3_m64_L8_R8.json", 8, 64, 8, k, l, g)

    # m=96, L=6, R=8 (upsampled from the m=64 L=6 system)
    d64, k64b, l64b = load("stage3_m64_L6_R8.json")
    k96 = upsample(k64b, 96)
    x, g, k, l = run(8, 96, 6, pack_free(k96, l64b), 600, "m96-L6-R8")
    save("stage3_m96_L6_R8.json", 8, 96, 6, k, l, g)
