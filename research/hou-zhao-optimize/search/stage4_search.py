#!/usr/bin/env python3
"""Stage 4: m=128, L=6, R=8, upsampled from the m=96 optimum.
Expected gamma ~0.942837 by the 1/m^2 trend. Long run; background it.
"""
import json
import numpy as np
from gradqp import pack_free
from stage2_search import load, save, run, upsample

if __name__ == "__main__":
    d96, k96, l96 = load("stage3_m96_L6_R8.json")
    print("m96 gamma:", d96["gamma"], flush=True)
    k128 = upsample(k96, 128)
    x, g, k, l = run(8, 128, 6, pack_free(k128, l96), 600, "m128-L6-R8")
    save("stage4_m128_L6_R8.json", 8, 128, 6, k, l, g)
