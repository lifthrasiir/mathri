#!/usr/bin/env python3
"""Write `Mathri/Sinh/F32/CR/CellPoly/GenCosh.lean`, the CellPoly `coshf`: tools/gen/hyp/gen_sinhf_cr.py,
which writes the three functions of the family, for `cosh` only.

    python tools/gen/hyp/gen_coshf_cr.py
"""
import gen_sinhf_cr

if __name__ == '__main__':
    gen_sinhf_cr.gen('cosh')
