#!/usr/bin/env python3
"""Write `Mathri/Atan/F32/CR/CellPoly/AcosGen.lean`, the instance of `mathri_acosf_cr`: see
`tools/gen_asinf_cr.py`, which writes it.

    python tools/gen_acosf_cr.py [C]
"""
import sys
import gen_asinf_cr

if __name__ == '__main__':
    sys.argv[1:] = ['acosf'] + sys.argv[1:]
    gen_asinf_cr.main()
