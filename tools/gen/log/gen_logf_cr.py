#!/usr/bin/env python3
"""Write `Mathri/Log/F32/CR/CellPoly/Gen.lean`: the instance of `mathri_logf_cr` with one
polynomial (docs/cellpoly.md, docs/logf.md), correctly rounded in every rounding mode under
`Mathri.TMD.logf_cell` (`Mathri.Log.F32.CR.CellPoly.Spec`), from `tools/cellpoly/generated/logf.c`.

The kernel is that of `mathri_log2f_cr` times `LN2 = RN(log 2)`; `tools/gen/log/gen_log2f_cr.py` does the
work, with the factor `LN2` in the rational check of the inputs near the grid.

    python tools/gen/log/gen_logf_cr.py [C]    # writes Mathri/Log/F32/CR/CellPoly/Gen.lean
"""
from gen_log2f_cr import main

if __name__ == '__main__':
    main('logf')
