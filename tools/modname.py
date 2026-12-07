"""The Lean module of a certified function, from its C name (the layout of CLAUDE.md, "Module layout").

    mathri_<func>_<prec>[_<suffix>...]  ->  Mathri.<Func>.<F32|F64>.<PREC>.Gen<Suffix>

`<func>` is an ISO C name (`sin`, `sinf`, ...): the trailing `f` selects binary32. `<prec>` is `cr` or
`p<n>`. Each suffix word is capitalized: `mathri_sinf_p3_m256` -> `Mathri.Sin.F32.P3.GenM256`,
`mathri_sin_cr_acc` -> `Mathri.Sin.F64.CR.GenAcc`, `mathri_sin_cr` -> `Mathri.Sin.F64.CR.Gen`.
"""
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FAMILIES = {'sin': 'Sin', 'cos': 'Cos', 'tan': 'Tan', 'sinpi': 'Pi', 'cospi': 'Pi', 'tanpi': 'Pi'}


def instance_module(name):
    """The module name, with the `Mathri.` prefix."""
    words = name.split('_')
    assert words[0] == 'mathri' and len(words) >= 3, name
    func, prec, suffix = words[1], words[2], words[3:]
    fmt = 'F64'
    if func not in FAMILIES and func.endswith('f') and func[:-1] in FAMILIES:
        func, fmt = func[:-1], 'F32'
    prec = 'CR' if prec == 'cr' else prec.upper()
    assert prec == 'CR' or (prec[0] == 'P' and prec[1:].isdigit()), name
    return '.'.join(['Mathri', FAMILIES[func], fmt, prec, 'Gen' + ''.join(w.capitalize() for w in suffix)])


def module_path(module):
    """The absolute path of a module's source file."""
    return os.path.join(ROOT, *module.split('.')) + '.lean'
