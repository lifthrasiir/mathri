"""The directories of the Python modules under tools/: `import toolpath` appends them to `sys.path`, so that a script
imports any module by its name alone. No two modules outside the packages (gammainc64, m4cyc, ...) share a name."""
import sys
from pathlib import Path

_TOOLS = Path(__file__).resolve().parent
for _d in (_TOOLS, *sorted(p for p in (_TOOLS / 'gen').iterdir() if p.is_dir())):
    if str(_d) not in sys.path:
        sys.path.append(str(_d))
