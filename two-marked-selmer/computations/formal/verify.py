"""Run the exact and finite companion checks with the Python standard library."""
import sys
import runpy
from pathlib import Path

if not __debug__:
    raise RuntimeError("Re-run without -O or PYTHONOPTIMIZE")
if sys.version_info < (3, 10):
    raise RuntimeError("Use Python 3.10 or newer")

import finite
import identities
import margins
import packing_constants


def main():
    identities.verify_algebra()
    packing_constants.main()
    margins.verify_margins()
    finite.verify_finite()
    for program in ("dual_contact.py", "endpoint_cosets.py"):
        runpy.run_path(str(Path(__file__).with_name(program)), run_name="__main__")
    print("All algebraic identities, exponent comparisons and finite examples passed.")


if __name__ == "__main__":
    main()
