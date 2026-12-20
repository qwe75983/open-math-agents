"""Recheck the archived Lean modules using an existing, matching Lake environment."""
import graphlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


def main():
    root = Path(__file__).resolve().parent
    sources = [root / "FourExclusions.lean", *sorted((root / "progress").glob("*.lean"))]
    modules = {p.stem: p for p in sources}
    dependencies = {}
    for name, path in modules.items():
        imports = re.findall(r"^import (\w+)", path.read_text(encoding="utf-8"), re.M)
        dependencies[name] = [s for s in imports if s != "Mathlib"]

    libraries = [str(Path(x).resolve()) for x in os.environ.get("LEAN_PATH", "").split(os.pathsep) if x]
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *libraries]))
        for name in graphlib.TopologicalSorter(dependencies).static_order():
            path = modules[name]
            print(f"Checking {path.name}", flush=True)
            subprocess.run(
                ["lean", "-j", "2", "-M", "10500", "-o", str(Path(tmp) / (name + ".olean")), path.name],
                cwd=path.parent,
                env=env,
                check=True,
            )
    print(f"Compiled {len(modules)} files.")


if __name__ == "__main__":
    main()
