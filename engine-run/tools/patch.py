# Portability patches only: Intel-Fortran extensions rewritten in standard Fortran.
# No numerical statement is changed. Every edit is logged to port/PATCHES.md.
import re, shutil, os, sys
BUILD = os.environ.get("BUILD", os.path.expanduser("~/s5pbuild"))
SRC = os.environ.get("SRC", os.path.expanduser("~/swmm5plus")); DST = os.environ.get("DST", BUILD + "/src")
if os.path.exists(DST): shutil.rmtree(DST)
shutil.copytree(SRC, DST, ignore=shutil.ignore_patterns('.git', 'jsonf', 'test_cases'))
log = []
def sub(rel, pattern, repl, why, count=0, flags=0):
    p = os.path.join(DST, rel); s = open(p, errors='replace').read()
    s2, n = re.subn(pattern, repl, s, count=count, flags=flags)
    if n == 0: print("NO MATCH", rel, pattern); sys.exit(1)
    open(p, 'w').write(s2); log.append(f"| `{rel}` | {n} | {why} |")
def add_use(rel, modname="gfortran_port"):
    p = os.path.join(DST, rel); s = open(p).read()
    s2, n = re.subn(r'(?im)^(\s*module\s+(?!procedure)\w+\s*\n)', r'\1    use ' + modname + '\n', s, count=1)
    open(p, 'w').write(s2); log.append(f"| `{rel}` | 1 | `use {modname}` added for `irange` |")
sub("definitions/define_settings.f90", r"Report\.TimeInterval", "Report%TimeInterval", "Intel `.` component separator → `%`")
sub("utility/utility_allocate.f90", r"\(/\s*([^/:]+?)\s*:\s*([^/]+?)\s*/\)", r"irange(\1, \2)", "Intel range constructor `(/a:b/)` → `irange(a,b)`")
add_use("utility/utility_allocate.f90")
sub("special_elements/control_hydraulics.f90", r"\(/\s*1:N_ActionPoint\s*/\)", "irange(1, N_ActionPoint)", "Intel range constructor → `irange`")
add_use("special_elements/control_hydraulics.f90")
# EXTRA PATCHES APPENDED BELOW
exec(open(BUILD + "/tools/patch_extra.py").read())
if os.environ.get("PROBE") == "1":
    exec(open(BUILD + "/tools/patch_probe.py").read())
open(BUILD + "/port/PATCHES.md", "w").write(
"# gfortran portability patches applied to SWMM5+ @ afd44de\n\nOnly Intel-extension syntax is rewritten; no numerical statement changes.\n\n| File | Edits | Change |\n|---|---|---|\n" + "\n".join(log) + "\n")
print("patched", len(log))
