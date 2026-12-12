sub("utility/utility_allocate.f90", r"subcatchR\(:,:\) = nullvalueL", "subcatchR(:,:) = 0.0d0", "logical `nullvalueL` (.false.) assigned to a real array; Intel converts it to 0.0, written as 0.0d0")
sub("utility/utility_files.f90", r"(?m)^\s*use ifport\s*$", "    !% use ifport  (gfortran: getcwd is a GNU intrinsic)", "Intel `ifport` module removed; gfortran provides `getcwd` as an intrinsic")
sub("utility/utility_files.f90", r"inquire\s*\(\s*DIRECTORY\s*=\s*(.*?),\s*EXIST\s*=", r"inquire (FILE=trim(\1)//'/.',EXIST=", "Intel `inquire(DIRECTORY=...)` → `inquire(FILE=dir//'/.')`")
sub("initialization/discretization.f90", r"real\(min_elem_per_link,real\(8\)\)", "real(min_elem_per_link,8)", "`real(x, real(8))` (Intel accepted a REAL kind argument) → `real(x, 8)`")
sub("special_elements/orifice_elements.f90", r"real\(FlowDirection,real\(8\)\)", "real(FlowDirection,8)", "`real(x, real(8))` → `real(x, 8)`")
sub("timeloop/adjust.f90", r"where \(elemYN\(thisP,eYNcol\) == eYNvalue\)", "where (elemYN(thisP,eYNcol) .eqv. eYNvalue)", "logical compared with `==` (Intel extension) → `.eqv.`")
sub("special_elements/roadway_weir_elements.f90", r"(real\(8\), dimension\((\d+),(\d+)\) :: \w+ = )\(/(.*?)/\)", r"\1reshape((/\4/), [\2,\3])", "rank-1 constructor assigned to a rank-2 table (Intel reshapes column-major) → explicit `reshape`", flags=re.S)
sub("special_elements/control_hydraulics.f90", r"if \(success\)", "if (success == 1)", "integer `success` (0/1) used as a logical (Intel extension) → `success == 1`")
sub("special_elements/control_hydraulics.f90", r"if \(\(success\) \.and\.", "if ((success == 1) .and.", "integer used as a logical → `success == 1`")
OPS = {'and','or','not','eq','ne','lt','le','gt','ge','eqv','neqv','true','false'}
def dotfix(m):
    parts = m.group(0).split('.')
    out = parts[0]
    for i, p in enumerate(parts[1:]):
        if p.lower() in OPS: return m.group(0)
        out += '%' + p
    return out
for root, _, fs in os.walk(DST):
    for fn in fs:
        if not fn.endswith('.f90'): continue
        p = os.path.join(root, fn); s = open(p, errors='replace').read()
        s2, n = re.subn(r"\bsetting(?:\.[A-Za-z_]\w*)+(?=\s*[)=,\s])", dotfix, s)
        if s2 != s:
            open(p, 'w').write(s2); log.append(f"| `{os.path.relpath(p, DST)}` | {n} | Intel `.` component separator on `setting` → `%` |")
sub("timeloop/junction_lowlevel.f90", r"if \(bFixYN\(kk\) \.ne\. zeroI\)", "if (bFixYN(kk))", "logical compared with integer 0 (Intel: .true. /= 0) → the logical itself")
LOGCMP = [(r"(\b[\w%]+(?:\([^()]*\))?)\s*(?:\.eq\.|==)\s*\.false\.", r"(.not. \1)"),
          (r"(\b[\w%]+(?:\([^()]*\))?)\s*(?:\.eq\.|==)\s*\.true\.",  r"(\1)"),
          (r"(\b[\w%]+(?:\([^()]*\))?)\s*(?:\.ne\.|/=)\s*\.true\.",  r"(.not. \1)"),
          (r"(\b[\w%]+(?:\([^()]*\))?)\s*(?:\.ne\.|/=)\s*\.false\.", r"(\1)")]
for root, _, fs in os.walk(DST):
    for fn in fs:
        if not fn.endswith('.f90'): continue
        p = os.path.join(root, fn); lines = open(p, errors='replace').read().split('\n'); n = 0
        for i, L in enumerate(lines):
            code = L.split('!')[0]
            if "'" in code or '"' in code: continue
            for pat, rep in LOGCMP:
                L2, k = re.subn(pat, rep, lines[i]);
                if k: lines[i] = L2; n += k
        if n:
            open(p, 'w').write('\n'.join(lines)); log.append(f"| `{os.path.relpath(p, DST)}` | {n} | logical compared with `.eq./==/.ne.` to `.true./.false.` (Intel extension) → the logical or its `.not.` |")
sub("initialization/initialization.f90", r"(?m)^\s*use IFPORT\s*$", "    !% use IFPORT (unused under gfortran)", "Intel `IFPORT` module removed (nothing from it is used here)")
sub("initialization/initialization.f90", r"ierror = fseek\(thisUnit, file_loc, 0\)", "call fseek(thisUnit, file_loc, 0, ierror)", "Intel `fseek` function → GNU `fseek` subroutine")
sub("utility/utility_key_default.f90", r"BC%headI\(:,keylist\) = undefinedKey\n\s*BC%flowI\(:,keylist\) = undefinedKey",
    "if (allocated(BC%headI)) BC%headI(:,keylist) = undefinedKey\n        if (allocated(BC%flowI)) BC%flowI(:,keylist) = undefinedKey",
    "assignment to a possibly unallocated array (BC%headI/flowI are allocated only when N>0; non-conforming Fortran that Intel tolerates) → guarded with allocated()")
