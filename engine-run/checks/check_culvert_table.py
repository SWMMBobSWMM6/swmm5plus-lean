"""Compare the 57-row culvert coefficient table in SWMM5+ culvert_elements.f90
with EPA SWMM 5.1.13 culvert.c (Params[]). Usage:
    python3 check_culvert_table.py path/to/culvert.c path/to/culvert_elements.f90
Prints any row that differs; prints 'all N rows match' otherwise."""
import re, sys
c = open(sys.argv[1]).read()
i = c.index('Params'); block = c[i:c.index('};', i)]
num = r'([0-9.]+)'
epa = [tuple(map(float, r)) for r in re.findall(r'\{\s*' + r'\s*,\s*'.join([num]*5) + r'\s*\}', block)]
f = open(sys.argv[2]).read()
s5 = {int(k): [float(x.replace('d0', '')) for x in v.split(',')]
      for k, v in re.findall(r'culvertValue\((\d+),:\)\s*=\s*\(/([^/]*)/\)', f)}
bad = 0
for k in sorted(s5):
    e, v = epa[k], s5[k][:5]          # EPA row 0 is a dummy row of zeros
    if any(abs(a - b) > 1e-12 for a, b in zip(e, v)):
        bad += 1; print(k, 'EPA', e, 'SWMM5+', v)
print('all %d rows match' % len(s5) if not bad else '%d rows differ' % bad)
