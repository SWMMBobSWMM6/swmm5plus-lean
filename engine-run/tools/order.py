import re, sys, os, glob
files = sys.argv[1:]
mods = {}; uses = {}
for f in files:
    txt = open(f, errors='replace').read().lower()
    for m in re.findall(r'^\s*module\s+(\w+)\s*$', txt, re.M):
        if m != 'procedure': mods[m] = f
    uses[f] = set(re.findall(r'^\s*use\s*(?:,\s*\w+\s*::)?\s*(\w+)', txt, re.M))
order, seen = [], set()
def visit(f, stack=()):
    if f in seen: return
    if f in stack: return
    for u in uses[f]:
        if u in mods and mods[u] != f: visit(mods[u], stack + (f,))
    seen.add(f); order.append(f)
for f in files: visit(f)
print("\n".join(order))
