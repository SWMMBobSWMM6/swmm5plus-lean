#!/bin/bash
# Compile SWMM5+ with gfortran in single-image coarray mode, in module dependency order.
cd "${BUILD:-$HOME/s5pbuild}"
FLAGS="-O1 -g -fcoarray=single -ffree-line-length-none -fallow-argument-mismatch -cpp -I/usr/include/hdf5/serial -Jobj -Iobj -Ijsonf/src -fbacktrace $EXTRA"
fail=0
while read f; do
  o=obj/$(basename "$f").o
  if [ -f "$o" ] && [ "$o" -nt "$f" ]; then continue; fi
  if ! gfortran $FLAGS -c "$f" -o "$o" 2> obj/last_err.txt; then
     echo "FAILED: $f"; head -40 obj/last_err.txt; fail=1; break
  fi
done < order.txt
exit $fail
