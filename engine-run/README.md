# Running SWMM5+ under gfortran, and the probe build

SWMM5+ (CIMM-ORG/SWMM5plus-1 @ afd44de) officially needs Intel ifx with distributed coarrays and HDF5. These scripts build it with gfortran 13, single-image coarrays and the distribution's HDF5, so the Lean findings can be checked in full runs.

## Build

The scripts read two environment variables: `SRC`, the SWMM5+ checkout (default `~/swmm5plus`), and `BUILD`, the build folder holding `tools/`, `port/`, the object folders and `libswmm5.so` (default `~/s5pbuild`). Copy this folder's `tools/` and `port/` into `BUILD` first. The fix tests in `port/FIXTEST.md` were hand edits and are not scripted.

1. Dependencies: `gfortran`, `libhdf5-dev`. Then EPA SWMM 5.1.13 (`git clone` the USEPA repo, `git checkout v5.1.13`) and json-fortran at commit `3ab8f98`, both as the SWMM5+ CMake file fetches them.
2. `libswmm5.so`: EPA `src/*.c` except `main.c`, plus SWMM5+'s `interface/api*.{c,h}`, with `add_to_controls.c`, `add_to_funcs.h`, `add_to_lid.c` and `add_to_lid.h` appended to their EPA counterparts. Compile with `gcc -O2 -fPIC -fcommon -shared ... -lm -lpthread`.
3. `python3 tools/patch.py` copies the SWMM5+ tree and applies the portability edits listed in `port/PATCHES.md`. These rewrite Intel-only syntax and change no numerical statement.
4. `tools/order.py` puts the sources in module-dependency order, and `tools/build.sh` compiles them with `-fcoarray=single -ffree-line-length-none -fallow-argument-mismatch -cpp`. Link with `-lhdf5hl_fortran -lhdf5_hl -lhdf5_fortran -lhdf5 -ldl`.
5. Run: put `libswmm5.so` in `build/` under the run folder, then `SWMM5p -i model.inp`.

**Probe build:** `PROBE=1 DST=.../srcprobe python3 tools/patch.py` also applies `tools/patch_probe.py`. That adds read-only trace calls (`port/probe_trace.f90`) at the lines behind findings 3, 4, 5, 11, 12, 14, 15, 18, 19, 21 and 22, and one labelled fix for finding 10. That fix is needed so a model with a control rule can start. It writes `probe_trace.txt` in the run folder.

**Known limitation:** under gfortran every run aborts in the HDF5 static-dataset writer during finalisation (`output.f90` 4760), after the last time step. Not investigated. The traces do not depend on it.

## Evidence (traces/)

| File | Model | Shows |
|---|---|---|
| `f3_weir_half_open_trace.txt` | `weir_half_open.inp` (extran4 test model plus one rule: weir 90010 setting 0.5) | Finding 3: the stored crest rises 0.75 m per call, 114.90 → 115.65 → … past the 117.90 m crown |
| `f4_f5_extran3_bottom_orifice_trace.txt` | `extran3_bottom_orifice.inp` (SWMM5+ test set) | Finding 4: `AoverL = 4.685e-310` on every call. Finding 5: the drying fix at junction 130 with `Qproportion = 0.81` (correct value 0.19) and negative projected volumes |
| `f10_controls_startup_unfixed.log` | `weir_half_open.inp`, plain build | Finding 10: `action point 11` / `CODE ERROR action point does not match link indexes` |
| `f12_extran4_roadway_trace.txt` | `extran4_roadway.inp` (SWMM5+ test set) | Finding 11: dry calls (`HeadUp < 0`) keep a non-zero flow |
| `finding12_rect_round_topwidth_trace.txt` | `rect_round.inp` (two RECT_ROUND conduits, 1.0 m wide, 0.625 m bottom radius, SI) | Finding 12: coded top width 0.59–0.63 of the true chord in the rounded bottom |
| `finding13_filled_circular_startup.txt` | `filled_circular_sed0.8.inp` with the sediment depth set to 0.3–0.8 m | Finding 13: sediment above the midpoint stops at crash point 698731; with the fix in `port/FIXTEST.md` all run |
| `finding14_filled_circular_topwidth_trace.txt` | same model, 0.8 m of sediment, finding 13 fix only | Finding 14: coded top width 0.800 of the circle's |
| `finding15_bc_refetch_trace.txt` | `dwf_free.inp` with `settings.json` (4 BC time slots) | Finding 15: `new_inflow_time` is 7e-313 (NaN under `-finit-real=snan`) on re-fetch; the table runs backwards and the run stops at 10800 s; with the fix it runs 12 h |
| `finding16_head_bc_bounds.txt` | `two_tide_outfalls.inp`, `boundary_conditions.f90` with `-fcheck=bounds` | Finding 16: index 2 of `bc%flowtimeseries` above its bound of 1 |
| `finding17_bcinflow_shape.txt` | `two_tide_outfalls.inp`, `timeloop.f90` with `-fcheck=bounds` | Finding 17: array bound mismatch `elemr` (42/1) |
| `finding18_head_limiter_exit_trace.txt` | `two_tide_outfalls.inp` | Finding 18: outfall 2 flows back in but the limiter never reaches it |
| `finding19_dwf_pattern_trace.txt` | `dwf_pattern.inp`, `dwf_pattern_second.inp` | Finding 19: the hourly pattern is ignored when it is the first pattern in the file |
| `finding21_functional_storage_trace.txt` | `func_storage.inp`, `func_storage_exp0.inp` | Finding 21: a 100 m² constant-area storage written with exponent 1 reports 3.000 m (full) while holding 0.1–1.8 mm |
| `finding22_irregular_trace.txt` | `irregular_inbank.inp`, `irregular_overfull.inp` | Finding 22: coded hydraulic radius against the hydraulic-radius table, and the overfull top width |

The test models' `[FILES] SAVE Outflows` line points at a Windows `D:\` path that overflows a buffer in the 5.1.13 reader, so it was deleted from the run copies. It has no hydraulic effect.
