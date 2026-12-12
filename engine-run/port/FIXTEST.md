# Fix tests (not part of the probe build)

These edits were applied by hand to a copy of the probe sources to check that a finding's cause is the one named. They are not in `tools/patch_probe.py`.

| Finding | File | Edit | Result |
|---|---|---|---|
| 13 | `initialization/ic_lowlevel.f90` (filled circular block) | In the `bottomHydRadius` lookup, `fullHydRadius(mm)` → `elemSGR(mm,esgr_Filled_Circular_TotalPipeHydRadius)` | 1.0 m pipes with 0.6 m and 0.8 m of sediment start and run every step; without it they stop at crash point 698731 |
| 14 | `geometry/filled_circular_conduit.f90`, `geometry/geometry_lowlevel.f90` | Top width multiplied by `esgr_Filled_Circular_TotalPipeDiameter` instead of `er_BreadthMax` | Not needed for start-up; the trace without it shows the top width at 0.80 of the circle's for 0.8 m of sediment |
| 15 | `timeloop/boundary_conditions.f90` (bc_fetch_flow) | On a re-fetch, `new_inflow_time = BC%flowTimeseries(bc_idx, 1, brts_time)` after the last value is copied down | `dwf_free.inp` runs all 12 hours instead of stopping at 10800 s |
