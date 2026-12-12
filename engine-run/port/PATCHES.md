# gfortran portability patches applied to SWMM5+ @ afd44de

Only Intel-extension syntax is rewritten; no numerical statement changes.

| File | Edits | Change |
|---|---|---|
| `definitions/define_settings.f90` | 4 | Intel `.` component separator → `%` |
| `utility/utility_allocate.f90` | 5 | Intel range constructor `(/a:b/)` → `irange(a,b)` |
| `utility/utility_allocate.f90` | 1 | `use gfortran_port` added for `irange` |
| `special_elements/control_hydraulics.f90` | 1 | Intel range constructor → `irange` |
| `special_elements/control_hydraulics.f90` | 1 | `use gfortran_port` added for `irange` |
| `utility/utility_allocate.f90` | 1 | logical `nullvalueL` (.false.) assigned to a real array; Intel converts it to 0.0, written as 0.0d0 |
| `utility/utility_files.f90` | 1 | Intel `ifport` module removed; gfortran provides `getcwd` as an intrinsic |
| `utility/utility_files.f90` | 4 | Intel `inquire(DIRECTORY=...)` → `inquire(FILE=dir//'/.')` |
| `initialization/discretization.f90` | 1 | `real(x, real(8))` (Intel accepted a REAL kind argument) → `real(x, 8)` |
| `special_elements/orifice_elements.f90` | 3 | `real(x, real(8))` → `real(x, 8)` |
| `timeloop/adjust.f90` | 1 | logical compared with `==` (Intel extension) → `.eqv.` |
| `special_elements/roadway_weir_elements.f90` | 6 | rank-1 constructor assigned to a rank-2 table (Intel reshapes column-major) → explicit `reshape` |
| `special_elements/control_hydraulics.f90` | 2 | integer `success` (0/1) used as a logical (Intel extension) → `success == 1` |
| `special_elements/control_hydraulics.f90` | 1 | integer used as a logical → `success == 1` |
| `timeloop/timeloop.f90` | 6 | Intel `.` component separator on `setting` → `%` |
| `timeloop/rk2_lowlevel.f90` | 2 | Intel `.` component separator on `setting` → `%` |
| `timeloop/adjust.f90` | 2 | Intel `.` component separator on `setting` → `%` |
| `definitions/define_keys.f90` | 1 | Intel `.` component separator on `setting` → `%` |
| `definitions/define_settings.f90` | 9 | Intel `.` component separator on `setting` → `%` |
| `geometry/geometry.f90` | 2 | Intel `.` component separator on `setting` → `%` |
| `utility/utility_allocate.f90` | 2 | Intel `.` component separator on `setting` → `%` |
| `utility/utility.f90` | 1 | Intel `.` component separator on `setting` → `%` |
| `utility/utility_files.f90` | 5 | Intel `.` component separator on `setting` → `%` |
| `main/output.f90` | 1 | Intel `.` component separator on `setting` → `%` |
| `initialization/ic_lowlevel.f90` | 6 | Intel `.` component separator on `setting` → `%` |
| `initialization/initial_condition.f90` | 2 | Intel `.` component separator on `setting` → `%` |
| `initialization/partitioning.f90` | 1 | Intel `.` component separator on `setting` → `%` |
| `initialization/BIPquick.f90` | 6 | Intel `.` component separator on `setting` → `%` |
| `initialization/discretization.f90` | 3 | Intel `.` component separator on `setting` → `%` |
| `initialization/initialization.f90` | 37 | Intel `.` component separator on `setting` → `%` |
| `timeloop/junction_lowlevel.f90` | 1 | logical compared with integer 0 (Intel: .true. /= 0) → the logical itself |
| `timeloop/junction_lowlevel.f90` | 1 | logical compared with `.eq./==/.ne.` to `.true./.false.` (Intel extension) → the logical or its `.not.` |
| `main/output.f90` | 1 | logical compared with `.eq./==/.ne.` to `.true./.false.` (Intel extension) → the logical or its `.not.` |
| `initialization/initialization.f90` | 1 | Intel `IFPORT` module removed (nothing from it is used here) |
| `initialization/initialization.f90` | 1 | Intel `fseek` function → GNU `fseek` subroutine |
| `utility/utility_key_default.f90` | 1 | assignment to a possibly unallocated array (BC%headI/flowI are allocated only when N>0; non-conforming Fortran that Intel tolerates) → guarded with allocated() |
| `special_elements/orifice_elements.f90` | 1 | `use probe_trace` added for `irange` |
| `special_elements/orifice_elements.f90` | 1 | PROBE: trace bottom-orifice AoverL and CriticalDepth |
| `special_elements/weir_elements.f90` | 1 | `use probe_trace` added for `irange` |
| `special_elements/weir_elements.f90` | 1 | PROBE: trace the stored weir crest after each raise |
| `timeloop/junction_lowlevel.f90` | 1 | `use probe_trace` added for `irange` |
| `timeloop/junction_lowlevel.f90` | 1 | PROBE: trace each drying fix that adjusts flows |
| `interface/interface.f90` | 1 | PROBE-ONLY FIX for finding 10: do not re-increment the stored action location on the failing call that ends a rule |
| `special_elements/roadway_weir_elements.f90` | 1 | `use probe_trace` added for `irange` |
| `special_elements/roadway_weir_elements.f90` | 1 | PROBE: trace roadway weir head, coefficient and flow (including dry calls) |
| `geometry/rectangular_round_conduit.f90` | 1 | `use probe_trace` added for `irange` |
| `geometry/rectangular_round_conduit.f90` | 1 | PROBE: trace rect_round top width in the bottom arc next to the true chord width |
| `geometry/filled_circular_conduit.f90` | 1 | `use probe_trace` added for `irange` |
| `geometry/filled_circular_conduit.f90` | 1 | PROBE: trace filled_circular top width next to the circle chord width |
| `timeloop/boundary_conditions.f90` | 1 | `use probe_trace` added for `irange` |
| `timeloop/boundary_conditions.f90` | 1 | PROBE: trace the value new_inflow_time holds when a flow BC is re-fetched |
| `timeloop/timeloop.f90` | 1 | `use probe_trace` added for `irange` |
| `timeloop/timeloop.f90` | 1 | PROBE: trace head BCs with inflow that the head-inflow dt limiter skips after an early exit |
| `timeloop/boundary_conditions.f90` | 1 | PROBE: trace flow BC 1 every 15 minutes of model time |
| `geometry/storage_geometry.f90` | 1 | `use probe_trace` added for `irange` |
| `geometry/storage_geometry.f90` | 1 | PROBE: trace functional storage depth from volume |
| `geometry/irregular_channel.f90` | 1 | `use probe_trace` added for `irange` |
| `geometry/irregular_channel.f90` | 1 | PROBE: trace irregular hydraulic radius next to the hydraulic-radius table value |
| `geometry/irregular_channel.f90` | 1 | PROBE: trace irregular top width for overfull elements |
