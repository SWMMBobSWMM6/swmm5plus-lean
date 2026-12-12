# Diagnostic calls added only to the PROBE build (see port/probe_trace.f90). No computation changes.
add_use("special_elements/orifice_elements.f90", "probe_trace")
sub("special_elements/orifice_elements.f90", r"(\n(\s*)CriticalDepth = DischargeCoeff / SharpCrestedWeirCoeff \* AoverL\s*\n)",
    r"\1\2call probe4(eIdx, AoverL, CriticalDepth)\n", "PROBE: trace bottom-orifice AoverL and CriticalDepth")
add_use("special_elements/weir_elements.f90", "probe_trace")
sub("special_elements/weir_elements.f90", r"(\n(\s*)Zcrest = Zcrest \+ \(oneR - CurrentSetting\) \* EffectiveFullDepth\s*\n)",
    r"\1\2call probe3(eIdx, CurrentSetting, EffectiveFullDepth, Zcrest)\n", "PROBE: trace the stored weir crest after each raise")
add_use("timeloop/junction_lowlevel.f90", "probe_trace")
sub("timeloop/junction_lowlevel.f90", r"(\n(\s*)end subroutine lljunction_main_dryingfix)",
    r"\n        call probe5(JMidx, elemR(JMidx,er_Volume_N0), Vdelta, Qout, dt, Qproportion, Qnet, elemR(JMidx,er_Volume_N0) + Qnet*dt)\1",
    "PROBE: trace each drying fix that adjusts flows")
sub("interface/interface.f90", r"if \(location \.ne\. nullvalueI\) location = location \+ 1",
    "if ((success == 1) .and. (location .ne. nullvalueI)) location = location + 1",
    "PROBE-ONLY FIX for finding 10: do not re-increment the stored action location on the failing call that ends a rule")
add_use("special_elements/roadway_weir_elements.f90", "probe_trace")
sub("special_elements/roadway_weir_elements.f90", r"(\n\s*end subroutine roadway_weir_flow)",
    r"\n        call probe12(eIdx, HeadUp, HeadDn, RoadWidth, cD, Flowrate)\1", "PROBE: trace roadway weir head, coefficient and flow (including dry calls)")
add_use("geometry/rectangular_round_conduit.f90", "probe_trace")
sub("geometry/rectangular_round_conduit.f90", r"(\n(\s*)end subroutine rect_round_topwidth_from_depth)",
    r"\n        block\n            integer :: kk\n            do kk = 1, size(thisP)\n                call probe13(thisP(kk), depth(thisP(kk)), topwidth(thisP(kk)), yBot(thisP(kk)), elemSGR(thisP(kk),esgr_Rectangular_Round_Rbot), breadth(thisP(kk)))\n            end do\n        end block\1",
    "PROBE: trace rect_round top width in the bottom arc next to the true chord width")
add_use("geometry/filled_circular_conduit.f90", "probe_trace")
sub("geometry/filled_circular_conduit.f90", r"(\n(\s*)end subroutine filled_circular_topwidth_from_depth)",
    r"\n        block\n            integer :: kk\n            do kk = 1, size(thisP)\n                call probe14(thisP(kk), depth(thisP(kk)), topwidth(thisP(kk)), Ybottom(thisP(kk)), fullDepth(thisP(kk)), breadthMax(thisP(kk)))\n            end do\n        end block\1",
    "PROBE: trace filled_circular top width next to the circle chord width")
add_use("timeloop/boundary_conditions.f90", "probe_trace")
sub("timeloop/boundary_conditions.f90", r"(\n(\s*)!% --- on subsequent fetches we set the last value as the new first value\n)",
    r"\1\2call probe15(bc_idx, new_inflow_time, BC%flowTimeseries(bc_idx, NN, brts_time))\n",
    "PROBE: trace the value new_inflow_time holds when a flow BC is re-fetched", count=1)
add_use("timeloop/timeloop.f90", "probe_trace")
sub("timeloop/timeloop.f90", r"(\n(\s*)do ii=1, N_headBCnode\n(\s*)!% --- face index)",
    r"\n\2if (N_headBCnode > 0) call probe16(N_headBCnode, faceR(BC%headI(1:N_headBCnode,bi_face_idx),fr_Flowrate), elemR(faceI(BC%headI(1:N_headBCnode,bi_face_idx),fi_Melem_uL),er_Depth))\1",
    "PROBE: trace head BCs with inflow that the head-inflow dt limiter skips after an early exit")
sub("timeloop/boundary_conditions.f90", r"(\n(\s*)flowValue\(ii\) = abs\(max\(flowValue\(ii\),zeroR\)\)\n)",
    r"\1\2if (ii == 1) call probe17(tnow, flowValue(ii))\n", "PROBE: trace flow BC 1 every 15 minutes of model time")
add_use("geometry/storage_geometry.f90", "probe_trace")
sub("geometry/storage_geometry.f90", r"(\n(\s*)depth = min\(depth,fulldepth\)\n\n(\s*)end do\n\n(\s*)end subroutine storage_functional_depth_from_volume)",
    r"\n\2depth = min(depth,fulldepth)\n\2call probe18(thisP(ii), volume, depth, fulldepth, aConst, aCoeff, aExpon)\n\n\3end do\n\n\4end subroutine storage_functional_depth_from_volume",
    "PROBE: trace functional storage depth from volume")
add_use("geometry/irregular_channel.f90", "probe_trace")
sub("geometry/irregular_channel.f90", r"(\n(\s*)!% --- limit small hydradius by zero value\n)",
    r"\n\2block\n\2    integer :: kk\n\2    do kk = 1, size(thisP)\n\2        call probe19(thisP(kk), depth(thisP(kk)), fulldepth(thisP(kk)), hydradius(thisP(kk)), irregular_geometry_from_depth_singular(thisP(kk), tt_hydradius, depth(thisP(kk)), transectR(tidx(thisP(kk)),tr_hydRadiusFull), 0.d0), irregular_geometry_from_depth_singular(thisP(kk), tt_width, depth(thisP(kk)), oneR, 0.d0))\n\2    end do\n\2end block\1",
    "PROBE: trace irregular hydraulic radius next to the hydraulic-radius table value", count=1)
sub("geometry/irregular_channel.f90", r"(\n(\s*)topwidth\(thisP\) = llgeo_openchannel_depth_above_full_pure\(thisP\)\n(\s*)endwhere\n)",
    r"\1\2block\n\2    integer :: kk\n\2    do kk = 1, size(thisP)\n\2        if (volume(thisP(kk)) >= fullvolume(thisP(kk))) call probe20(thisP(kk), depth(thisP(kk)), fulldepth(thisP(kk)), topwidth(thisP(kk)), elemR(thisP(kk),er_BreadthMax))\n\2    end do\n\2end block\n",
    "PROBE: trace irregular top width for overfull elements")
