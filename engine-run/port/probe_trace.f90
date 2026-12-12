!% Diagnostic trace for the Lean-findings engine check. Not part of SWMM5+.
!% Each routine writes at most NMAX lines per tag to probe_trace.txt.
module probe_trace
    implicit none
    integer, parameter :: NMAX = 60
    integer, save :: n17 = 0, nskip16 = 0, n15 = 0, n16 = 0, n14 = 0, e14 = -1, n13 = 0, n3 = 0, n4 = 0, n5 = 0, n12 = 0, n12b = 0, unitp = 0, ndry = 0
    real(8), save :: nextt17 = 0.d0, maxkept = 0.d0, lastd13 = -1.d0, lastd14 = -1.d0
    logical, save :: isopen = .false.
contains
    subroutine probe_open()
        if (.not. isopen) then
            open(newunit=unitp, file='probe_trace.txt', status='replace', action='write'); isopen = .true.
        end if
    end subroutine
    subroutine probe3(eIdx, setting, fulldepth, zcrest)
        integer, intent(in) :: eIdx
        real(8), intent(in) :: setting, fulldepth, zcrest
        call probe_open(); if (n3 >= NMAX) return; n3 = n3 + 1
        write(unitp,'(A,I6,3(A,ES14.6))') 'F3 weir elem', eIdx, ' setting', setting, ' EffFullDepth', fulldepth, ' Zcrest_after', zcrest
        flush(unitp)
    end subroutine
    subroutine probe4(eIdx, aoverl, critdepth)
        integer, intent(in) :: eIdx
        real(8), intent(in) :: aoverl, critdepth
        call probe_open(); if (n4 >= NMAX) return; n4 = n4 + 1
        write(unitp,'(A,I6,2(A,ES14.6))') 'F4 bottom orifice elem', eIdx, ' AoverL', aoverl, ' CriticalDepth', critdepth
        flush(unitp)
    end subroutine
    subroutine probe5(JMidx, V0, Vdelta, Qout, dt, p, Qnet_after, Vend_codeQ)
        integer, intent(in) :: JMidx
        real(8), intent(in) :: V0, Vdelta, Qout, dt, p, Qnet_after, Vend_codeQ
        call probe_open(); if (n5 >= NMAX) return; n5 = n5 + 1
        write(unitp,'(A,I6,7(A,ES12.4))') 'F5 drying JM', JMidx, ' V0', V0, ' Vdelta', Vdelta, ' Qout', Qout, &
            ' dt', dt, ' Qproportion', p, ' Qnet_returned', Qnet_after, ' V0+Qnet*dt', Vend_codeQ
        flush(unitp)
    end subroutine
    subroutine probe12(eIdx, headup, headdn, roadwidth, cd, flowrate)
        integer, intent(in) :: eIdx
        real(8), intent(in) :: headup, headdn, roadwidth, cd, flowrate
        call probe_open()
        if (headup <= 0.d0) then
            if (flowrate == 0.d0) return
            ndry = ndry + 1
            if (abs(flowrate) <= 1.25d0 * maxkept) return
            maxkept = abs(flowrate)
            if (n12 >= NMAX) return; n12 = n12 + 1
            write(unitp,'(A,I6,6(A,ES12.4))') 'F12 roadway DRY elem', eIdx, ' HeadUp', headup, ' HeadDn', headdn, &
                ' RoadWidth', roadwidth, ' cD', cd, ' Flowrate_kept', flowrate, ' dry calls so far', real(ndry,8)
        else
            if (n12b >= NMAX) return; n12b = n12b + 1
            write(unitp,'(A,I6,5(A,ES12.4))') 'F12 roadway WET elem', eIdx, ' HeadUp', headup, ' HeadDn', headdn, &
                ' RoadWidth', roadwidth, ' cD', cd, ' Flowrate', flowrate
        end if
        flush(unitp)
    end subroutine
    subroutine probe13(eIdx, depth, topwidth, ybot, rbot, breadth)
        integer, intent(in) :: eIdx
        real(8), intent(in) :: depth, topwidth, ybot, rbot, breadth
        real(8) :: ttrue
        call probe_open(); if (n13 >= NMAX) return
        if (depth <= 0.d0 .or. depth > ybot) return
        if (eIdx /= 5) return
        if (abs(depth - lastd13) <= 0.30d0 * max(lastd13, 1.d-6)) return
        lastd13 = depth
        n13 = n13 + 1
        ttrue = 2.d0 * sqrt(depth * (2.d0 * rbot - depth))
        write(unitp,'(A,I6,6(A,ES12.4))') 'F13 rect_round elem', eIdx, ' depth', depth, ' yBot', ybot, &
            ' rBot', rbot, ' BreadthMax', breadth, ' topwidth_code', topwidth, ' topwidth_true', ttrue
        flush(unitp)
    end subroutine
    subroutine probe14(eIdx, depth, topwidth, sed, fulldepth, breadth)
        integer, intent(in) :: eIdx
        real(8), intent(in) :: depth, topwidth, sed, fulldepth, breadth
        real(8) :: D, Y, ttrue
        call probe_open(); if (n14 >= NMAX) return
        if (e14 < 0) e14 = eIdx
        if (eIdx /= e14) return
        if (abs(depth - lastd14) <= 0.30d0 * max(lastd14, 1.d-6)) return
        lastd14 = depth; n14 = n14 + 1
        D = fulldepth + sed; Y = min(depth + sed, D)
        ttrue = 2.d0 * sqrt(Y * (D - Y))
        write(unitp,'(A,I6,6(A,ES12.4))') 'F14 filled_circular elem', eIdx, ' depth', depth, ' sediment', sed, &
            ' diameter', D, ' BreadthMax', breadth, ' topwidth_code', topwidth, ' topwidth_circle', ttrue
        flush(unitp)
    end subroutine
    subroutine probe15(bc_idx, t_in, t_last)
        integer, intent(in) :: bc_idx
        real(8), intent(in) :: t_in, t_last
        call probe_open(); if (n15 >= NMAX) return; n15 = n15 + 1
        write(unitp,'(A,I4,2(A,ES14.6))') 'F15 bc_fetch_flow refetch bc', bc_idx, ' new_inflow_time on entry', t_in, &
            ' last stored time', t_last
        flush(unitp)
    end subroutine
    subroutine probe16(nhead, qf, dep)
        !% called once per tl_limit_BChead_inflow_dt with every head-BC face flow;
        !% logs head BCs with inflow (Qface < 0) that the loop never reaches because an
        !% earlier head BC has Qface >= 0 and the loop exits.
        integer, intent(in) :: nhead
        real(8), intent(in) :: qf(:), dep(:)
        integer :: jj, kk
        logical :: blocked
        call probe_open()
        do jj = 1, nhead
            if (qf(jj) >= 0.d0) cycle
            blocked = .false.
            do kk = 1, jj - 1
                if (qf(kk) >= 0.d0) blocked = .true.
            end do
            if (.not. blocked) cycle
            nskip16 = nskip16 + 1
            if (n16 >= NMAX) cycle
            if (mod(nskip16, 200) /= 1) cycle
            n16 = n16 + 1
            write(unitp,'(A,I3,A,I3,3(A,ES12.4),A,I9)') 'F16 head BC', jj, ' of', nhead, ' has inflow Qface', qf(jj), &
                ' depth upstream', dep(jj), ' but BC 1 has Qface', qf(1), ' so the dt limiter never reaches it; skipped calls so far', nskip16
            flush(unitp)
        end do
    end subroutine
    subroutine probe17(tnow, q)
        real(8), intent(in) :: tnow, q
        call probe_open(); if (n17 >= NMAX) return
        if (tnow < nextt17) return
        nextt17 = nextt17 + 900.d0; n17 = n17 + 1
        write(unitp,'(A,F10.1,A,ES12.4)') 'F17 flow BC 1 at t =', tnow, ' s, value', q
        flush(unitp)
    end subroutine
end module probe_trace
