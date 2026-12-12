! Probe 2: face flowrate limiter (face.f90 1938-1971) and junction conservation fix
! (junction_lowlevel.f90 1395-1731), lines copied from CIMM-ORG/SWMM5plus-1 @ afd44de.
program probe2
    implicit none
    real(8), parameter :: zeroR = 0.d0
    real(8) :: dt, V0, Qlat, fFlow(2), MaxDn(2), MaxUp(2), V1, LocalVolumeFactor
    real(8) :: lvf(3) = [0.49d0, 0.50d0, 0.60d0]
    integer :: i, kk
    ! junction
    real(8) :: branchsign(3) = [1.d0, 1.d0, -1.d0], Q(3), areaQ(3), dQ(3)
    real(8) :: Qoverflow, Qstorage, Qlateral, resid, Ain, Aout, Astorage, AoutOverflow, dQoverflow

    print *, '--- 1. Limiter: element of V0 = 1 m3, dt = 1 s, Qlat = 0, draining through both faces ---'
    dt = 1.d0; V0 = 1.d0; Qlat = 0.d0
    do i = 1, 3
        LocalVolumeFactor = lvf(i)
        ! face 1 = upstream face of the element (element is edn there): reverse flow -5 m3/s
        ! face 2 = downstream face (element is eup there): forward flow +5 m3/s
        fFlow = [-5.d0, 5.d0]
        MaxDn(1) = 1.d30   ! from the upstream neighbour, not binding
        MaxUp(1) = LocalVolumeFactor * (Qlat + V0 / dt)
        MaxDn(2) = LocalVolumeFactor * (Qlat + V0 / dt)
        MaxUp(2) = 1.d30
        where (fFlow > MaxDn)
            fFlow = MaxDn
        endwhere
        where (fFlow < - MaxUp)
            fFLow = -MaxUp
        endwhere
        V1 = V0 + 1.0d0 * dt * (fFlow(1) - fFlow(2) + Qlat)   ! rk2_lowlevel.f90 63 and 92, crk(2)=1
        print '(A,F5.2,A,2F8.3,A,F8.3)', ' LVF=', LocalVolumeFactor, '  limited Q up,dn =', fFlow, '  V1 =', V1
    end do

    print *, '--- 2. Junction conservation fix, three branches + overflow ---'
    Q = [3.d0, 2.d0, 4.d0]           ! two inflows (sign +1), one outflow (sign -1)
    areaQ = [1.d0, 1.d0, 2.d0]
    Qoverflow = -0.3d0; AoutOverflow = 0.5d0
    Qstorage = 0.4d0; Qlateral = 0.d0; Astorage = 4.d0
    resid = sum(branchsign*Q) + Qoverflow - Qstorage + Qlateral
    print '(A,ES12.4)', ' residual before =', resid
    Ain = 0.d0; Aout = AoutOverflow
    do kk = 1, 3
        if (branchsign(kk) * Q(kk) > zeroR) then
            Ain = Ain + areaQ(kk)
        else
            Aout = Aout + areaQ(kk)
        end if
    end do
    do kk = 1, 3
        dQ(kk) = - resid * branchsign(kk) * areaQ(kk) / (Ain + Aout + Astorage)
    end do
    dQoverflow =  - resid * AoutOverflow / (Ain + Aout + Astorage)
    Qstorage = Qstorage + resid *  Astorage / (Ain + Aout + Astorage)
    Q = Q + dQ
    Qoverflow = Qoverflow + dQoverflow
    resid = sum(branchsign*Q) + Qoverflow - Qstorage + Qlateral
    print '(A,ES12.4)', ' residual after  =', resid
    print '(A,3F10.6,A,F10.6,A,F10.6)', ' Q =', Q, '  Qoverflow =', Qoverflow, '  Qstorage =', Qstorage
end program probe2
