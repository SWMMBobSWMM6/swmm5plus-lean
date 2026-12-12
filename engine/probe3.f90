! Probe 3: weirs, orifices and the junction drying fix. Lines copied from
! CIMM-ORG/SWMM5plus-1 @ afd44de (array subscripts dropped, pointers replaced by scalars).
program probe3
    implicit none
    real(8), parameter :: zeroR = 0.d0, oneR = 1.d0, twoR = 2.d0, tenR = 10.d0, onehalfR = 0.5d0
    real(8) :: Zcrest, Zcrest0, Zcrown, CurrentSetting, FullDepth, EffectiveFullDepth, Head
    real(8) :: EffectiveHeadDelta, Flowrate, CrestLength, RectangularBreadth, CoeffRectangular
    real(8) :: WeirContractionFactor, WeirExponent, h, q0, q1, delta, D, r, Hd, Qw, Qo, grav
    real(8) :: WeirCrestExponent, hs(4) = [1.d0, 3.d0, 4.d0, 4.9d0]
    integer :: EndContractions, FlowDirection, call
    ! drying fix
    real(8) :: V0, Qnet, dt, Vzero, Vdelta, Qout, Qproportion, Qbranch, branchsign

    print *, '--- 1. Weir crest, weir_elements.f90 356, called repeatedly with setting = 0.5 ---'
    Zcrest0 = 10.d0; Zcrest = Zcrest0; FullDepth = 1.d0; Zcrown = Zcrest0 + FullDepth
    CurrentSetting = 0.5d0
    EffectiveFullDepth = FullDepth * CurrentSetting          ! weir_set_setting
    Head = 10.9d0
    do call = 1, 6
        Zcrest = Zcrest + (oneR - CurrentSetting) * EffectiveFullDepth
        if (Head <= Zcrest) then
            EffectiveHeadDelta = zeroR
        else
            EffectiveHeadDelta = Head - Zcrest
        end if
        print '(A,I2,A,F8.4,A,F8.4)', ' call', call, '  Zcrest =', Zcrest, '  EffectiveHeadDelta =', EffectiveHeadDelta
    end do
    print '(A,F8.4)', ' EPA SWMM 5.2.4 (link.c 2255, local hcrest, every call): ', Zcrest0 + (oneR - CurrentSetting) * FullDepth

    print *, '--- 2. Contracted transverse weir, finite-difference dQ/dH, delta = 0.01 m ---'
    RectangularBreadth = 1.d0; WeirContractionFactor = 0.1d0; EndContractions = 2
    CoeffRectangular = 1.84d0; WeirExponent = 1.5d0; FlowDirection = 1; delta = 0.01d0
    do call = 1, 4
        h = hs(call)
        EffectiveHeadDelta = h
        CrestLength = max(zeroR, RectangularBreadth - WeirContractionFactor * real(EndContractions,8) * EffectiveHeadDelta)
        q0 = real(FlowDirection,8) * CrestLength * CoeffRectangular  * (EffectiveHeadDelta ** WeirExponent)
        EffectiveHeadDelta = h + delta
        CrestLength = max(zeroR, RectangularBreadth - WeirContractionFactor * real(EndContractions,8) * EffectiveHeadDelta)
        q1 = real(FlowDirection,8) * CrestLength * CoeffRectangular  * (EffectiveHeadDelta ** WeirExponent)
        print '(A,F5.2,A,F9.5,A,F9.5)', ' head', h, ' m   Q =', q0, '   dQ/dH =', (q1 - q0) / delta
    end do

    print *, '--- 3. Side orifice across the crown, tailwater r = 0.9801 of the opening ---'
    grav = 9.81d0; D = 1.d0; Zcrest = 0.d0; r = 0.9801d0; Hd = Zcrest + r*D
    ! just below the crown: weir regime with Villemonte (orifice_flow, orifice_submergence_correction)
    Head = Zcrest + D - 1.d-9
    Qw = sqrt(twoR*grav*(D/twoR)) * (((Head - Zcrest)/D) ** 1.5d0)
    Qw = Qw * ((oneR - (((Hd - Zcrest)/(Head - Zcrest)) ** 1.5d0)) ** 0.385d0)
    ! just above the crown: orifice regime, EffectiveHeadDelta = Head - NominalDsHead (Hd >= Zmidpt)
    Head = Zcrest + D + 1.d-9
    Qo = sqrt(twoR*grav) * sqrt(Head - Hd)
    print '(A,F9.5,A,F9.5,A,F7.2,A)', ' Q just below crown =', Qw, '   just above =', Qo, &
        '   change =', 100.d0*(Qo-Qw)/Qw, ' %   (units of Cd*A)'

    print *, '--- 4. Side-flow weir, flap gate branch drops the crest exponent ---'
    CrestLength = 4.d0; WeirCrestExponent = 0.83d0; WeirExponent = 1.67d0; EffectiveHeadDelta = 0.3d0
    q0 = real(FlowDirection,8) * (CrestLength ** WeirCrestExponent) * CoeffRectangular * (EffectiveHeadDelta ** WeirExponent)
    q1 = real(FlowDirection,8) * CrestLength * CoeffRectangular  * (EffectiveHeadDelta ** WeirExponent)
    print '(A,F9.5,A,F9.5,A,F6.3)', ' no flap gate Q =', q0, '   with flap gate (before head loss) Q =', q1, '   ratio =', q1/q0

    print *, '--- 5. Junction drying fix, junction_lowlevel.f90 1885-1972 ---'
    V0 = 1.d0; dt = 1.d0; Vzero = 1.d-12
    Qbranch = 3.d0; branchsign = -oneR          ! one downstream outflow branch, nothing in
    Qnet = branchsign * Qbranch
    Vdelta = V0 + Qnet*dt - tenR*Vzero
    Qout = branchsign * Qbranch                 ! sumBranches_InOrOutFlow(..., .false., .true.) < 0
    if (-Qout * dt < -Vdelta) then
        Qproportion = zeroR
    else
        Qproportion = Vdelta / (Qout * dt)
    end if
    Qnet = Qnet - Qbranch
    Qbranch = Qbranch * Qproportion
    Qnet = Qnet + Qbranch
    print '(A,F8.4,A,F8.4)', ' Qproportion =', Qproportion, '   outflow kept =', Qbranch
    print '(A,F8.4,A,F8.4)', ' junction volume at end = ', V0 - Qbranch*dt, '   (target 10*Vzero ~ 0)'
    print '(A,F8.4,A,F8.4)', ' Qnet returned =', Qnet, '   true net branch flow =', branchsign*Qbranch
end program probe3
