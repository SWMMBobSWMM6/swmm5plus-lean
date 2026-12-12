! Probe: the SWMM5+ lines that the Lean files transcribe, compiled with gfortran (IEEE real(8)).
! Each block copies the Fortran statement from CIMM-ORG/SWMM5plus-1 @ afd44de, with arrays of length n.
program probe
    use, intrinsic :: ieee_arithmetic
    implicit none
    integer, parameter :: n = 4
    real(8), parameter :: zeroR = 0.d0, oneR = 1.d0, onehalfR = 0.5d0, twoR = 2.d0
    integer, parameter :: twoI = 2
    real(8) :: grav = 9.81d0, TargetPCelerity = 15.d0
    real(8) :: Maximum = 1.0d8, Minimum = 1.0d-8, epsilon = 1.d-3, ZeroDepth = 1.d-4
    real(8) :: dSlotArea(n), dSlotDepth(n), SlotWidth(n), PCelerity(n), fullArea(n)
    real(8) :: velocity(n), waveSpeed(n), length(n), invSpeedDif(n), invSpeedSum(n)
    real(8) :: w_uQ(n), w_dQ(n), w_uG(n), w_dG(n), w_uH(n), w_dH(n), w_uP(n), w_dP(n), depth(n)
    real(8) :: volumeLast(n), velocityLast(n), Msource(n), GammaM(n), outM(n), crk, delt
    real(8) :: nanv
    integer :: thisP(n), i
    thisP = [(i, i=1,n)]
    nanv = ieee_value(nanv, ieee_quiet_nan)

    print *, '--- 1. Dynamic slot width, preissmann_slot.f90 605-607 ---'
    fullArea  = [0.7854d0, 0.7854d0, 0.7854d0, 0.7854d0]
    PCelerity = [15.d0, 15.d0, 7.5d0, 7.5d0]
    dSlotArea = [1.d-6, 0.d0, -2.d-5, 0.d0]
    where (fullArea(thisP) > zeroR)   ! stands in for (volume > fullVolume)
        dSlotDepth(thisP) = (dSlotArea(thisP)  * (PCelerity(thisP) ** twoI)) / (grav * (fullArea(thisP)))
        SlotWidth(thisP) =  dSlotArea(thisP) / dSlotDepth(thisP)
    endwhere
    do i = 1, n
        print '(A,ES11.3,A,ES14.6,A,ES14.6,A,L2)', ' dSlotArea=', dSlotArea(i), '  SlotWidth=', SlotWidth(i), &
            '  g*Af/c^2=', grav*fullArea(i)/PCelerity(i)**2, '  isNaN=', ieee_is_nan(SlotWidth(i))
    end do

    print *, '--- 2. CC interpolation weights, update.f90 552-604 ---'
    length    = [10.d0, 10.d0, 10.d0, 10.d0]
    waveSpeed = [2.d0, 2.d0, 2.d0, 2.d0]
    velocity  = [0.5d0, 3.0d0, 2.0d0, nanv]      ! subcritical, supercritical, critical, NaN
    invSpeedDif(thisP) = waveSpeed(thisP)
    invSpeedSum(thisP) = waveSpeed(thisP)
    invSpeedDif(thisP) = velocity(thisP) - invSpeedDif(thisP)
    invSpeedSum(thisP) = velocity(thisP) + invSpeedSum(thisP)
    where (abs(invSpeedDif(thisP)) > epsilon)
        invSpeedDif(thisP) = oneR / invSpeedDif(thisP)
    elsewhere
        invSpeedDif(thisP) = -Maximum / (onehalfR * length(thisP))
    endwhere
    where (abs(invSpeedSum(thisP)) > epsilon)
        invSpeedSum(thisP) = oneR / invSpeedSum(thisP)
    elsewhere
        invSpeedSum(thisP) = Maximum / (onehalfR * length(thisP))
    endwhere
    w_uQ(thisP) = -onehalfR * length(thisP) * invSpeedDif(thisP)
    w_dQ(thisP) = +onehalfR * length(thisP) * invSpeedSum(thisP)
    where (w_uQ(thisP) < zeroR)
        w_uQ(thisP) = Maximum
    endwhere
    where (w_uQ(thisP) < Minimum)
        w_uQ(thisP) = Minimum
    endwhere
    where (w_uQ(thisP) > Maximum)
        w_uQ(thisP) = Maximum
    endwhere
    where (w_dQ(thisP) < zeroR)
        w_dQ(thisP) = Maximum
    endwhere
    where (w_dQ(thisP) < Minimum)
        w_dQ(thisP) = Minimum
    endwhere
    where (w_dQ(thisP) > Maximum)
        w_dQ(thisP) = Maximum
    endwhere
    do i = 1, n
        print '(A,F6.2,A,ES14.6,A,ES14.6)', ' v=', velocity(i), '  w_uQ=', w_uQ(i), '  w_dQ=', w_dQ(i)
    end do
    print '(A,ES14.6,A,ES14.6)', ' expected subcritical: (L/2)/(c-v)=', 5.d0/1.5d0, '  (L/2)/(c+v)=', 5.d0/2.5d0

    print *, '--- 3. Dry-element block, update.f90 607-626 ---'
    depth = [0.d0, 1.d0, 0.d0, 1.d0]
    w_uH = -1.d0; w_dH = -1.d0
    where (depth(thisP) .le. ZeroDepth)
        w_uQ(thisP) = Maximum
        w_dQ(thisP) = Maximum
        w_uG(thisP) = Maximum
        w_dG(thisP) = Maximum
        w_uH(thisP) = Maximum
        w_dQ(thisP) = Maximum
    endwhere
    print '(A,2ES12.4)', ' after the where block, element 1 (dry): w_uH, w_dH =', w_uH(1), w_dH(1)
    w_uG(thisP) = w_uQ(thisP)
    w_dG(thisP) = w_dQ(thisP)
    w_uP(thisP) = w_uQ(thisP)
    w_dP(thisP) = w_dQ(thisP)
    w_uH(thisP) = onehalfR * length(thisP)
    w_dH(thisP) = onehalfR * length(thisP)
    print '(A,2ES12.4)', ' at the end,             element 1 (dry): w_uH, w_dH =', w_uH(1), w_dH(1)

    print *, '--- 4. Momentum solve, rk2_lowlevel.f90 461-463, friction only ---'
    crk = 1.d0
    volumeLast = 1.d0; velocityLast = [1.d0, 1.d0, -1.d0, 1.d0]; Msource = 0.d0
    GammaM = [0.1d0, 3.d0, 3.d0, 1000.d0]; delt = 1.d0
    outM(thisP) =  &
            ( volumeLast(thisP) * velocityLast(thisP) + crk * delt * Msource(thisP) ) &
            / ( oneR + crk * delt * GammaM(thisP) )
    do i = 1, n
        print '(A,F8.2,A,F6.2,A,ES12.4,A,ES12.4)', ' dt*gamma=', delt*GammaM(i), '  M0=', velocityLast(i), &
            '  implicit M=', outM(i), '  explicit M=', velocityLast(i)*(1.d0-delt*GammaM(i))
    end do

    print *, '--- 5. gfortran MIN with a NaN, as at preissmann_slot.f90 747 ---'
    print *, ' min(NaN, 15) =', min(nanv, TargetPCelerity), '   min(15, NaN) =', min(TargetPCelerity, nanv)
end program probe
