! Probe 6: side orifice at the crown, flow just below (weir + Villemonte) over flow just above
! (orifice on Head - NominalDsHead), as a function of tailwater fraction r of the opening.
program probe6
    implicit none
    real(8) :: r, W, O
    integer :: i
    print *, '   r      below(weir)  above(orifice)  change %'
    do i = 50, 99, 3
        r = real(i,8)/100.d0
        W = (1.d0 - r**1.5d0)**0.385d0
        O = sqrt(2.d0*(1.d0 - r))
        print '(F7.2, 2F14.4, F11.1)', r, W, O, 100.d0*(O-W)/W
    end do
end program probe6
