! Probe 5: xsect_table_lookup_array (xsect_tables.f90 252-332) position clamp, lines copied from
! CIMM-ORG/SWMM5plus-1 @ afd44de (one transect, table(1,1:nItems)). Compile with -fcheck=bounds.
program probe5
    implicit none
    integer, parameter :: nItems = 51, oneI = 1
    real(8), parameter :: zeroR = 0.d0, oneR = 1.d0
    real(8) :: table(1, nItems), normalizedInput(1), inoutArray(1), delta
    integer :: position(1), thisP(1), kk, ii, tidx(1), i
    real(8) :: xs(4) = [0.5d0, 0.999d0, 1.0d0, 1.01d0]
    do i = 1, nItems
        table(1,i) = real(i-1,8) / real(nItems-1,8)
    end do
    thisP = [1]; tidx = [1]
    delta = oneR / (real(nItems,8) - oneR)
    do i = 1, 4
        normalizedInput(1) = xs(i)
        position(thisP) = int(normalizedInput(thisP) / delta) +oneI
        where (position(thisP) .LT. oneI)
            position(thisP) = oneI
            normalizedInput(thisP) = zeroR
        elsewhere (position(thisP) .GT. nItems)
            position(thisP) = nItems-1
            normalizedInput(thisP) = oneR
        endwhere
        print '(A,F7.4,A,I3,A,I3)', ' x =', xs(i), '  position =', position(1), '  reads entry', position(1)+1
        flush(6)
        do concurrent (ii=1:size(thisP))
            kk = thisP(ii)
            inoutArray(kk) = table(tidx(kk),position(kk)) &
                + (normalizedInput(kk) - real((position(kk) - oneI),8) * delta) &
                 *(table(tidx(kk),position(kk) + oneI) - table(tidx(kk),position(kk))) / delta
        end do
        print '(A,F9.5)', '   lookup =', inoutArray(1)
    end do
end program probe5
