!% Portability helpers for building SWMM5+ (written for Intel ifx) with gfortran.
!% Added by the Lean-findings engine check; not part of SWMM5+.
module gfortran_port
    implicit none
contains
    pure function irange(a, b) result(r)
        !% Intel extension (/ a : b /) builds the integer array a, a+1, ..., b
        integer, intent(in) :: a, b
        integer :: r(max(b - a + 1, 0)), i
        r = [(i, i = a, b)]
    end function irange
end module gfortran_port
