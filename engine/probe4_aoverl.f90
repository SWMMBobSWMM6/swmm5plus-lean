! Probe 4: orifice_critical_head_and_depth (orifice_elements.f90 636-689), bottom-orifice branch,
! with the module arrays replaced by dummy arguments. AoverL is declared here (line 643) and
! assigned only in a DIFFERENT subroutine, orifice_effective_full_area (lines 591-616).
subroutine orifice_critical_head_and_depth (DischargeCoeff, SharpCrestedWeirCoeff, &
        EffectiveHeadDelta, CriticalDepth, CriticalHead, FractionCritDepth)
    implicit none
    real(8), parameter :: oneR = 1.d0
    real(8), intent(in)  :: DischargeCoeff, SharpCrestedWeirCoeff, EffectiveHeadDelta
    real(8), intent(out) :: CriticalDepth, CriticalHead, FractionCritDepth
    real(8)             :: AoverL
    CriticalDepth = DischargeCoeff / SharpCrestedWeirCoeff * AoverL
    CriticalHead  = CriticalDepth
    FractionCritDepth = min(EffectiveHeadDelta / CriticalDepth, oneR)
end subroutine
