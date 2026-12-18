-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.PhysicalLocalLimitStatement
import TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferFidiTheorem
import TiltedIsing.Impl.V2.PhysicalDisplacementLocalLimit
import TiltedIsing.Impl.V2.PhysicalLocalLimitIdentification
import TiltedIsing.Impl.V2.PhysicalLocalLimitTightness

/-! # Physical height transfer in local Sobolev spaces -/

public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Lozenge

/-- The Palm reference height and the common-lift physical height converge to the
transferred GFF in the local Sobolev carrier. -/
theorem hmsosPhysicalHeightTransferLocal : HmsosPhysicalHeightTransferLocalStatement := by
  intro L hmix hmoment μd μφ hμd hμφ hslopes σd Ld A hA hfidi hdiag hvar
  obtain ⟨hrefFidi, hphysicalFidi⟩ :=
    hmsosPhysicalHeightTransferFidi L hmix hmoment μd μφ hμd hμφ hslopes σd Ld A hA hfidi
  have hrefLocal := localGffLimitOfWindowTightness μφ _ _
    (hmsosPhysicalReferenceWindowTightness L μd μφ σd Ld A hmoment hμd hμφ hA hdiag hvar)
    hrefFidi
  refine ⟨hrefLocal, fun Q hfst hstat hsq => ?_⟩
  have hφInt (z : ℤ × ℤ) : Integrable (fun φ : ℤ × ℤ → ℤ => (φ z : ℝ))
      (μφ : Measure (ℤ × ℤ → ℤ)) := by
    rw [hμφ]
    exact hmsosPalmReferenceHeight_integrable L z
  exact hmsosCommonLiftLocalLimitOfFidi μφ _ _ hφInt hrefLocal Q hfst hstat hsq
    (hphysicalFidi Q hfst hstat hsq)

end TiltedIsing.Impl.Transfer

end
