-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedShortLagAssembly
import TiltedIsing.Impl.Reference.SelectedShortLagShift

/-! # The selected native one-source complex disc from Proposition 10 -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Proposition 10 gives the native one-source complex disc on every
selected member below a common outer scale cap. -/
theorem packet7C3NativeOneSourceComplexDisc_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ r rho, Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P) r rho := by
  obtain ⟨S₁, hS₁, hDisc⟩ :=
    packet7C3NativeOneSourceComplexDisc_of_proposition10_and_shortLagShift support hsupport hPrinted
  obtain ⟨S₂, hS₂, hShift⟩ := selectedNativeBirthColumns_shortLagShift_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, fun P hs => ?_⟩
  exact hDisc P (hs.trans (min_le_left ..)) (hShift P (hs.trans (min_le_right ..)))

end TiltedIsing.Impl.Reference.Packet7R1
