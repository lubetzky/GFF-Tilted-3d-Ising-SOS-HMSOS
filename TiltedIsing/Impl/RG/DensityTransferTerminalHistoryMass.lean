-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferTerminalDictionary
import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic

/-! # Variation bound for a Fourier-tested terminal history -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The Fourier test of the terminal history with empty fermion placement
costs at most its incoming-radius weighted variation. This applies to
both periodic source slots at any sampled momentum. -/
theorem p8IndexedFourierChildReadout_enorm_le_terminalWeight
    (R T κ : ℝ) [Fact (0 < R*T)] (hκ : 0 ≤ κ)
    (ν : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    (p : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :
    ‖p8IndexedFourierChildReadout ν p‖ₑ ≤
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂ν.variation := by
  have hMul : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by
    simpa only [← ofReal_norm, ← ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  have hPhase (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :
      ‖∏ l, o4WardSamplingPhase (p l) (x l)‖ₑ = 1 := by
    rw [← ofReal_norm, norm_prod]
    simp only [o4WardSamplingPhase_norm, Finset.prod_const_one, ENNReal.ofReal_one]
  unfold p8IndexedFourierChildReadout
  refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans
    ((mul_le_of_le_one_left' hMul).trans ?_)
  simp only [hPhase]
  exact lintegral_mono fun y => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ (fun l => R • y l)

end TiltedIsing.Impl.Reference.Packet7R1
