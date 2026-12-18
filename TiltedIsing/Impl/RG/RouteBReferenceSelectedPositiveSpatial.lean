-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeUVMatchedInputs

/-! # Spatial integrability of the selected positive-order inputs -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Both incoming chiralities and the common ordinary tail have finite
Steiner mass at one spatial exponent on the selected coupling disc. -/
theorem routeB_selectedUVPositiveWords_spatialMass_lt_top
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
        ∀ (v : ℤˣ),
        let D := packet7C3SelectedChart P i
        let O := nativePositionOrdinaryTrackSeedLabels.2
        let J := markedUVPositionLabels D v
        let L := nativeColumnLabels O J
        let V := nativeColumnWords O J (selectedOrdinaryUVSeedWords P i g 0)
          (markedUVPositionSeed D g v 1)
        ∀ m l, (∫⁻ x, referencePlanar_steinerWeight η x ∂(V m l).variation) < ⊤ := by
  obtain ⟨η, δ, B, hη, _, hδ, _, hInputs⟩ :=
    routeB_nativeProbeInputs_zero_of_selectedUVWords P 1 1 le_rfl one_pos
  refine ⟨η, δ, hη, hδ, ?_⟩
  intro i g hg v D O J L V m
  obtain ⟨_, hOrd, hMark, _, _⟩ := hInputs i v g hg
  refine Fin.cases ?_ ?_ m
  · intro l
    have h := ENNReal.ne_top_of_tsum_ne_top (hOrd.trans_lt ENNReal.ofReal_lt_top).ne l
    simp only [one_pow, Real.sqrt_one, mul_one, div_one, ENNReal.ofReal_one,
      one_mul, one_smul] at h
    exact lt_top_iff_ne_top.mpr h
  · intro j
    rw [Fin.eq_zero j]
    intro l
    have h := ENNReal.ne_top_of_tsum_ne_top hMark.ne l
    simp only [one_pow, Real.sqrt_one, mul_one, div_one, ENNReal.ofReal_one,
      one_mul, one_smul] at h
    exact lt_top_iff_ne_top.mpr h

end TiltedIsing.Impl.Reference.Packet7R1
