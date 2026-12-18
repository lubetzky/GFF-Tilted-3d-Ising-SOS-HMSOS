-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVPositiveRead
public import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredPairedInput
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeWeight
import Mathlib.Tactic

/-! # Initial marked rows in the native shell units -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- At zero transfer the apparent volume factor of a pinned source coefficient
depends only on the width and the discriminant. -/
theorem nativeUVInteraction_pinnedFactor_eq (s L Δ : ℝ) (hs : 0 < s)
    (hL : 0 < L) (hΔ : 0 < Δ) :
    (s : ℂ) * (L : ℂ)^2 / ((Δ : ℂ) * ((s*L : ℝ) : ℂ)^2) =
      ((s*Δ : ℝ) : ℂ)⁻¹ := by
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne',
    Complex.ofReal_ne_zero.mpr hL.ne', Complex.ofReal_ne_zero.mpr hΔ.ne']

/-- A zero-transfer coefficient in degree `u.card` is the coordinate of
the derivative-free incoming marked word. Its coupling factor goes inside
the pinned measure so it is available to the shell mass and contraction. -/
theorem nativeUVInteraction_pinnedWord_coord
    (c L T : ℝ) [Fact (0 < T)] (a z : ℂ)
    (u : Finset (Fin (4 * irDim c L))) (β : Fin u.card → Bool × Bool)
    (U : VectorMeasure ((Fin u.card ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    (basis _).coord u (nativeSuccessorPairedJetWord c L T a β (fun _ => []) (z • U)) =
      z * ∫ᵛ y, packet7C3WardRetainedTest c L T a u β (fun _ : Fin 1 => fun _ => 1) y
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U] := by
  rw [coord_nativeSuccessorPairedJetWord, nativeSuccessorPairedJetCoord,
    referenceUV_restoreCoefficient_smul]
  simp only [List.map_nil, nativeOrdinaryOccurrenceJet_nil]
  let F := packet7C3WardRetainedTest c L T a u β (fun _ : Fin 1 => fun _ => 1)
  have hf (y) : F y = (basis _).coord u (ExteriorAlgebra.ιMulti ℂ u.card
      (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y (.inl i)))) := by
    simp [F, packet7C3WardRetainedTest]
  simp_rw [← hf]
  have finite : IsFiniteMeasure (referenceUV_restoreCoefficient T U).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T U)
  obtain ⟨hm, B, hB⟩ := packet7C3WardRetainedTest_measurable_bounded c L T a u β
    (fun _ : Fin 1 => fun _ => 1) (fun _ => continuous_const)
  exact pair_smul_coefficient _ F hm B hB z

/-- At engineering radius one, conversion of the UV moment weight to the
shell Steiner weight spends half of its exponent. The degree weight and
the absolute coupling-order factor enter multiplicatively. -/
theorem nativeUVInteraction_pinnedWord_mass_le
    {f : ℕ} (T κ ρ : ℝ) [Fact (0 < T)] [Fact (0 < (1 : ℝ)*T)]
    (hκ : 0 ≤ κ) (z : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) :
    nativeJetMass T κ ρ 1 1 (fun _ : Fin f => []) (z • U) ≤
      ENNReal.ofReal (ρ^f) * ‖z‖ₑ *
        ∫⁻ y, nativeUVWeight (2*κ) (referenceUV_toSquareTorus T ∘ y) ∂U.variation := by
  have hWeight (x : (Fin f ⊕ Fin 1) → ℝ × ℝ) :
      referenceUV_torusSteinerWeight ((1 : ℝ)*T) κ (fun i => (1 : ℝ) • x i) ≤
        nativeUVWeight (2*κ) (referenceUV_toSquareTorus T ∘ x) := by
    simp only [one_smul]
    convert referenceUV_torusSteinerWeight_le_nativeUVWeight T κ hκ x using 2
    exact one_mul T
  unfold nativeJetMass
  simp only [Real.sqrt_one, one_pow, mul_one, div_one, VectorMeasure.variation_smul,
    lintegral_smul_measure]
  rw [mul_assoc]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (lintegral_mono hWeight))

end TiltedIsing.Impl.Reference.Packet7R1
