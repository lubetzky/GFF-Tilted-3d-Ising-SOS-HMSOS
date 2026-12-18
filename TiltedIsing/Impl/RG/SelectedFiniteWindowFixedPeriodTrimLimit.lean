-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusTrimDifference

/-! # Fixed-period weighted comparison of signed Taylor branches -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- At a fixed positive period a signed Taylor branch is Lipschitz in
weighted variation. Its engineering coefficient is absorbed in the
fixed comparison constant, including for the higher Taylor jets. -/
theorem NativePositionTrim.fixedPeriod_weightedDifference_le
    {f m : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m dirs)
    (hf : 0 < f) (b : trim.Branch) (T κ r : ℝ)
    [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)] (hr : 0 < r) (hκ : 0 < κ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ,
      ∀ [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
      let H (x : (Fin f ⊕ Fin m) → ℝ × ℝ) :=
        referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i)
      let W (x : (Fin f ⊕ Fin m) → ℝ × ℝ) :=
        referenceUV_torusSteinerWeight ((r/2)*T) κ (fun i => (r/2) • x i)
      let G := nativePositionTrimGeometryT T r hr
      (∫⁻ x, H x ∂U.variation) < ⊤ →
      (∫⁻ x, H x ∂V.variation) < ⊤ →
      (∫⁻ x, W x ∂(trim.measure G U b - trim.measure G V b).variation) ≤
        C * ∫⁻ x, H x ∂(U-V).variation := by
  let C₀ := ENNReal.ofReal ((Real.sqrt (r/2))^f *
    (r/2)^(ordinaryJetOrder (trim.directions b)+m) / (r/2)^2)
  let C₁ := ENNReal.ofReal (nativePositionTorusTrimCost κ) *
    ENNReal.ofReal ((Real.sqrt (r/2))^f * (r/2)^(ordinaryJetOrder dirs+m) / (r/2)^2)
  have hC₀ : C₀ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hC₀' : C₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨C₁/C₀, ENNReal.div_ne_top (by dsimp [C₁]; finiteness) hC₀, ?_⟩
  intro U V hUf hVf H W G hU hV
  letI : IsFiniteMeasure U.variation := hUf
  letI : IsFiniteMeasure V.variation := hVf
  letI : IsFiniteMeasure (U-V).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hs := nativePositionTorusTrimBranch_mass_le trim b hf T κ 1 r hr hκ zero_le_one (U-V)
  rw [trim.torus_measure_sub_of_weighted T κ r hr hκ U V hU hV b] at hs
  have hM :
      C₀ * (∫⁻ x, W x ∂(trim.measure G U b - trim.measure G V b).variation) ≤
        C₁ * ∫⁻ x, H x ∂(U-V).variation := by
    simpa only [nativeJetMass, one_pow, one_mul, ← mul_assoc, C₀, C₁, H, W, G] using hs
  calc
    _ ≤ (C₁ * ∫⁻ x, H x ∂(U-V).variation) / C₀ :=
      (ENNReal.le_div_iff_mul_le (.inl hC₀) (.inl hC₀')).2 ((mul_comm _ _).trans_le hM)
    _ = _ := by simp only [div_eq_mul_inv]; ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
