-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPlaneContractWithDensityDisc
import Mathlib.Tactic

/-! # Passing receiving-word preparation through the period limit -/

public section

open TiltedIsing.Impl.RG

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The field division and kinetic contact subtraction preserve weighted
variation convergence. The weight can depend on the period and the
contact is evaluated at its actual position. -/
theorem preparedWord_weightedVariation_tendsto_of_ratio_and_contact
    {I X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {l : Filter I} (w : I → X → ℝ≥0∞) (p : X)
    (U : I → VectorMeasure X ℂ) (V : VectorMeasure X ℂ)
    (z c : I → ℂ) (z₀ c₀ : ℂ) (f : ℕ)
    (hz : Tendsto z l (𝓝 z₀)) (hζ : 1 + z₀ ≠ 0) (hc : Tendsto c l (𝓝 c₀))
    (hUV : Tendsto (fun i => ∫⁻ x, w i x ∂(U i - V).variation) l (𝓝 0))
    {B K : ℝ≥0∞} (hB : B ≠ ⊤) (hK : K ≠ ⊤)
    (hw : ∀ᶠ i in l, (∫⁻ x, w i x ∂V.variation) ≤ B ∧ w i p ≤ K) :
    Tendsto (fun i => ∫⁻ x, w i x ∂(
      (((1 + z i)⁻¹ ^ (f / 2) : ℂ) • U i - VectorMeasure.dirac p (c i)) -
      (((1 + z₀)⁻¹ ^ (f / 2) : ℂ) • V - VectorMeasure.dirac p c₀)).variation) l (𝓝 0) := by
  let a (i : I) : ℂ := (1 + z i)⁻¹ ^ (f / 2)
  let a₀ : ℂ := (1 + z₀)⁻¹ ^ (f / 2)
  have ha : Tendsto a l (𝓝 a₀) := ((tendsto_const_nhds.add hz).inv₀ hζ).pow _
  have h₁ := ENNReal.Tendsto.mul ha.enorm (Or.inr ENNReal.zero_ne_top) hUV (Or.inr enorm_ne_top)
  have h₂ := ENNReal.Tendsto.mul_const (b := B) (ha.sub (tendsto_const_nhds (x := a₀))).enorm (Or.inr hB)
  have h₃ := ENNReal.Tendsto.mul_const (b := K) (hc.sub (tendsto_const_nhds (x := c₀))).enorm (Or.inr hK)
  have hlim := (h₁.add h₂).add h₃
  simp only [sub_self, enorm_zero, mul_zero, zero_mul, add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hw] with i hwi
  change (∫⁻ x, w i x ∂((a i • U i - VectorMeasure.dirac p (c i)) -
    (a₀ • V - VectorMeasure.dirac p c₀)).variation) ≤ _
  have hDirac : VectorMeasure.dirac p (c i) - VectorMeasure.dirac p c₀ =
      VectorMeasure.dirac p (c i - c₀) := by
    ext E hE
    by_cases hp : p ∈ E <;> simp [hE, hp]
  have hSplit :
      (a i • U i - VectorMeasure.dirac p (c i)) - (a₀ • V - VectorMeasure.dirac p c₀) =
        (a i • (U i - V) + (a i - a₀) • V) - VectorMeasure.dirac p (c i - c₀) := by
    rw [← hDirac, sub_smul, smul_sub]
    abel
  rw [hSplit]
  refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans ?_
  rw [lintegral_add_measure, VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac]
  apply add_le_add
  · refine (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans ?_
    rw [lintegral_add_measure, VectorMeasure.variation_smul, VectorMeasure.variation_smul,
      lintegral_smul_measure, lintegral_smul_measure]
    change ‖a i‖ₑ * (∫⁻ x, w i x ∂(U i - V).variation) +
      ‖a i - a₀‖ₑ * (∫⁻ x, w i x ∂V.variation) ≤ _
    exact add_le_add le_rfl (mul_le_mul' le_rfl hwi.1)
  · exact mul_le_mul' le_rfl hwi.2

/-- The calibrated positive-field two-source word passes through the
actual receiving field division. The kinetic subtraction belongs to
source degree zero. -/
theorem prepared_twoSource_weightedVariation_tendsto_of_ratio
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j f : ℕ)
    (β : Fin f → SelectedPlaneLeg) (col : Fin 2 → Fin 3)
    (U : ℝ → VM f 2) (V : SelectedPlaneWords) (z : ℝ → ℂ)
    (hz : Tendsto z atTop (𝓝 (nativeStepRatio D g j)))
    (hζ : 1 + nativeStepRatio D g j ≠ 0)
    (w : ℝ → Pos f 2 → ℝ≥0∞)
    (hUV : Tendsto (fun L => ∫⁻ x, w L x ∂(U L - V f 2 β col).variation) atTop (𝓝 0))
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hV : ∀ᶠ L : ℝ in atTop, (∫⁻ x, w L x ∂(V f 2 β col).variation) ≤ M)
    (hW : ∀ᶠ L : ℝ in atTop, w L 0 ≤ 1) :
    Tendsto (fun L => ∫⁻ x, w L x ∂(
      ((1 + z L)⁻¹ ^ (f / 2) : ℂ) • U L - prepared D g j V f 2 β col).variation)
      atTop (𝓝 0) := by
  have hprep : prepared D g j V f 2 β col =
      ((1 + nativeStepRatio D g j)⁻¹ ^ (f / 2) : ℂ) • V f 2 β col := by
    simp [prepared]
  rw [hprep]
  have h := preparedWord_weightedVariation_tendsto_of_ratio_and_contact
    w 0 U (V f 2 β col) z (fun _ => 0) (nativeStepRatio D g j) 0 f
    hz hζ tendsto_const_nhds hUV hM ENNReal.one_ne_top (hV.and hW)
  simpa only [VectorMeasure.dirac_zero, sub_zero] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
