-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRetainedWrapReserve
public import TiltedIsing.Impl.Reference.PositionHistoryVariationLimit
import TiltedIsing.Impl.Reference.PositionPlaneTrimMass
import TiltedIsing.Impl.RG.ReferenceUVTorusBareReanchor
import TiltedIsing.Impl.RG.ReferenceUVTorusWrappedMeasure
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- On the common incoming chart, the change of retained map and the
antiperiodic output sign both use the spare planar weight of the long
configuration. The density difference is measured on the wrapped map. -/
theorem wardPinnedHistory_signedWrap_variation_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f m : ℕ} (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (mY : Measure Y)
    [SigmaFinite mY] (T R κ κ' : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] (hR : 0 < R)
    (hκ : 0 ≤ κ) (hReserve : κ ≤ κ') (pin : Fin f ⊕ Fin m)
    (x : X × Y → (Fin f ⊕ Fin m) → ℝ × ℝ) (hx : Measurable x)
    (D E : X × Y → ℂ) (hD : Measurable D) (hE : Measurable E)
    (hDi : Integrable D (μ.variation.prod mY)) (hEi : Integrable E (μ.variation.prod mY)) :
    let tk p := referenceUV_wrapReanchor T pin (x p)
    let pk p := referenceUV_reanchor pin (x p)
    let sign p := referenceUV_liftSign (referenceUV_wrapImages T pin (x p))
    let W z := referenceUV_torusSteinerWeight (R*T) κ (R • z)
    let d := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4))))
    let M p := ‖E p‖ₑ * referencePlanar_steinerWeight κ' (R • x p)
    (∫⁻ z, W z ∂(pinnedHistoryPushforward μ mY (fun p => sign p * D p) tk -
      pinnedHistoryPushforward μ mY E pk).variation) ≤
      (∫⁻ p, ‖D p-E p‖ₑ * W (tk p) ∂μ.variation.prod mY) +
        4*d*(∫⁻ p, M p ∂μ.variation.prod mY) := by
  classical
  intro tk pk sign W d M
  let ν := μ.variation.prod mY
  let D' : X × Y → ℂ := fun p => sign p * D p
  let S : Set (X × Y) := {p | tk p ≠ pk p}
  letI : Nonempty (Fin f ⊕ Fin m) := ⟨pin⟩
  have hSign : Measurable sign :=
    (measurable_of_countable (fun a : (Fin f ⊕ Fin m) → ℤ × ℤ => referenceUV_liftSign a)).comp
      ((referenceUV_wrapImages_measurable T pin).comp hx)
  have hSignNorm (p : X × Y) : ‖sign p‖ = 1 := by
    rcases referenceUV_wrapSign_one_or_neg_one (referenceUV_wrapImages T pin (x p)) with h | h
    · change sign p = 1 at h
      simp [h]
    · change sign p = -1 at h
      simp [h]
  have hD'm : Measurable D' := hSign.mul hD
  have hD'i : Integrable D' ν := hDi.norm.mono' hD'm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
    change ‖sign p * D p‖ ≤ _
    rw [norm_mul, hSignNorm, one_mul])
  have htk : Measurable tk := (referenceUV_wrapReanchor_measurable T pin).comp hx
  have hpk : Measurable pk := (referenceUV_reanchor_measurable pin).comp hx
  have hW : Measurable W := (referenceUV_torusSteinerWeight_measurable (R*T) κ).comp
    (Measurable.of_eval fun k => (measurable_pi_apply k).const_smul R)
  have hM : Measurable M := hE.enorm.mul ((referencePlanar_steinerWeight_measurable κ').comp
    (Measurable.of_eval fun k => ((measurable_pi_apply k).comp hx).const_smul R))
  have hCut (p : X × Y) (h : tk p ≠ pk p ∨ sign p ≠ 1) :
      W (tk p) ≤ d*referencePlanar_steinerWeight κ' (R • x p) ∧
      W (pk p) ≤ d*referencePlanar_steinerWeight κ' (R • x p) :=
    wardRetainedWrap_weight_le_of_change T R κ κ' hR hκ hReserve pin (x p) h
  have hSeam (p : X × Y) :
      ‖S.indicator E p‖ₑ * W (tk p) ≤ d*M p ∧ ‖S.indicator E p‖ₑ * W (pk p) ≤ d*M p := by
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
      obtain ⟨ht, hp₀⟩ := hCut p (Or.inl hp)
      exact ⟨(mul_le_mul' le_rfl ht).trans_eq (by dsimp only [M]; ac_rfl),
        (mul_le_mul' le_rfl hp₀).trans_eq (by dsimp only [M]; ac_rfl)⟩
    · simp [Set.indicator_of_notMem hp]
  have hDensity (p : X × Y) :
      ‖D' p-E p‖ₑ * W (tk p) ≤ ‖D p-E p‖ₑ * W (tk p) + (2*d)*M p := by
    by_cases hp : sign p = 1
    · simp only [D', hp, one_mul]
      exact le_add_of_nonneg_right zero_le
    · have hsplit : D' p-E p = sign p*(D p-E p) + (sign p-1)*E p := by dsimp only [D']; ring
      have hnorm : ‖sign p-1‖ₑ ≤ 2 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_ofNat]
        apply ENNReal.ofReal_le_ofReal
        exact (norm_sub_le _ _).trans (by rw [hSignNorm, norm_one]; norm_num)
      have ht := (hCut p (Or.inr hp)).1
      rw [hsplit]
      refine ((mul_le_mul' (enorm_add_le _ _) le_rfl).trans_eq (add_mul ..)).trans ?_
      simp only [enorm_mul, ← ofReal_norm (sign p), hSignNorm, ENNReal.ofReal_one, one_mul]
      apply add_le_add le_rfl
      exact (mul_le_mul' (mul_le_mul' hnorm le_rfl) ht).trans_eq (by dsimp only [M]; ac_rfl)
  refine (pinnedHistoryPushforward_weightedVariation_le μ mY hD'm hE hD'i hEi htk hpk W hW).trans ?_
  change (∫⁻ p, ‖D' p-E p‖ₑ*W (tk p) ∂ν) +
      (∫⁻ p, ‖S.indicator E p‖ₑ*W (tk p) ∂ν) + (∫⁻ p, ‖S.indicator E p‖ₑ*W (pk p) ∂ν) ≤ _
  refine (add_le_add (add_le_add (lintegral_mono hDensity) (lintegral_mono fun p => (hSeam p).1))
    (lintegral_mono fun p => (hSeam p).2)).trans_eq ?_
  have hF : Measurable (fun p => ‖D p-E p‖ₑ * W (tk p)) :=
    (hD.sub hE).enorm.mul (hW.comp htk)
  rw [lintegral_add_left (μ := ν) hF (fun p => (2*d)*M p)]
  simp only [lintegral_const_mul _ hM]
  rw [add_assoc, add_assoc, ← add_mul, ← add_mul, ← two_mul d, ← add_mul]
  norm_num [ν]

end TiltedIsing.Impl.RG.Weak51.WardMerger
