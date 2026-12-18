-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
import Mathlib.Tactic

/-! # Signed square transport of the opposite-source trace

The source-contraction bound. Restricting to either chart-sign region commutes
with the weighted trace. Both deleted slots are periodic source slots,
so the input sign region is the preimage of the output sign region.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

private theorem density_map_invariant
    {X : Type*} [MeasurableSpace X] (μ : VectorMeasure X ℂ)
    (e : X → X) (he : Measurable e) (F : X → ℂ) (hF : Measurable F)
    (hi : μ.Integrable F) (hFe : ∀ x, F (e x) = F x) :
    (μ.map e).withDensity F (ContinuousLinearMap.mul ℝ ℂ) =
      (μ.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).map e := by
  have hFe' : F ∘ e = F := funext hFe
  have hi' : μ.Integrable (F ∘ e) := by rw [hFe']; exact hi
  have hm : Integrable F (μ.variation.map e) :=
    (integrable_map_measure hF.stronglyMeasurable.aestronglyMeasurable he.aemeasurable).2 hi'
  have h : (μ.map e).Integrable F := hm.mono_measure VectorMeasure.variation_map_le
  ext A hA
  rw [VectorMeasure.withDensity_apply h, VectorMeasure.map_apply _ he hA,
    VectorMeasure.withDensity_apply hi,
    VectorMeasure.setIntegral_map he hA hF.stronglyMeasurable.aestronglyMeasurable hi']
  apply VectorMeasure.setIntegral_congr_fun
  exact fun x _ => hFe x

private theorem density_restrict_sub
    {X : Type*} [MeasurableSpace X] (μ : VectorMeasure X ℂ)
    (S : Set X) (F : X → ℂ) (hi : μ.Integrable F) :
    (μ.restrict S - μ.restrict Sᶜ).withDensity F (ContinuousLinearMap.mul ℝ ℂ) =
      (μ.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).restrict S -
        (μ.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).restrict Sᶜ := by
  rw [VectorMeasure.restrict_withDensity hi, VectorMeasure.restrict_withDensity hi]
  have hp : (μ.restrict S).Integrable F := hi.restrict
  have hn : (μ.restrict Sᶜ).Integrable F := hi.restrict
  ext A hA
  rw [VectorMeasure.withDensity_apply (hp.sub_vectorMeasure hn), sub_apply,
    VectorMeasure.withDensity_apply hp, VectorMeasure.withDensity_apply hn,
    VectorMeasure.restrict_sub,
    VectorMeasure.integral_sub_vectorMeasure hp.restrict hn.restrict]

/-- Reducing into the new square chart commutes with the trace, with
the full position-dependent sign on the surviving fermions. -/
theorem referenceUV_torusSourcePairTrace_wrapReanchor_of_integrable {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ) (hv : Measurable v)
    (χ : Fin q → Bool) (j k : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) ℂ)
    (hi : μ.Integrable fun x =>
      (((Finset.univ.filter (fun i => χ i = true)).card + 1 : ℕ) : ℂ) *
      (((Finset.univ.filter (fun i => χ i = false)).card + 1 : ℕ) : ℂ) *
      v (referenceUV_sourcePairDisplacement L x)) :
    referenceUV_torusSourcePairTrace L v χ k
        (referenceUV_wrappedCoefficientReanchor L (referenceUV_keepSourcePair k) μ) =
      referenceUV_wrappedCoefficientReanchor L k
        (referenceUV_torusSourcePairTrace L v χ j μ) := by
  let e := referenceUV_wrapReanchor L (referenceUV_keepSourcePair k)
  let e' := referenceUV_wrapReanchor L k
  let d := referenceUV_dropSourcePair j
  let d' := referenceUV_dropSourcePair k
  let S := referenceUV_positiveWrap L (referenceUV_keepSourcePair k)
  let S' := referenceUV_positiveWrap L k
  let F := fun (x : (Fin f ⊕ Fin (q+2)) → ℝ × ℝ) =>
    (((Finset.univ.filter (fun i => χ i = true)).card + 1 : ℕ) : ℂ) *
    (((Finset.univ.filter (fun i => χ i = false)).card + 1 : ℕ) : ℂ) *
    v (referenceUV_sourcePairDisplacement L x)
  let B := ContinuousLinearMap.mul ℝ ℂ
  have he := referenceUV_wrapReanchor_measurable L (referenceUV_keepSourcePair k)
  have he' := referenceUV_wrapReanchor_measurable L k
  have hS := referenceUV_positiveWrap_measurable L (referenceUV_keepSourcePair k)
  have hS' := referenceUV_positiveWrap_measurable L k
  have hm (l : Fin f ⊕ Fin q) : Measurable (referenceUV_dropSourcePair l) :=
    (referenceUV_reanchor_measurable l).comp
      (Measurable.of_eval fun i => measurable_pi_apply (referenceUV_keepSourcePair i))
  have hF : Measurable F := measurable_const.mul (hv.comp <|
    (referenceUV_toSquareTorus_measurable L).comp ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  have hFe (x : (Fin f ⊕ Fin (q+2)) → ℝ × ℝ) : F (e x) = F x := by
    have hx : e x = fun i => x i + -x (referenceUV_keepSourcePair k) +
        referenceUV_imageDisplacement L
          (referenceUV_wrapImages L (referenceUV_keepSourcePair k) x i) := by
      funext i
      exact (referenceUV_wrapReanchor_apply_eq_add_image L (referenceUV_keepSourcePair k) x i).trans
        (by rfl)
    simp only [F, hx, referenceUV_sourcePairDisplacement_add_images]
  have hsign : d ⁻¹' S' = S := by
    ext x
    let p := x ∘ (referenceUV_keepSourcePair (f := f) (q := q))
    change (referenceUV_liftSign (referenceUV_wrapImages L k (referenceUV_reanchor j p)) = 1) ↔
      (referenceUV_liftSign (referenceUV_wrapImages L (referenceUV_keepSourcePair k) x) = 1)
    have hA : referenceUV_wrapImages L k (referenceUV_reanchor j p) =
        referenceUV_wrapImages L k p := by
      funext i
      have h := referenceUV_reanchor_reanchor j k p
      exact congrArg (fun r => referenceUV_liftImageIndex L (r i)
        (referenceUV_squareCellLift L (referenceUV_toSquareTorus L (r i)))) h
    rw [hA, show referenceUV_wrapImages L k p =
      referenceUV_wrapImages L (referenceUV_keepSourcePair k) x ∘ referenceUV_keepSourcePair from rfl,
      referenceUV_liftSign_keepSourcePair]
  have hout : d' ∘ e = e' ∘ d := by
    funext x
    let p := x ∘ (referenceUV_keepSourcePair (f := f) (q := q))
    change referenceUV_reanchor k (e x ∘ referenceUV_keepSourcePair) =
      referenceUV_wrapReanchor L k (referenceUV_reanchor j p)
    have ha := congrArg (fun r => referenceUV_squareCellLift L ∘ referenceUV_toSquareTorus L ∘ r)
      (referenceUV_reanchor_reanchor j k p)
    rw [show referenceUV_wrapReanchor L k (referenceUV_reanchor j p) =
      referenceUV_wrapReanchor L k p from ha]
    have hz : e x (referenceUV_keepSourcePair k) = 0 := by
      change referenceUV_squareCellLift L (referenceUV_toSquareTorus L
        (x (referenceUV_keepSourcePair k) - x (referenceUV_keepSourcePair k))) = 0
      rw [sub_self]
      exact referenceUV_squareCellLift_zero L
    funext i
    change e x (referenceUV_keepSourcePair i) - e x (referenceUV_keepSourcePair k) = _
    rw [hz, sub_zero]
    rfl
  change ((((μ.restrict S - μ.restrict Sᶜ).map e).withDensity F B).map d') =
    ((((μ.withDensity F B).map d).restrict S' -
      ((μ.withDensity F B).map d).restrict S'ᶜ).map e')
  rw [density_map_invariant _ e he F hF ((hi.restrict).sub_vectorMeasure hi.restrict) hFe,
    density_restrict_sub μ S F hi]
  ext A hA
  rw [VectorMeasure.map_apply _ (hm k) hA, VectorMeasure.map_apply _ he (hm k hA),
    VectorMeasure.map_apply _ he' hA, sub_apply, sub_apply,
    VectorMeasure.restrict_apply _ hS (he (hm k hA)),
    VectorMeasure.restrict_apply _ hS.compl (he (hm k hA)),
    VectorMeasure.restrict_apply _ hS' (he' hA), VectorMeasure.restrict_apply _ hS'.compl (he' hA),
    VectorMeasure.map_apply _ (hm j) ((he' hA).inter hS'),
    VectorMeasure.map_apply _ (hm j) ((he' hA).inter hS'.compl)]
  simp only [Set.preimage_inter, Set.preimage_compl]
  rw [show referenceUV_dropSourcePair j ⁻¹' referenceUV_positiveWrap L k = S from hsign]
  change (μ.withDensity F B) ((d' ∘ e) ⁻¹' A ∩ S) -
    (μ.withDensity F B) ((d' ∘ e) ⁻¹' A ∩ Sᶜ) =
    (μ.withDensity F B) ((e' ∘ d) ⁻¹' A ∩ S) -
    (μ.withDensity F B) ((e' ∘ d) ⁻¹' A ∩ Sᶜ)
  rw [hout]

/-- The trace of the actual alternating cutoff family. -/
theorem referenceUV_torusCoefficientTrace_wrapReanchor {r q f : ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j k : Fin f ⊕ Fin q) :
    referenceUV_torusCoefficientTrace (r := r) L hL v χ α M h n k =
      referenceUV_wrappedCoefficientReanchor L k
        (referenceUV_torusCoefficientTrace (r := r) L hL v χ α M h n j) := by
  let χ' : Fin (q+2) → Bool := Fin.addCases χ (fun i : Fin 2 => decide (i = 0))
  let W := referenceUV_torusCoefficientMultidegree (r := r) L hL v χ' α M h n
  have : Nonempty (Fin (r+(q+2))) := ⟨⟨0, by omega⟩⟩
  have hW : W (referenceUV_keepSourcePair k) =
      referenceUV_wrappedCoefficientReanchor L (referenceUV_keepSourcePair k)
        (W (referenceUV_keepSourcePair j)) := by
    unfold W referenceUV_torusCoefficientMultidegree
    rw [referenceUV_wrappedCoefficientReanchor_smul,
      ← referenceUV_torusCoefficient_wrapReanchor L hL v hv]
  unfold referenceUV_torusCoefficientTrace
  change referenceUV_torusSourcePairTrace L v χ k (W (referenceUV_keepSourcePair k)) =
    referenceUV_wrappedCoefficientReanchor L k
      (referenceUV_torusSourcePairTrace L v χ j (W (referenceUV_keepSourcePair j)))
  rw [hW]
  apply referenceUV_torusSourcePairTrace_wrapReanchor_of_integrable L v hv.measurable
  have : IsFiniteMeasure (referenceUV_torusCoefficient (r := r) L hL v χ' α M h n
      (referenceUV_keepSourcePair j)).variation :=
    referenceUV_torusCoefficient_finiteVariation L hL v χ' α M h n (referenceUV_keepSourcePair j)
  have : IsFiniteMeasure (W (referenceUV_keepSourcePair j)).variation := by
    unfold W referenceUV_torusCoefficientMultidegree
    infer_instance
  let c : ℂ := (((Finset.univ.filter (fun i => χ i = true)).card + 1 : ℕ) : ℂ) *
    (((Finset.univ.filter (fun i => χ i = false)).card + 1 : ℕ) : ℂ)
  let F := fun (x : (Fin f ⊕ Fin (q+2)) → ℝ × ℝ) => c * v (referenceUV_sourcePairDisplacement L x)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hF : Measurable F := measurable_const.mul (hv.measurable.comp <|
    (referenceUV_toSquareTorus_measurable L).comp ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  change (W (referenceUV_keepSourcePair j)).Integrable F
  apply Integrable.of_bound hF.stronglyMeasurable.aestronglyMeasurable (‖c‖ * C)
  filter_upwards with x
  exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left
    (hC _ (Set.mem_univ _)) (norm_nonneg _))

end TiltedIsing.Impl.RG
