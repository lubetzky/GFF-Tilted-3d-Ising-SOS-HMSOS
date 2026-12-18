-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledTraceReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoredTrace
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledFourierUniqueness
import Mathlib.Tactic

/-! # Pinning the labeled opposite-source trace -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Translating the entire lift to an intermediate anchor has no effect
on the final signed centering. The two wrap maps see the same relative
differences, including their individual image indices. -/
theorem referenceUV_wrappedCoefficientReanchor_map_reanchor
    {f q : ℕ} (L : ℝ) [Fact (0 < L)] (j k : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :
    referenceUV_wrappedCoefficientReanchor L k (μ.map (referenceUV_reanchor j)) =
      referenceUV_wrappedCoefficientReanchor L k μ := by
  let X := (Fin f ⊕ Fin q) → ℝ × ℝ
  let r : X → X := referenceUV_reanchor j
  let w : X → X := referenceUV_wrapReanchor L k
  let S := referenceUV_positiveWrap L k
  have hr : Measurable r := referenceUV_reanchor_measurable j
  have hw : Measurable w := referenceUV_wrapReanchor_measurable L k
  have hS : MeasurableSet S := referenceUV_positiveWrap_measurable L k
  have hdiff (x : X) (i : Fin f ⊕ Fin q) : r x i-r x k = x i-x k := by
    unfold r referenceUV_reanchor
    abel
  have hwrap (x : X) : w (r x) = w x := by
    funext i
    simp only [w, referenceUV_wrapReanchor, Function.comp_apply,
      referenceUV_relativeTorusPositions, hdiff]
  have hsign (x : X) : referenceUV_wrapImages L k (r x) = referenceUV_wrapImages L k x := by
    funext i
    change referenceUV_liftImageIndex L (r x i-r x k) (w (r x) i) =
      referenceUV_liftImageIndex L (x i-x k) (w x i)
    rw [hdiff, hwrap]
  have hpreS : r ⁻¹' S = S := by
    ext x
    change referenceUV_liftSign (referenceUV_wrapImages L k (r x)) = 1 ↔
      referenceUV_liftSign (referenceUV_wrapImages L k x) = 1
    rw [hsign]
  ext A hA
  change (((μ.map r).restrict S - (μ.map r).restrict Sᶜ).map w) A =
    ((μ.restrict S - μ.restrict Sᶜ).map w) A
  have hpreW : r ⁻¹' (w ⁻¹' A) = w ⁻¹' A := by
    ext x
    change w (r x) ∈ A ↔ w x ∈ A
    rw [hwrap]
  rw [VectorMeasure.map_apply _ hw hA, VectorMeasure.map_apply _ hw hA, sub_apply, sub_apply,
    VectorMeasure.restrict_apply _ hS (hw hA), VectorMeasure.restrict_apply _ hS.compl (hw hA),
    VectorMeasure.restrict_apply _ hS (hw hA), VectorMeasure.restrict_apply _ hS.compl (hw hA),
    VectorMeasure.map_apply _ hr ((hw hA).inter hS),
    VectorMeasure.map_apply _ hr ((hw hA).inter hS.compl)]
  simp only [Set.preimage_inter, hpreW, Set.preimage_compl, hpreS]

set_option backward.isDefEq.respectTransparency false in
/-- At source order zero the labeled trace and the chirality
multidegree trace have the same factor two. Their different
intermediate anchors disappear under the final centering. -/
theorem referenceUV_restoredLabeledSourceTrace_pinned_zeroSource
    {f : ℕ} (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (j : Fin f ⊕ Fin 0)
    (μ : VectorMeasure ((Fin f ⊕ Fin (0+2)) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    referenceUV_wrappedCoefficientReanchor L j (referenceUV_restoredLabeledSourceTrace (q := 0) L v μ) =
      referenceUV_wrappedCoefficientReanchor L j
        (referenceUV_torusSourcePairTrace L v (Fin.elim0 : Fin 0 → Bool) j ((2 : ℂ) • μ)) := by
  let X := (Fin f ⊕ Fin (0+2)) → ℝ × ℝ
  let Y := (Fin f ⊕ Fin 0) → ℝ × ℝ
  let B := ContinuousLinearMap.mul ℝ ℂ
  let keep (x : X) : Y := x ∘ referenceUV_keepSourcePair
  let F (x : X) := v (referenceUV_sourcePairDisplacement L x)
  let r : Y → Y := referenceUV_reanchor j
  have hkeep : Measurable keep := Measurable.of_eval fun i => measurable_pi_apply _
  have hr : Measurable r := referenceUV_reanchor_measurable j
  have hFm : Measurable F := hv.measurable.comp ((referenceUV_toSquareTorus_measurable L).comp
    ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hi : μ.Integrable F := Integrable.of_bound hFm.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun x => hK _ (Set.mem_univ _))
  have hs : (2 : ℂ) • μ = (2 : ℝ) • μ := by
    ext A hA
    simp only [smul_apply, Complex.real_smul, Complex.ofReal_ofNat, smul_eq_mul]
  have hDensity : ((2 : ℝ) • μ).withDensity F B =
      μ.withDensity (fun x => (2 : ℂ)*F x) B := by
    ext A hA
    rw [VectorMeasure.withDensity_apply (hi.smul_vectorMeasure (2 : ℝ)),
      VectorMeasure.withDensity_apply (hi.const_mul (2 : ℂ)), VectorMeasure.restrict_smul,
      VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul, Complex.ofReal_ofNat]
    exact (referenceUV_pair_const_mul (μ.restrict A) F hi.restrict 2).symm
  have htrace : referenceUV_torusSourcePairTrace L v (Fin.elim0 : Fin 0 → Bool) j ((2 : ℂ) • μ) =
      (referenceUV_restoredLabeledSourceTrace (q := 0) L v μ).map r := by
    unfold referenceUV_torusSourcePairTrace referenceUV_traceSourcePair referenceUV_restoredLabeledSourceTrace
    dsimp only
    have hA : (Finset.univ : Finset (Fin 0)).filter (fun i => (Fin.elim0 : Fin 0 → Bool) i = true) = ∅ :=
      Finset.eq_empty_of_isEmpty _
    have hB : (Finset.univ : Finset (Fin 0)).filter (fun i => (Fin.elim0 : Fin 0 → Bool) i = false) = ∅ :=
      Finset.eq_empty_of_isEmpty _
    rw [hA, hB]
    norm_num
    change (((2 : ℂ) • μ).withDensity F B).map (r ∘ keep) =
      ((μ.withDensity (fun x => (2 : ℂ)*F x) B).map keep).map r
    rw [hs,hDensity]
    ext A hA
    rw [VectorMeasure.map_apply _ (hr.comp hkeep) hA, VectorMeasure.map_apply _ hr hA,
      VectorMeasure.map_apply _ hkeep (hr hA)]
    rfl
  rw [htrace]
  exact (referenceUV_wrappedCoefficientReanchor_map_reanchor L j j _).symm

/-- The trace retains finite variation and the central chart on
every surviving slot. -/
theorem referenceUV_restoredLabeledSourceTrace_finite_central
    {f q : ℕ} (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (μ : VectorMeasure ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation]
    (hc : ∀ᵐ x ∂μ.variation, ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i) :
    let τ := referenceUV_restoredLabeledSourceTrace (q := q) L v μ
    IsFiniteMeasure τ.variation ∧
      (∀ᵐ x ∂τ.variation, ∀ i,
        referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i) := by
  intro τ
  let D := fun (x : (Fin f ⊕ Fin (q+2)) → ℝ × ℝ) =>
    (((q+2)*(q+1) : ℕ) : ℂ) * v (referenceUV_sourcePairDisplacement L x)
  let B := ContinuousLinearMap.mul ℝ ℂ
  let ν := μ.withDensity D B
  let keep (x : (Fin f ⊕ Fin (q+2)) → ℝ × ℝ) := x ∘ referenceUV_keepSourcePair (q := q)
  have hk : Measurable keep := Measurable.of_eval fun i => measurable_pi_apply _
  have hDm : Measurable D := measurable_const.mul (hv.measurable.comp
    ((referenceUV_toSquareTorus_measurable L).comp
      ((measurable_pi_apply _).sub (measurable_pi_apply _))))
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hi : μ.Integrable D := Integrable.of_bound hDm.aestronglyMeasurable
    (‖(((q+2)*(q+1) : ℕ) : ℂ)‖ * K) (Filter.Eventually.of_forall fun x => by
      rw [show ‖D x‖ = ‖(((q+2)*(q+1) : ℕ) : ℂ)‖ *
        ‖v (referenceUV_sourcePairDisplacement L x)‖ from norm_mul _ _]
      exact mul_le_mul_of_nonneg_left (hK _ (Set.mem_univ _)) (norm_nonneg _))
  have hν : ν.variation = μ.variation.withDensity (fun x => ‖D x‖ₑ) := by
    rw [VectorMeasure.variation_withDensity hi (by intro a b; simp [B, nnnorm_mul]),
      VectorMeasure.variation_transpose_eq _ _ (by intro a b; simp [B, nnnorm_mul])]
  have : IsFiniteMeasure ν.variation := by
    constructor
    rw [hν, MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hi.2
  have : IsFiniteMeasure (ν.variation.map keep) := Measure.isFiniteMeasure_map _ _
  have hp : (ν.map keep).variation ≤ ν.variation.map keep := VectorMeasure.variation_map_le
  refine ⟨isFiniteMeasure_of_le _ hp, ae_mono hp ?_⟩
  apply (ae_map_iff hk.aemeasurable (referenceUV_centralLift_measurableSet L)).mpr
  rw [hν]
  have hcentral : ∀ᵐ x ∂μ.variation.withDensity (fun x => ‖D x‖ₑ), ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i :=
    (withDensity_absolutelyContinuous _ _).ae_le hc
  exact hcentral.mono fun x hx i => hx (referenceUV_keepSourcePair i)

/-- Tracing the source slots commutes with permuting the fermion slots,
including their sign if the whole measure is multiplied by that sign. -/
theorem referenceUV_restoredLabeledSourceTrace_map_permute
    {f q : ℕ} (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (μ ν : VectorMeasure ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (p : Equiv.Perm (Fin f))
    (hp : μ.map (fun x => x ∘ p.sumCongr (Equiv.refl (Fin (q+2)))) = (p.sign : ℂ) • ν) :
    (referenceUV_restoredLabeledSourceTrace (q := q) L v μ).map
      (fun x => x ∘ p.sumCongr (Equiv.refl (Fin q))) =
        (p.sign : ℂ) • referenceUV_restoredLabeledSourceTrace (q := q) L v ν := by
  let X := (Fin f ⊕ Fin (q+2)) → ℝ × ℝ
  let Y := (Fin f ⊕ Fin q) → ℝ × ℝ
  let p₁ (x : X) := x ∘ p.sumCongr (Equiv.refl (Fin (q+2)))
  let p₂ (y : Y) := y ∘ p.sumCongr (Equiv.refl (Fin q))
  let keep (x : X) := x ∘ referenceUV_keepSourcePair (q := q)
  let D (x : X) := (((q+2)*(q+1) : ℕ) : ℂ) * v (referenceUV_sourcePairDisplacement L x)
  let B := ContinuousLinearMap.mul ℝ ℂ
  let c : ℝ := (p.sign : ℤ)
  have hc : (c : ℂ) = (p.sign : ℂ) := by unfold c; norm_cast
  have h₁ : Measurable p₁ := Measurable.of_eval fun i => measurable_pi_apply _
  have h₂ : Measurable p₂ := Measurable.of_eval fun i => measurable_pi_apply _
  have hk : Measurable keep := Measurable.of_eval fun i => measurable_pi_apply _
  have hd : D ∘ p₁ = D := by
    funext x
    rfl
  have hcomp : p₂ ∘ keep = keep ∘ p₁ := by
    funext x i
    cases i <;> rfl
  have hDm : Measurable D := measurable_const.mul (hv.measurable.comp
    ((referenceUV_toSquareTorus_measurable L).comp
      ((measurable_pi_apply _).sub (measurable_pi_apply _))))
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hbound (x : X) : ‖D x‖ ≤ ‖(((q+2)*(q+1) : ℕ) : ℂ)‖ * K := by
    unfold D
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hK _ (Set.mem_univ _)) (norm_nonneg _)
  have hi : ν.Integrable D := Integrable.of_bound hDm.aestronglyMeasurable _
    (Filter.Eventually.of_forall hbound)
  have hs : (p.sign : ℂ) • ν = c • ν := by
    ext A hA
    rw [smul_apply, smul_apply, Complex.real_smul, hc, smul_eq_mul]
  have hsD : (c • ν).withDensity D B = c • ν.withDensity D B := by
    ext A hA
    rw [smul_apply, VectorMeasure.withDensity_apply (hi.smul_vectorMeasure c),
      VectorMeasure.withDensity_apply hi, VectorMeasure.restrict_smul,
      VectorMeasure.integral_smul_vectorMeasure]
  change ((μ.withDensity D B).map keep).map p₂ = (p.sign : ℂ) • (ν.withDensity D B).map keep
  have hmap : ((μ.withDensity D B).map keep).map p₂ =
      ((μ.withDensity D B).map p₁).map keep := by
    ext A hA
    rw [VectorMeasure.map_apply _ h₂ hA, VectorMeasure.map_apply _ hk (h₂ hA),
      VectorMeasure.map_apply _ hk hA, VectorMeasure.map_apply _ h₁ (hk hA)]
    exact congrArg (fun F : X → Y => (μ.withDensity D B) (F ⁻¹' A)) hcomp
  have hdmap := referenceUV_map_withDensity_pullback μ p₁ h₁ D hDm _ hbound
  rw [hd] at hdmap
  rw [hmap, ← hdmap]
  change μ.map p₁ = _ at hp
  rw [hp, hs, hsD, VectorMeasure.map_smul]
  ext A hA
  simp only [smul_apply, Complex.real_smul, hc, smul_eq_mul]

end TiltedIsing.Impl.RG
