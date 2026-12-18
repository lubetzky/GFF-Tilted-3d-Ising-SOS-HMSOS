-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoredSourceProduct
import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledFourierUniqueness
import TiltedIsing.Impl.RG.ReferenceUVTorusShellContractionSupport
import Mathlib.Tactic

/-! # Finite variation and chart support of the restored source product -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Independent incoming measures on the central chart give a finite
product whose surviving coordinates still lie in that chart. Density
multiplication and source deletion preserve their collision mass. -/
theorem referenceUV_restoredSourceProduct_finite_central
    {f₁ f₂ q₁ q₂ : ℕ} (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (μ : VectorMeasure ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (hμ : ∀ᵐ x ∂μ.variation,
      ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i)
    (hν : ∀ᵐ x ∂ν.variation,
      ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i) :
    let τ := referenceUV_restoredSourceProduct L v μ ν
    IsFiniteMeasure τ.variation ∧
      (∀ᵐ x ∂τ.variation, ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i) := by
  intro τ
  let X := (Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ
  let Y := (Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ
  let Z := (Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ
  let D (p : X × Y) := v (referenceUV_toSquareTorus L
    (p.1 (.inr (Fin.last q₁)) - p.2 (.inr (Fin.last q₂))))
  let keep (p : X × Y) : Z := referenceUV_mergeSourceProduct p.1 p.2
  let B := ContinuousLinearMap.mul ℝ ℂ
  let η := μ.prod ν B
  let ξ := η.withDensity D B
  have hkeep : Measurable keep := referenceUV_mergeSourceProduct_measurable
  have hD : Measurable D := hv.measurable.comp ((referenceUV_toSquareTorus_measurable L).comp
    (((measurable_pi_apply _).comp measurable_fst).sub ((measurable_pi_apply _).comp measurable_snd)))
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hi : η.Integrable D := Integrable.of_bound hD.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun _ => hK _ (Set.mem_univ _))
  haveI : IsFiniteMeasure ξ.variation := referenceUV_withComplexDensity_finiteVariation η D hi
  haveI : IsFiniteMeasure (ξ.variation.map keep) := Measure.isFiniteMeasure_map _ _
  have hmap : (ξ.map keep).variation ≤ ξ.variation.map keep := VectorMeasure.variation_map_le
  have hc : ∀ᵐ p ∂(μ.variation.prod ν.variation), ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (keep p i)) = keep p i := by
    apply (Measure.ae_prod_iff_ae_ae (hkeep (referenceUV_centralLift_measurableSet L))).mpr
    filter_upwards [hμ] with x hx
    filter_upwards [hν] with y hy
    intro i
    rcases i with i | i
    · refine Fin.addCases (motive := fun i =>
        referenceUV_squareCellLift L (referenceUV_toSquareTorus L (keep (x,y) (.inl i))) =
          keep (x,y) (.inl i)) ?_ ?_ i
      · intro a; simpa [keep, referenceUV_mergeSourceProduct] using hx (.inl a)
      · intro a; simpa [keep, referenceUV_mergeSourceProduct] using hy (.inl a)
    · refine Fin.addCases (motive := fun i =>
        referenceUV_squareCellLift L (referenceUV_toSquareTorus L (keep (x,y) (.inr i))) =
          keep (x,y) (.inr i)) ?_ ?_ i
      · intro a; simpa [keep, referenceUV_mergeSourceProduct] using hx (.inr (Fin.castAdd 1 a))
      · intro a; simpa [keep, referenceUV_mergeSourceProduct] using hy (.inr (Fin.castAdd 1 a))
  have hη : ∀ᵐ p ∂η.variation, ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (keep p i)) = keep p i := by
    apply ae_mono (VectorMeasure.variation_prod_le (μ := μ) (ν := ν) (B := B))
    exact Measure.ae_smul_measure hc _
  refine ⟨isFiniteMeasure_of_le _ hmap, ae_mono hmap ?_⟩
  apply (ae_map_iff hkeep.aemeasurable (referenceUV_centralLift_measurableSet L)).mpr
  unfold ξ
  rw [VectorMeasure.variation_withDensity hi (by intro a b; simp [B, nnnorm_mul]),
    VectorMeasure.variation_transpose_eq _ _ (by intro a b; simp [B, nnnorm_mul])]
  exact (withDensity_absolutelyContinuous _ _).ae_le hη

/-- Permuting the slots and taking the signed finite projection
preserves central lift support. -/
theorem referenceUV_symmetrizeCoefficient_ae_central {f q : ℕ}
    (L : ℝ) [Fact (0 < L)]
    (W : (Fin q → Bool) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hW : ∀ χ α j, ∀ᵐ x ∂(W χ α j).variation, ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    ∀ᵐ x ∂(referenceUV_symmetrizeCoefficient W χ α j).variation, ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
  let P (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :=
    (p.sign : ℂ) • (W (χ ∘ t.symm) (α ∘ p.symm) (p.sumCongr t j)).map (fun x => x ∘ p.sumCongr t)
  have hP (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :
      ∀ᵐ x ∂(P p t).variation, ∀ i,
        referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
    unfold P
    rw [VectorMeasure.variation_smul]
    apply Measure.ae_smul_measure _ _
    apply ae_mono VectorMeasure.variation_map_le
    have hf : Measurable (fun (x : (Fin f ⊕ Fin q) → ℝ × ℝ) => x ∘ p.sumCongr t) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    apply (ae_map_iff hf.aemeasurable (referenceUV_centralLift_measurableSet L)).mpr
    exact (hW (χ ∘ t.symm) (α ∘ p.symm) _).mono fun x hx i => hx (p.sumCongr t i)
  have hsum (p : Equiv.Perm (Fin f)) : ∀ᵐ x ∂(∑ t, P p t).variation, ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
    simpa only [one_smul] using referenceUV_finsetSum_ae_central L Finset.univ (fun _ => 1)
      (P p) (fun t _ => hP p t)
  have hf : ∀ᵐ x ∂(∑ p, ∑ t, P p t).variation, ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
    simpa only [one_smul] using referenceUV_finsetSum_ae_central L Finset.univ (fun _ => 1)
      (fun p => ∑ t, P p t) (fun p _ => hsum p)
  unfold referenceUV_symmetrizeCoefficient
  rw [VectorMeasure.variation_smul]
  exact Measure.ae_smul_measure hf _

end TiltedIsing.Impl.RG
