-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusRetainedContractionPairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledFourierUniqueness
import Mathlib.Tactic

/-! # Support of a spatial shell contraction on the chart -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

/-- A finite product of complex coefficient measures preserves
almost-everywhere restrictions on each independently paired block. -/
theorem referenceUV_coefficientProduct_ae_forall
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (μ i).variation]
    (P : ∀ i, X i → Prop) (hP : ∀ i, MeasurableSet {x | P i x})
    (h : ∀ i, ∀ᵐ x ∂(μ i).variation, P i x) :
    ∀ᵐ x ∂(referenceUV_coefficientProduct μ).variation, ∀ i, P i (x i) := by
  induction n with
  | zero => exact Filter.Eventually.of_forall (fun _ i => Fin.elim0 i)
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove X (0 : Fin (n+1))
    let B := ContinuousLinearMap.mul ℝ ℂ
    let ρ := referenceUV_coefficientProduct (fun i : Fin n => μ ((0 : Fin (n+1)).succAbove i))
    have : IsFiniteMeasure ρ.variation := referenceUV_coefficientProduct_finite _
    let m := (μ 0).variation.prod ρ.variation
    have hπ : MeasurableSet {x : ∀ i, X i | ∀ i, P i (x i)} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurable_pi_apply i (hP i)
    change ∀ᵐ x ∂(((μ 0).prod ρ B).map e.symm).variation, ∀ i, P i (x i)
    apply ae_mono VectorMeasure.variation_map_le
    apply (ae_map_iff e.symm.measurable.aemeasurable hπ).mpr
    apply ae_mono (VectorMeasure.variation_prod_le (B := B))
    apply Measure.ae_smul_measure
    have hfst : ∀ᵐ z ∂m, P 0 z.1 := Measure.quasiMeasurePreserving_fst.ae (h 0)
    have hρ : ∀ᵐ y ∂ρ.variation, ∀ i : Fin n, P ((0 : Fin (n+1)).succAbove i) (y i) :=
      ih _ _ (fun i => hP _) (fun i => h _)
    have hsnd : ∀ᵐ z ∂m, ∀ i : Fin n, P ((0 : Fin (n+1)).succAbove i) (z.2 i) :=
      Measure.quasiMeasurePreserving_snd.ae hρ
    filter_upwards [hfst, hsnd] with z hz₁ hz₂
    have he := e.apply_symm_apply z
    rw [Fin.forall_iff_succAbove (0 : Fin (n+1))]
    refine ⟨?_, fun i => ?_⟩
    · have hi : (e.symm z) 0 = z.1 := congrArg Prod.fst he
      simpa only [hi] using hz₁
    · have hi : (e.symm z) ((0 : Fin (n+1)).succAbove i) = z.2 i :=
        congrFun (congrArg Prod.snd he) i
      simpa only [hi] using hz₂ i

private theorem central_measurable {I : Type*} [Fintype I] (L : ℝ) [Fact (0 < L)] :
    MeasurableSet {x : I → ℝ × ℝ | ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun
    ((referenceUV_squareCellLift_measurable L).comp
      ((referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply i))) (measurable_pi_apply i)

private theorem ae_weighted_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (τ : VectorMeasure X ℂ) (D : X → ℂ) (hD : τ.Integrable D)
    (keep : X → Y) (hk : Measurable keep) (P : Y → Prop) (hP : MeasurableSet {y | P y})
    (h : ∀ᵐ x ∂τ.variation, P (keep x)) :
    ∀ᵐ y ∂((τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep).variation, P y := by
  apply ae_mono VectorMeasure.variation_map_le
  exact (ae_map_iff hk.aemeasurable hP).mpr (by
    rw [VectorMeasure.variation_withDensity hD (by intro a b; simp [nnnorm_mul]),
      VectorMeasure.variation_transpose_eq _ _ (by intro a b; simp [nnnorm_mul])]
    exact (withDensity_absolutelyContinuous _ _).ae_le h)

/-- Every retained-slot contraction of the actual restored upper-band
measures lies in the chart on which labeled Fourier tests determine
the whole measure. Multiplication by its integrable density preserves
this support, including atoms on collision diagonals. -/
theorem referenceUV_torusRetainedContraction_ae_central_of_integrable
    {b f q : ℕ} (r' q' f' : Fin b → ℕ) [∀ i, Nonempty (Fin (r' i+q' i))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ∀ i, Fin (q' i) → Bool) (α : ∀ i, Fin (f' i) → Bool × Bool) (M : ℕ) (h : ℤ) (N : ℕ)
    (j : ∀ i, Fin (f' i) ⊕ Fin (q' i)) (s : ∀ i, Finset (Fin (f' i)))
    (e : Fin f ≃ Σ i, ↥(s i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (D : ((i : Fin b) → (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) → ℂ) :
    let μ := fun i => referenceUV_torusRestoredCoefficient (r := r' i) L hL v (χ i) (α i) M h N (j i)
    let τ := referenceUV_coefficientProduct μ
    let ν := (τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
      (referenceUV_torusRetainedSlots s e t)
    τ.Integrable D →
    ∀ᵐ x ∂ν.variation, ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
  intro μ τ ν hD
  have (i : Fin b) : IsFiniteMeasure (μ i).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv (χ i) (α i) M h N (j i)
  have hτ := referenceUV_coefficientProduct_ae_forall μ
    (fun i (x : (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) =>
      ∀ l, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x l)) = x l)
    (fun _ => central_measurable L)
    (fun i => referenceUV_torusRestoredCoefficient_ae_central L hL v (χ i) (α i) M h N (j i))
  exact ae_weighted_map τ D hD _ (referenceUV_torusRetainedSlots_measurable s e t)
    _ (central_measurable L) (by
      filter_upwards [hτ] with x hx
      intro l
      rcases l with l | l
      · exact hx (e l).1 (.inl (e l).2.val)
      · exact hx (t l).1 (.inr (t l).2))

/-- A finite weighted sum of retained contractions is still supported
on the central cell, since variation is subadditive under the sum. -/
theorem referenceUV_finsetSum_ae_central {A I : Type*} [Fintype I]
    (L : ℝ) [Fact (0 < L)] (s : Finset A) (w : A → ℝ)
    (ν : A → VectorMeasure (I → ℝ × ℝ) ℂ)
    (h : ∀ a ∈ s, ∀ᵐ x ∂(ν a).variation,
      ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i) :
    ∀ᵐ x ∂(∑ a ∈ s, w a • ν a).variation,
      ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
  apply ae_mono (VectorMeasure.variation_finsetSum_le s (fun a => w a • ν a))
  apply ae_finsetSum_measure_iff.mpr
  intro a ha
  rw [VectorMeasure.variation_smul]
  exact Measure.ae_smul_measure (h a ha) _

end TiltedIsing.Impl.RG
