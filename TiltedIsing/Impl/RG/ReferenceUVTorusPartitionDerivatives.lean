-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusLog
public import TiltedIsing.Impl.RG.ReferenceUVCouplingLog
import TiltedIsing.Impl.RG.ReferenceUVPartitionDerivatives
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic

/-! # The normalized torus partition derivative with sources retained

Independent Fourier source labels remain in the formal
series. The identity holds at every joint coupling and source order.
-/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The actual normalized expectation, from the even bare Fourier
algebra to the even algebra of the surviving probes. -/
@[expose] noncomputable def referenceUV_evenTorusExpectation
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ) {d : ℕ}
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    Algebra.even (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      Algebra.even d where
  toFun x := ⟨externalCovarianceFunctional (-referenceUV_bandCovariance L hL h N M)
      (referenceUV_externalSubstitution P (x : Algebra _)),
    externalCovarianceFunctional_even _ _ (by
      rw [referenceUV_externalSubstitution_parityMap,
        (grassmannEven_iff_parityMap _).mp x.property])⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Subalgebra.coe_add, map_add]
  map_smul' c x := by
    apply Subtype.ext
    simp only [Subalgebra.coe_smul, map_smul, RingHom.id_apply]

private theorem torusPartitionSeries_eq_exponentialPartition
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) :
    referenceUV_torusPartitionSeries L hL h N M P X heven =
      referenceUV_exponentialPartition (referenceUV_evenTorusExpectation L hL h N M P)
        (fun i => ⟨X i, heven i⟩) := by
  classical
  apply MvPowerSeries.ext
  intro a
  apply Subtype.ext
  let k := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let W (i : V) : Algebra.even k := (((a i).factorial : ℂ)⁻¹) • (⟨X i, heven i⟩ : Algebra.even k) ^ (a i)
  let A : Algebra.even k →ₐ[ℂ] GaussianExternalAlgebra k d :=
    (referenceUV_externalSubstitution P).comp (Algebra.even k).val
  let E := externalCovarianceFunctional (-referenceUV_bandCovariance L hL h N M) (d := d)
  change E (((a.support.sort (· ≤ ·)).map (fun i =>
      ((a i).factorial : ℂ)⁻¹ • referenceUV_externalSubstitution P (X i) ^ (a i))).prod) =
    E (A (∏ i, W i))
  have hW (i : V) : ((a i).factorial : ℂ)⁻¹ • referenceUV_externalSubstitution P (X i) ^ (a i) =
      A (W i) := by
    simp only [A, W, map_smul, map_pow, AlgHom.comp_apply]
    rfl
  simp only [hW]
  rw [show (fun i => A (W i)) = A ∘ W from rfl, ← List.map_map, ← map_list_prod]
  congr 2
  rw [← List.prod_toFinset W (a.support.sort_nodup (· ≤ ·)), Finset.sort_toFinset]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  have hz : a i = 0 := Finsupp.notMem_support_iff.mp hi
  simp [W, hz]

set_option backward.isDefEq.respectTransparency.types false in
/-- The actual multivariate finite-band partition derivative inserts
the bare interaction, hence is exactly the sum of the mixed Fourier
density derivatives. All remaining source variables are retained. -/
theorem referenceUV_torusPartitionSeries_couplingDerivative
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i))
    (g : V) (plus minus : (ℤ × ℤ) → V) (vHat : (ℤ × ℤ) → ℂ)
    (hX : X g = referenceDensityTorusInteraction L hL M 1 vHat)
    (hp : ∀ p ∈ referenceDensityTorusDifferenceSet L hL M,
       X (plus p) = referenceDensityTorusDensityFourier L hL M true p)
    (hm : ∀ p ∈ referenceDensityTorusDifferenceSet L hL M,
       X (minus p) = referenceDensityTorusDensityFourier L hL M false (-p)) :
    pderiv g (referenceUV_torusPartitionSeries L hL h N M P X heven) =
      ∑ p ∈ referenceDensityTorusDifferenceSet L hL M, ((L : ℂ)^2 * vHat p) •
        pderiv (plus p) (pderiv (minus p) (referenceUV_torusPartitionSeries L hL h N M P X heven)) := by
  simp only [torusPartitionSeries_eq_exponentialPartition L hL h N M P X heven]
  apply referenceUV_exponentialPartition_interactionDerivative
  apply Subtype.ext
  change X g = _
  rw [hX]
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul, Subalgebra.coe_mul,
    referenceDensityTorusInteraction, one_mul]
  exact Finset.sum_congr rfl fun p hmem => by rw [hp p hmem, hm p hmem]

/-- A product insertion at one bare label can be opened into two
independent labels before the expectation. This form applies pointwise
to a pair of density insertions at prescribed positions. -/
theorem referenceUV_torusPartitionSeries_pderiv_of_product
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) (g p m : V)
    (hproduct : X g = X p * X m) :
    pderiv g (referenceUV_torusPartitionSeries L hL h N M P X heven) =
      pderiv p (pderiv m (referenceUV_torusPartitionSeries L hL h N M P X heven)) := by
  rw [torusPartitionSeries_eq_exponentialPartition]
  have he : (⟨X g, heven g⟩ : Algebra.even _) =
      (⟨X p, heven p⟩ : Algebra.even _) * ⟨X m, heven m⟩ :=
    Subtype.ext hproduct
  have hi := referenceUV_exponentialPartition_interactionDerivative
    (referenceUV_evenTorusExpectation L hL h N M P)
    (fun i => (⟨X i, heven i⟩ : Algebra.even _)) g ({()} : Finset Unit)
    (fun _ => p) (fun _ => m) (fun _ => 1)
    (by simpa only [Finset.sum_singleton, one_smul] using he)
  simpa only [Finset.sum_singleton, one_smul] using hi

/-- The normalized torus partition series has unit joint constant. -/
theorem referenceUV_torusPartitionSeries_constantCoeff
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) :
    (referenceUV_torusPartitionSeries L hL h N M P X heven).constantCoeff = 1 := by
  unfold referenceUV_torusPartitionSeries
  rw [← coeff_zero_eq_constantCoeff_apply,
    show (0 : V →₀ ℕ) = referenceUV_labelIndex ∅ from by ext i; simp,
    referenceUV_gaussianPartitionSeries_squarefree]
  apply Subtype.ext
  change externalCovarianceFunctional _ (((∅ : Finset V).sort (· ≤ ·)).map _).prod = 1
  rw [← gaussianOccurrenceLift_jointMoment, gaussianJointMoment_empty]

/-- The normalized torus partition series as a formal unit. -/
@[expose] noncomputable def referenceUV_torusPartitionUnit
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) : (MvPowerSeries V (Algebra.even d))ˣ :=
  (isUnit_iff_constantCoeff.mpr
    ((referenceUV_torusPartitionSeries_constantCoeff L hL h N M P X heven).symm ▸ isUnit_one)).unit

/-- The exact Fourier logarithmic derivative identity before reading
the spatial source traces and products. -/
theorem referenceUV_torusPartitionUnit_couplingLog
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i))
    (g : V) (plus minus : (ℤ × ℤ) → V) (vHat : (ℤ × ℤ) → ℂ)
    (hX : X g = referenceDensityTorusInteraction L hL M 1 vHat)
    (hp : ∀ p ∈ referenceDensityTorusDifferenceSet L hL M,
       X (plus p) = referenceDensityTorusDensityFourier L hL M true p)
    (hm : ∀ p ∈ referenceDensityTorusDifferenceSet L hL M,
       X (minus p) = referenceDensityTorusDensityFourier L hL M false (-p)) :
    let Z := referenceUV_torusPartitionUnit L hL h N M P X heven
    referenceUV_logDerivative Z g =
      ∑ p ∈ referenceDensityTorusDifferenceSet L hL M,
        (algebraMap ℂ (Algebra.even d) ((L : ℂ)^2 * vHat p)) •
          (pderiv (plus p) (referenceUV_logDerivative Z (minus p)) +
            referenceUV_logDerivative Z (plus p) * referenceUV_logDerivative Z (minus p)) := by
  dsimp only
  apply referenceUV_couplingLog_of_partition_derivative
  unfold referenceUV_torusPartitionUnit
  simp only [IsUnit.unit_spec, algebraMap_smul]
  exact referenceUV_torusPartitionSeries_couplingDerivative L hL h N M P X heven g plus minus
    vHat hX hp hm

end TiltedIsing.Impl.RG
