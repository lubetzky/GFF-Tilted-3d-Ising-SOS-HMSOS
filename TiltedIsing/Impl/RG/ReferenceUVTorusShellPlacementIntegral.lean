-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellRetainedSlots
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementSupport
public import TiltedIsing.Impl.RG.ReferenceUVTorusRetainedContractionPairing
import Mathlib.Tactic

/-! # Independent block integrals and the shell placement sum

Expand the slots before testing the contraction. For any fixed
placement, only the source tests and the placed external probes
multiply the coordinate of its incoming word.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- A finite algebra substitution commutes with the coordinatewise
pairing of an incoming complex kernel. This permits reconstructing a
block on the common carrier before substituting its shell and external
fields. -/
theorem referenceUV_basisPairing_map
    {X E G J K : Type*} [MeasurableSpace X] [Fintype J] [Fintype K]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup G] [Module ℂ G]
    (μ : VectorMeasure X ℂ) (b : Module.Basis J ℂ E) (c : Module.Basis K ℂ G)
    (T : E →ₗ[ℂ] G) (v : X → E) (h : ∀ j, μ.Integrable (fun x => b.coord j (v x))) :
    T (∑ j, (∫ᵛ x, b.coord j (v x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) • b j) =
      ∑ k, (∫ᵛ x, c.coord k (T (v x)) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) • c k := by
  apply c.ext_elem_iff.mpr
  intro k
  change c.coord k _ = c.coord k _
  let p (l : K) := ∫ᵛ x, c.coord l (T (v x)) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  have hk : c.coord k (∑ l, p l • c l) = p k :=
    congrFun (c.repr_sum_self p) k
  rw [hk]
  unfold p
  have hpoint (x : X) :
      c.coord k (T (v x)) = ∑ j, c.coord k (T (b j)) * b.coord j (v x) := by
    conv_lhs => rw [← b.sum_repr (v x)]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [hpoint]
  rw [VectorMeasure.integral_finsetSum Finset.univ (fun j _ =>
    (h j).const_mul (c.coord k (T (b j))))]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ =>
    (mul_comm _ _).trans (referenceUV_pair_const_mul μ _ (h j) _).symm

private theorem coefficientProduct_integrable_multilinear
    {r : ℕ} {X : Fin r → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (μ i).variation]
    {J E : Type*} [Fintype J] [AddCommGroup E] [Module ℂ E]
    (b : Module.Basis J ℂ E) (F : MultilinearMap ℂ (fun _ : Fin r => E) ℂ)
    (v : ∀ i, X i → E) (hv : ∀ i j, (μ i).Integrable (fun x => b.coord j (v i x))) :
    (referenceUV_coefficientProduct μ).Integrable (fun x => F (fun i => v i (x i))) := by
  have h (x : ∀ i, X i) : F (fun i => v i (x i)) =
      ∑ a : Fin r → J, (∏ i, b.coord (a i) (v i (x i))) * F (fun i => b (a i)) := by
    conv_lhs => rw [← funext (fun i : Fin r => b.sum_repr (v i (x i)))]
    simp only [F.map_sum, F.map_smul_univ, smul_eq_mul, Module.Basis.coord_apply]
  simp_rw [h]
  apply VectorMeasure.Integrable.fun_finsetSum
  intro a _
  exact (referenceUV_coefficientProduct_integrable μ _ (fun i => hv i (a i))).mul_const _

/-- Expand a connected shell contraction of paired blocks into its
placements. The weight of each placement is the product of independently
paired source tests and externally retained fermion phases. -/
theorem referenceUV_shellCumulant_of_blockPairings_eq_placementSum
    {r n d t : ℕ} {X : Fin r → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (μ i).variation]
    (C : Matrix (Fin n) (Fin n) ℂ) (read : Algebra d →ₗ[ℂ] ℂ)
    {J : Type*} [Fintype J] (basis : Module.Basis J ℂ (GaussianExternalAlgebra n d))
    (f : Fin r → ℕ) (v : ∀ i, X i → Fin (f i) → GeneratorSpace n)
    (e : Fin t → GeneratorSpace d)
    (ψ : ∀ i, X i → Fin (f i) → Fin t → ℂ) (φ : ∀ i, X i → ℂ) :
    let P := ∀ i : Fin r, Fin (f i) → Option (Fin t)
    let full := fun i z => φ i z • ExteriorAlgebra.ιMulti ℂ (f i)
      (fun j => (v i z j, ∑ a, ψ i z j a • e a))
    let W := fun (k : P) i z => ExteriorAlgebra.ιMulti ℂ (f i)
      (fun j => (k i j).elim (v i z j, 0) (fun a => (0, e a)))
    let wt := fun (k : P) i (z : X i) => φ i z * ∏ j, (k i j).elim 1 (ψ i z j)
    (∀ i l, (μ i).Integrable (fun z => basis.coord l (full i z))) →
    (∀ k i l, (μ i).Integrable (fun z => wt k i z • basis.coord l (W k i z))) →
    read (gaussianCovarianceJointCumulant C (fun i =>
      ∑ l, (∫ᵛ z, basis.coord l (full i z) ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • basis l)) =
      ∑ k : P, read (gaussianCovarianceJointCumulant C (fun i =>
        ∑ l, (∫ᵛ z, wt k i z • basis.coord l (W k i z)
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • basis l)) := by
  classical
  intro P full W wt hfull hW
  let F := firstSourceCumulantMultilinear (externalCovarianceFunctional (d := d) C) (V := Fin r)
  let B := ContinuousLinearMap.mul ℝ ℂ
  let τ := referenceUV_coefficientProduct μ
  have hpoint (x : ∀ i, X i) :
      F (fun i => full i (x i)) = ∑ k : P, F (fun i => wt k i (x i) • W k i (x i)) := by
    unfold full
    rw [F.map_smul_univ, firstSourceCumulantMultilinear_gaussian,
      referenceUV_shellCumulant_expand_retainedAssignments, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [F.map_smul_univ, firstSourceCumulantMultilinear_gaussian, smul_smul]
    simp only [wt, Finset.prod_mul_distrib, W]
  have hi (k : P) : τ.Integrable (fun x => read (F (fun i => wt k i (x i) • W k i (x i)))) :=
    coefficientProduct_integrable_multilinear μ basis (read.compMultilinearMap F)
      (fun i z => wt k i z • W k i z) (fun i l => by simpa only [map_smul] using hW k i l)
  rw [← referenceUV_coefficientProduct_pair_cumulant μ C full read basis hfull]
  simp_rw [← firstSourceCumulantMultilinear_gaussian]
  change (∫ᵛ x, read (F (fun i => full i (x i))) ∂[B; τ]) = _
  simp_rw [hpoint, map_sum]
  rw [VectorMeasure.integral_finsetSum Finset.univ (fun k _ => hi k)]
  apply Finset.sum_congr rfl
  intro k _
  simpa only [F, firstSourceCumulantMultilinear_gaussian, map_smul] using
    referenceUV_coefficientProduct_pair_cumulant μ C (fun i z => wt k i z • W k i z)
      read basis (fun i l => by simpa only [map_smul] using hW k i l)

/-- In the paired shell sum only placements having each output label
exactly once remain. The vanishing is applied before integration. -/
theorem referenceUV_shellPlacementSum_eq_sum_uniqueLabels
    {r n d : ℕ} {X : Fin r → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (μ i).variation]
    (C : Matrix (Fin n) (Fin n) ℂ) (u : Finset (Fin (2*d)))
    {J : Type*} [Fintype J] (basis : Module.Basis J ℂ (GaussianExternalAlgebra n d))
    (f : Fin r → ℕ) (v : ∀ i, X i → Fin (f i) → GeneratorSpace n)
    (ψ : ∀ i, X i → Fin (f i) → Fin u.card → ℂ) (φ : ∀ i, X i → ℂ) :
    let P := ∀ i : Fin r, Fin (f i) → Option (Fin u.card)
    let E := fun a => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
    let W := fun (k : P) i z => ExteriorAlgebra.ιMulti ℂ (f i)
      (fun j => (k i j).elim (v i z j, 0) (fun a => (0, E a)))
    let wt := fun (k : P) i (z : X i) => φ i z * ∏ j, (k i j).elim 1 (ψ i z j)
    let unique := fun (k : P) => ∀ a : Fin u.card,
      (Finset.univ.filter (fun p : Σ i, Fin (f i) => k p.1 p.2 = some a)).card = 1
    let term := fun (k : P) =>
      (monomialBasis d).coord u (gaussianCovarianceJointCumulant C (fun i =>
        ∑ l, (∫ᵛ z, wt k i z • basis.coord l (W k i z) ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) •
          basis l))
    (∀ k i l, (μ i).Integrable (fun z => wt k i z • basis.coord l (W k i z))) →
    ∑ k : P, term k = ∑ k ∈ Finset.univ.filter unique, term k := by
  classical
  intro P E W wt unique term hW
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k hk hnot
  have hu : ¬ unique k := fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
  unfold unique at hu
  push_neg at hu
  obtain ⟨a, ha⟩ := hu
  unfold term
  have hpair := referenceUV_coefficientProduct_pair_cumulant μ C (fun i z => wt k i z • W k i z)
    ((monomialBasis d).coord u) basis (fun i l => by simpa only [map_smul] using hW k i l)
  simp only [map_smul] at hpair
  rw [← hpair]
  have hz (x : ∀ i, X i) : (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant C (fun i => wt k i (x i) • W k i (x i))) = 0 := by
    rw [← firstSourceCumulantMultilinear_gaussian, MultilinearMap.map_smul_univ, map_smul,
      firstSourceCumulantMultilinear_gaussian]
    rw [referenceUV_shellPlacement_coord_eq_zero_of_labelCount_ne_one C f
      (fun i => v i (x i)) u k a ha, smul_zero]
  simp_rw [hz, VectorMeasure.integral_zero]

/-- A single placement with unique exterior labels pairs with its
retained-position pushforward. A mismatch of chirality or colour
sets the term to zero independently of the Fourier momenta. -/
theorem referenceUV_shellPlacement_pair_retained_of_integrable
    {b n d q : ℕ} {f' q' : Fin b → ℕ}
    (μ : ∀ i : Fin b, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation]
    (C : Matrix (Fin n) (Fin n) ℂ) (u : Finset (Fin (2*d)))
    {J : Type*} [Fintype J] (basis : Module.Basis J ℂ (GaussianExternalAlgebra n d))
    (v : ∀ i, ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) → Fin (f' i) → GeneratorSpace n)
    (k : ∀ i, Fin (f' i) → Option (Fin u.card))
    (hk : referenceUV_hasUniquePlacementLabels k)
    (t : Fin q ≃ Σ i, Fin (q' i))
    (α : Fin u.card → Bool × Bool) (β : ∀ i, Fin (f' i) → Bool × Bool)
    (ψ : Fin u.card → ℝ × ℝ → ℂ) (φ : Fin q → ℝ × ℝ → ℂ)
    (hψ : ∀ a, Measurable (ψ a)) (hφ : ∀ a, Measurable (φ a))
    (bψ : ∀ a y, ‖ψ a y‖ ≤ 1) (bφ : ∀ a y, ‖φ a y‖ ≤ 1) :
    let e := referenceUV_placedSlotEquiv k hk
    let E := fun a => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots k) e t
    let g := fun y : (Fin u.card ⊕ Fin q) → ℝ × ℝ =>
      (∏ a, ψ a (y (.inl a))) * ∏ a, φ a (y (.inr a))
    let wt := fun i (y : (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) =>
      (∏ a : Fin (q' i), φ (t.symm ⟨i,a⟩) (y (.inr a))) *
        ∏ j, (k i j).elim 1 (fun a => if α a = β i j then ψ a (y (.inl j)) else 0)
    let W := fun i y => ExteriorAlgebra.ιMulti ℂ (f' i)
      (fun j => (k i j).elim (v i y j, 0) (fun a => (0, E a)))
    let read := (monomialBasis d).coord u
    let τ := referenceUV_coefficientProduct μ
    let D := fun (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) =>
      read (gaussianCovarianceJointCumulant C (fun i => W i (x i)))
    (∀ i l, (μ i).Integrable (fun y => wt i y • basis.coord l (W i y))) →
    τ.Integrable D →
    read (gaussianCovarianceJointCumulant C (fun i => ∑ l,
      (∫ᵛ y, wt i y • basis.coord l (W i y) ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • basis l)) =
      if ∀ a, α a = β (e a).1 (e a).2.val then
        ∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ;
          (τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep]
      else 0 := by
  classical
  intro e E keep g wt W read τ D hwt hD
  have hg : Measurable g :=
    (Finset.measurable_prod _ fun a _ => (hψ a).comp
      (measurable_pi_apply (Sum.inl a : Fin u.card ⊕ Fin q))).mul
      (Finset.measurable_prod _ fun a _ => (hφ a).comp
        (measurable_pi_apply (Sum.inr a : Fin u.card ⊕ Fin q)))
  have hbg (y) : ‖g y‖ ≤ 1 := by
    simp only [g, norm_mul, norm_prod]
    exact mul_le_one₀ (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => bψ a _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => bφ a _)
  have hprod (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :
      (∏ i, wt i (x i)) = if ∀ a, α a = β (e a).1 (e a).2.val then g (keep x) else 0 := by
    simp only [wt, Finset.prod_mul_distrib]
    rw [referenceUV_placedSlots_labelWeight k e (referenceUV_placedSlotEquiv_apply k hk)
      α β (fun i j a => ψ a (x i (.inl j)))]
    have hsrc : (∏ i, ∏ a : Fin (q' i), φ (t.symm ⟨i,a⟩) (x i (.inr a))) =
        ∏ a, φ a ((keep x) (.inr a)) := by
      rw [← Fintype.prod_sigma']
      symm
      apply Fintype.prod_equiv t
      intro a
      change φ a (x (t a).1 (.inr (t a).2)) =
        φ (t.symm (t a)) (x (t a).1 (.inr (t a).2))
      rw [t.symm_apply_apply]
    rw [hsrc]
    split_ifs
    · exact mul_comm _ _
    · exact mul_zero _
  have hpair := referenceUV_coefficientProduct_pair_cumulant μ C (fun i y => wt i y • W i y)
    read basis (fun i l => by simpa only [map_smul] using hwt i l)
  simp only [map_smul] at hpair
  rw [← hpair]
  have hpoint (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :
      read (gaussianCovarianceJointCumulant C (fun i => wt i (x i) • W i (x i))) =
        (∏ i, wt i (x i)) * D x := by
    rw [← firstSourceCumulantMultilinear_gaussian, MultilinearMap.map_smul_univ, map_smul, smul_eq_mul]
    rw [firstSourceCumulantMultilinear_gaussian]
  simp_rw [hpoint, hprod]
  split_ifs
  · exact (referenceUV_pair_weightedPushforward τ D hD keep
      (referenceUV_torusRetainedSlots_measurable _ e t) g hg 1 hbg).symm
  · simp only [zero_mul, VectorMeasure.integral_zero]

end TiltedIsing.Impl.RG
