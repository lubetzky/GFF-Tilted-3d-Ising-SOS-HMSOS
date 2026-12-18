-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityWickCycleRegroup
public import TiltedIsing.Impl.RG.ReferenceDensityPairOccurrences
import Mathlib.Tactic

/-! # Grouping the finite Wick expansion by current cycles

Each complete current carries a density matrix and one covariance. Summing
the white labels against the diagonal covariance leaves independent black
labels. Those labels and the signed permutations factor over free-current
blocks before the cutoff is removed (§5.7.3 [`sec:height-gaussianity`]).
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- One signed cycle sum, including the finite retained-mode sums. -/
@[expose] noncomputable def referenceDensityGroupedCycleWeight
    {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] (D : A → I → I → ℂ) (G : I → ℂ) : ℂ :=
  ∑ b : A → I, ∑ σ : {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j},
    ((Equiv.Perm.sign σ.val : ℤ) : ℂ) * ∏ i, D i (b i) (b (σ.val i)) * G (b i)

/-- The exact-cycle grouping commutes with the sum over Fourier labels, so
each free-current factor includes its own unrestricted retained-label sum. -/
theorem referenceDensityWickExactCycleSum_eq_grouped
    {A B I : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype I]
    (f : A → B) (D : A → I → I → ℂ) (G : I → ℂ) :
    (∑ b : A → I, ∑ σ : {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j ↔ f i = f j},
      ((Equiv.Perm.sign σ.val : ℤ) : ℂ) * ∏ i, D i (b i) (b (σ.val i)) * G (b i)) =
      ∏ j : B, referenceDensityGroupedCycleWeight
        (fun i : {i : A // f i = j} => D i.val) G := by
  have hc (b : A → I) := referenceDensityWickFactorizedSignedCycleSum f
    (fun i j => D j (b j) (b i) * G (b j))
  simp_rw [hc]
  unfold referenceDensityGroupedCycleWeight
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  let e : (A → I) ≃ ((j : B) → {i : A // f i = j} → I) :=
    { toFun := fun b _ i => b i.val
      invFun := fun b i => b (f i) ⟨i, rfl⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro b
        funext j i
        obtain ⟨i, rfl⟩ := i
        rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- A diagonal covariance identifies the white label at each current with
the black label of its Wick successor. This introduces no restriction on
the surviving label variables, including repeats. -/
theorem referenceDensityWickSum_diagonal
    {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I]
    (D : A → I → I → ℂ) (G : I → ℂ) (σ : Equiv.Perm A) :
    (∑ w : A → I, ∑ b : A → I, (∏ i, D i (b i) (w i)) *
      (∏ i, Matrix.diagonal G (b (σ i)) (w i))) =
      ∑ b : A → I, ∏ i, D i (b i) (b (σ i)) * G (b i) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single (b ∘ σ)]
  · simp only [Function.comp_apply, Matrix.diagonal_apply_eq, Finset.prod_mul_distrib]
    congr 1
    exact Fintype.prod_equiv σ (fun i => G (b (σ i))) (fun i => G (b i)) (fun _ => rfl)
  · intro w _ hw
    have h : ∃ i, w i ≠ b (σ i) := by
      by_contra! h
      exact hw (funext h)
    obtain ⟨i, hi⟩ := h
    have hz : (∏ j, Matrix.diagonal G (b (σ j)) (w j)) = 0 :=
      Finset.prod_eq_zero (f := fun j => Matrix.diagonal G (b (σ j)) (w j))
        (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi.symm)
    rw [hz, mul_zero]
  · simp

/-- The connected Wick sum is finite over cycle partitions. The
connectivity indicator can be evaluated on any representative, because
it depends only on which currents belong to the same free cycle. -/
theorem referenceDensityConnectedWick_eq_grouped
    {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] {q : ℕ}
    (owner : Fin q → V) (D : Fin q → I → I → ℂ) (G : I → ℂ) :
    let P : Equiv.Perm (Fin q) → Setoid (Fin q) := Equiv.Perm.SameCycle.setoid
    (∑ a : Fin q → I × I, (∏ i, D i (a i).1 (a i).2) *
      ∑ σ : Equiv.Perm (Fin q),
        if (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ then
          gaussianMomentCoefficient ((Matrix.diagonal G).submatrix
            (fun i => (a i).1) (fun i => (a i).2)) σ else 0) =
      ∑ S ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))).image P,
        if ∃ σ, P σ = S ∧
          (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ then
          ∏ j : Quotient S, referenceDensityGroupedCycleWeight
            (fun i : {i : Fin q // Quotient.mk S i = j} => D i.val) G
        else 0 := by
  intro P
  have hW (σ : Equiv.Perm (Fin q)) :
      (∑ a : Fin q → I × I, (∏ i, D i (a i).1 (a i).2) *
        gaussianMomentCoefficient ((Matrix.diagonal G).submatrix
          (fun i => (a i).1) (fun i => (a i).2)) σ) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∑ b : Fin q → I, ∏ i, D i (b i) (b (σ i)) * G (b i) := by
    let e : (Fin q → I × I) ≃ (Fin q → I) × (Fin q → I) := (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => I) (fun _ => I)).trans
      (Equiv.prodComm _ _)
    let F (w b : Fin q → I) :=
      (∏ i, D i (b i) (w i)) * ∏ i, Matrix.diagonal G (b (σ i)) (w i)
    simp only [gaussianMomentCoefficient, Matrix.submatrix_apply]
    simp_rw [mul_left_comm (∏ i, D i _ _) ((Equiv.Perm.sign σ : ℤ) : ℂ), ← Finset.mul_sum]
    congr 1
    have he := Fintype.sum_equiv e (fun a => F (fun i => (a i).2) (fun i => (a i).1))
      (fun wb => F wb.1 wb.2) (fun _ => rfl)
    rw [he, Fintype.sum_prod_type]
    exact referenceDensityWickSum_diagonal D G σ
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hc (σ : Equiv.Perm (Fin q)) :
      (∑ a : Fin q → I × I, (∏ i, D i (a i).1 (a i).2) *
        if (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ then
          gaussianMomentCoefficient ((Matrix.diagonal G).submatrix
            (fun i => (a i).1) (fun i => (a i).2)) σ else 0) =
      if (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∑ b : Fin q → I, ∏ i, D i (b i) (b (σ i)) * G (b i)
      else 0 := by
    split_ifs <;> simp only [mul_zero, Finset.sum_const_zero, hW]
  simp_rw [hc]
  rw [← Finset.sum_fiberwise_of_maps_to (fun σ hσ => Finset.mem_image_of_mem P hσ)]
  apply Finset.sum_congr rfl
  intro S _
  let f := Quotient.mk S
  have hP (σ : Equiv.Perm (Fin q)) : P σ = S ↔
      ∀ i j, σ.SameCycle i j ↔ f i = f j := by
    constructor
    · intro h i j
      exact (show P σ i j ↔ S i j from h ▸ Iff.rfl).trans
        ⟨Quotient.sound, Quotient.exact⟩
    · intro h
      ext i j
      exact (h i j).trans ⟨Quotient.exact, Quotient.sound⟩
  have hc' (σ : Equiv.Perm (Fin q)) (hσ : P σ = S) :
      (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ ↔
        ∃ τ, P τ = S ∧ (diracWickContractionGraph owner owner τ).reachableSetoid = ⊤ := by
    refine ⟨fun h => ⟨σ, hσ, h⟩, ?_⟩
    rintro ⟨τ, hτ, h⟩
    rwa [referenceDensityWickGraph_reachableSetoid_eq_of_sameCycles owner σ τ
      (fun i j => ((hP σ).mp hσ i j).trans (((hP τ).mp hτ i j).symm))]
  by_cases h : ∃ σ, P σ = S ∧
      (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤
  · rw [ite_eq_left h]
    trans ∑ σ : {σ : Equiv.Perm (Fin q) // ∀ i j, σ.SameCycle i j ↔ f i = f j},
      ((Equiv.Perm.sign σ.val : ℤ) : ℂ) *
        ∑ b : Fin q → I, ∏ i, D i (b i) (b (σ.val i)) * G (b i)
    · have he (σ : Equiv.Perm (Fin q)) :
          σ ∈ Finset.univ.filter (fun τ => P τ = S) ↔
            ∀ i j, σ.SameCycle i j ↔ f i = f j := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP]
      let weight (σ : Equiv.Perm (Fin q)) := ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ b : Fin q → I, ∏ i, D i (b i) (b (σ i)) * G (b i)
      refine Eq.trans ?_ (Finset.sum_subtype _ he weight)
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [ite_eq_left ((hc' σ (Finset.mem_filter.mp hσ).2).mpr h)]
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Eq.trans ?_ (referenceDensityWickExactCycleSum_eq_grouped f D G)
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr ?_ fun τ _ => rfl
      exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro σ hσ
    rw [ite_eq_right (fun hconn => h ((hc' σ (Finset.mem_filter.mp hσ).2).mp hconn))]

end TiltedIsing.Impl.RG
