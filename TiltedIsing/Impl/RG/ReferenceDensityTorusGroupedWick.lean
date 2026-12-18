-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityGroupedWick
public import TiltedIsing.Impl.RG.ReferenceDensityTorusZeroMode
import Mathlib.Tactic

/-! # Physical inputs to the connected cycle grouping

This specializes the diagonal Wick regrouping to the normalized torus
density matrices on the common retained carrier (§5.7.3 [`sec:height-gaussianity`]).
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The grouped connected Wick weight of selected complete Fourier vertices. -/
@[expose] noncomputable def referenceDensityTorusGroupedWickWeight
    (L : ℝ) (hL : 0 < L) (N : ℕ) {V : Type*} [Fintype V] [LinearOrder V]
    (degree : V → ℕ) (χ : (v : V) → Fin (degree v) → Bool)
    (p : (v : V) → Fin (degree v) → ℤ × ℤ) : ℂ :=
  let q := Fintype.card (Σ v, Fin (degree v))
  let e : (Σ v, Fin (degree v)) ≃ Fin q := Fintype.equivFin _
  let owner (i : Fin q) := (e.symm i).1
  let P : Equiv.Perm (Fin q) → Setoid (Fin q) := Equiv.Perm.SameCycle.setoid
  let D (i : Fin q) := referenceDensityTorusDensityMatrix L hL N
    (χ (e.symm i).1 (e.symm i).2) (p (e.symm i).1 (e.symm i).2)
  let G i := (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
    (referenceDensityTorusDecode L hL N i).1 (referenceDensityTorusDecode L hL N i).2
  (referenceDensityPairedOccurrenceFamily owner).wickSign *
    ∑ S ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))).image P,
      if ∃ σ, P σ = S ∧ (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ then
        ∏ j : Quotient S, referenceDensityGroupedCycleWeight
          (fun i : {i : Fin q // Quotient.mk S i = j} => D i.val) G
      else 0

/-- A selected complete Fourier word is the sum over its connected free-cycle
partitions. Each factor uses the diagonal covariance and the density matrix
on the exact cutoff carrier. -/
theorem referenceDensityTorusSelectedDensityLog_eq_grouped
    (L : ℝ) (hL : 0 < L) (N : ℕ) {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (degree : V → ℕ) (χ : (v : V) → Fin (degree v) → Bool)
    (p : (v : V) → Fin (degree v) → ℤ × ℤ) :
    let K := referenceDensityTorusFullKernel L hL N
    let E := gaussianExpectationLinearMap K (referenceDensityTorusFullKernelDet_ne_zero L hL N)
    let X := fun v => (List.ofFn fun i =>
      referenceDensityTorusDensityFourier L hL N (χ v i) (p v i)).prod
    (firstSourceExternalLogMomentPolynomial (fun S : Finset V =>
      E ((S.sort (· ≤ ·)).map X).prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset V)) =
      referenceDensityTorusGroupedWickWeight L hL N degree χ p := by
  intro K E X
  unfold referenceDensityTorusGroupedWickWeight
  dsimp only
  let q := Fintype.card (Σ v, Fin (degree v))
  let e : (Σ v, Fin (degree v)) ≃ Fin q := Fintype.equivFin _
  let owner (i : Fin q) := (e.symm i).1
  let D (i : Fin q) := referenceDensityTorusDensityMatrix L hL N
    (χ (e.symm i).1 (e.symm i).2) (p (e.symm i).1 (e.symm i).2)
  let G i := (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
    (referenceDensityTorusDecode L hL N i).1 (referenceDensityTorusDecode L hL N i).2
  rw [referenceDensityTorusSelectedDensityLog_eq_connectedWick L hL N degree χ p]
  have hK : (K⁻¹).transpose = Matrix.diagonal G :=
    referenceDensityTorusFullKernel_inv_transpose L hL N
  rw [hK, ← referenceDensityConnectedWick_eq_grouped owner D G]
  rw [Finset.mul_sum]
  let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
  let F := fun (b : Fin q → Fin d × Fin d) =>
    ∑ σ : Equiv.Perm (Fin q),
      if (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ then
        gaussianMomentCoefficient ((Matrix.diagonal G).submatrix
          (fun i => (b i).1) (fun i => (b i).2)) σ else 0
  let reindex : ((v : V) → Fin (degree v) → Fin d × Fin d) ≃ (Fin q → Fin d × Fin d) :=
    { toFun := fun a i => a (e.symm i).1 (e.symm i).2
      invFun := fun b v j => b (e ⟨v, j⟩)
      left_inv := by
        intro a
        funext v j
        let B := fun (i : Σ v, Fin (degree v)) => a i.1 i.2
        change B (e.symm (e ⟨v, j⟩)) = B ⟨v, j⟩
        rw [e.symm_apply_apply]
      right_inv := by intro b; funext i; simp }
  apply Fintype.sum_equiv reindex
  intro a
  have hpair (i : Fin q) : reindex a i = a (e.symm i).1 (e.symm i).2 := by
    rfl
  have hprod : (∏ v, ∏ j,
      referenceDensityTorusDensityMatrix L hL N (χ v j) (p v j) (a v j).1 (a v j).2) =
      ∏ i : Fin q, D i (reindex a i).1 (reindex a i).2 := by
    rw [← Fintype.prod_sigma']
    apply Fintype.prod_equiv e
    intro i
    rw [hpair]
    dsimp only [D]
    rw [e.symm_apply_apply]
  change (∏ v, ∏ j,
    referenceDensityTorusDensityMatrix L hL N (χ v j) (p v j) (a v j).1 (a v j).2) *
      ((referenceDensityPairedOccurrenceFamily owner).wickSign *
        F (fun i => a (e.symm i).1 (e.symm i).2)) = _
  rw [hprod, ← funext hpair]
  rw [mul_left_comm]
  congr 1
  congr 1
  unfold F
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤
  · simp only [h, ite_true, gaussianMomentCoefficient, Matrix.submatrix_apply, Matrix.diagonal, Matrix.of_apply]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  · simp only [h, ite_false]

/-- Regroup every summand of the full mixed polarized coefficient. The
potential and source weights are unchanged by the cycle partition. -/
theorem referenceDensityTorusPolarizedCoefficient_eq_grouped
    (L : ℝ) (hL : 0 < L) (N : ℕ) (vHat : (ℤ × ℤ) → ℂ)
    {m : ℕ} (hm : 0 < m) (J : Fin m → ReferenceDensityTorusSource) (r : ℕ) :
    let A : (i : Fin m ⊕ₗ Fin r) → Type := fun i =>
      match i with
      | .inl j => {a // a ∈ J j}
      | .inr _ => {p // p ∈ referenceDensityTorusDifferenceSet L hL N}
    letI : (i : Fin m ⊕ₗ Fin r) → Fintype (A i) := fun i =>
      match i with
      | .inl j => inferInstanceAs (Fintype {a // a ∈ J j})
      | .inr _ => inferInstanceAs (Fintype {p // p ∈ referenceDensityTorusDifferenceSet L hL N})
    let c (i : Fin m ⊕ₗ Fin r) : A i → ℂ :=
      match i with
      | .inl _ => fun a => a.val.coefficient
      | .inr _ => fun p => (L : ℂ)^2 * vHat p.val
    let degree : (Fin m ⊕ₗ Fin r) → ℕ := fun i =>
      match i with
      | .inl _ => 1
      | .inr _ => 2
    let χ (a : (i : Fin m ⊕ₗ Fin r) → A i) (i : Fin m ⊕ₗ Fin r) : Fin (degree i) → Bool :=
      match i with
      | .inl j => fun _ => (a (Sum.inl j)).val.chirality
      | .inr _ => fun k => decide (k.val = 0)
    let p (a : (i : Fin m ⊕ₗ Fin r) → A i) (i : Fin m ⊕ₗ Fin r) : Fin (degree i) → ℤ × ℤ :=
      match i with
      | .inl j => fun _ => (a (Sum.inl j)).val.momentum
      | .inr j => fun k => if k.val = 0 then (a (Sum.inr j)).val else -(a (Sum.inr j)).val
    referenceDensityTorusPolarizedCoefficient L hL N vHat J r =
      (r.factorial : ℂ)⁻¹ * ∑ a : (i : Fin m ⊕ₗ Fin r) → A i,
        (∏ i, c i (a i)) * referenceDensityTorusGroupedWickWeight L hL N degree (χ a) (p a) := by
  intro A c degree χ p
  letI : Nonempty (Fin m ⊕ₗ Fin r) := ⟨Sum.inl ⟨0, hm⟩⟩
  rw [referenceDensityTorusPolarizedCoefficient_eq_sum L hL N vHat J r]
  congr 1
  refine Finset.sum_congr (by ext a; simp) fun a _ => ?_
  congr 1
  have hX : (fun v : Fin m ⊕ₗ Fin r =>
      (match (motive := (v : Fin m ⊕ₗ Fin r) → A v → Grassmann.Algebra
          (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) v with
      | Sum.inl _ => fun a =>
          referenceDensityTorusDensityFourier L hL N a.val.chirality a.val.momentum
      | Sum.inr _ => fun p => referenceDensityTorusDensityFourier L hL N true p.val *
          referenceDensityTorusDensityFourier L hL N false (-p.val)) (a v)) =
      (fun v : Fin m ⊕ₗ Fin r => (List.ofFn fun i =>
        referenceDensityTorusDensityFourier L hL N (χ a v i) (p a v i)).prod) := by
    funext v
    change Fin m ⊕ Fin r at v
    cases v with
    | inl j => simp [degree, χ, p, List.ofFn_succ]
    | inr j => simp [degree, χ, p, List.ofFn_succ]
  refine Eq.trans ?_ (referenceDensityTorusSelectedDensityLog_eq_grouped L hL N degree (χ a) (p a))
  apply congrArg (fun M : Finset (Fin m ⊕ₗ Fin r) → ℂ =>
    (firstSourceExternalLogMomentPolynomial M).coeff
      (firstSourceLabelDegree (Finset.univ : Finset (Fin m ⊕ₗ Fin r))))
  funext S
  apply congrArg (gaussianExpectationLinearMap (referenceDensityTorusFullKernel L hL N)
    (referenceDensityTorusFullKernelDet_ne_zero L hL N))
  apply congrArg List.prod
  apply List.map_congr_left
  intro v _
  exact congrFun hX v

end TiltedIsing.Impl.RG
