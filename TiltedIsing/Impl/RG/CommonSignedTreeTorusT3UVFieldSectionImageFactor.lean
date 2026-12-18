-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPrincipalHistoryTelescope
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Factor the receiving images on one original native history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvField_tailReceivingProduct_sum {A : Type*} {d l : ℕ}
    (I : Fin d → Type*) [∀ i, Fintype (I i)]
    (root : A) (point : ∀ i, I i → A) (weight : ∀ i, I i → ℂ)
    (b : ℂ) (receive : Fin l → A → ℂ) (π : Fin l ≃ Fin (d+1)) :
    (∑ u : (∀ i, I i), (∏ i, weight i (u i)) *
      (b * ∏ j, receive j (@Fin.cons d (fun _ => A) root (fun i => point i (u i)) (π j)))) =
    b * ∏ j, @Fin.cons d (fun _ => ℂ) (receive j root)
      (fun i => ∑ u : I i, weight i u * receive j (point i u)) (π j) := by
  let b₀ := b * receive (π.symm 0) root
  let f (i : Fin d) (u : I i) := weight i u * receive (π.symm i.succ) (point i u)
  have hTerm (u : ∀ i, I i) :
      (∏ i, weight i (u i)) *
        (b * ∏ j, receive j (@Fin.cons d (fun _ => A) root (fun i => point i (u i)) (π j))) =
        b₀ * ∏ i, f i (u i) := by
    let v (i : Fin (d+1)) := receive (π.symm i) (@Fin.cons d (fun _ => A) root (fun i => point i (u i)) i)
    have hProd : (∏ j, receive j (@Fin.cons d (fun _ => A) root (fun i => point i (u i)) (π j))) =
        ∏ i, v i := by
      simpa only [Function.comp_apply, v, Equiv.symm_apply_apply] using (Equiv.prod_comp π v)
    rw [hProd, Fin.prod_univ_succ]
    simp only [b₀, f, v, Fin.cons_zero, Fin.cons_succ, Finset.prod_mul_distrib]
    ring
  let w (i : Fin (d+1)) := @Fin.cons d (fun _ => ℂ) (receive (π.symm i) root)
    (fun j => ∑ u : I j, weight j u * receive (π.symm i) (point j u)) i
  have hProd : (∏ j, @Fin.cons d (fun _ => ℂ) (receive j root)
        (fun i => ∑ u : I i, weight i u * receive j (point i u)) (π j)) = ∏ i, w i := by
    simpa only [Function.comp_apply, w, Equiv.symm_apply_apply] using (Equiv.prod_comp π w)
  rw [hProd, Fin.prod_univ_succ]
  simp only [hTerm, ← Finset.mul_sum, b₀, w, Fin.cons_zero, Fin.cons_succ, ← mul_assoc]
  exact congrArg ((b * receive (π.symm 0) root) * ·) (Fintype.prod_sum f).symm

/-- Summing independently over the finite nonroot lifts changes only
the corresponding receiving factors on the original native history. -/
theorem uvFieldPrincipalHistoryRow_sum_tailImages
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {A : Type*} {d k : ℕ} (h : UVNativeFieldHistory T k)
    (I : Fin d → Type*) [∀ i, Fintype (I i)]
    (root : A) (point : ∀ i, I i → A) (weight : ∀ i, I i → ℂ)
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → A → ℂ)
    (σ : Equiv.Perm (Fin (d+1))) :
    (∑ u : (∀ i, I i), (∏ i, weight i (u i)) *
      uvFieldPrincipalHistoryRow F β ξ hT cut y C receive h
        (@Fin.cons d (fun _ => A) root (fun i => point i (u i)) ∘ σ)) =
    uvFieldPrincipalHistoryRow F β ξ hT cut y C
      (fun p => @Fin.cons d (fun _ => ℂ) (receive p root)
        (fun i => ∑ u : I i, weight i u * receive p (point i u))) h σ := by
  by_cases e : d+1 = physicalT3OuterEmittedDegree h.val
  · simp only [uvFieldPrincipalHistoryRow, dite_eq_left e, Function.comp_apply]
    exact uvField_tailReceivingProduct_sum I root point weight _
      (fun j => receive (physicalT3OuterEmittingLabel h.val j)) ((finCongr e.symm).trans σ)
  · simp only [uvFieldPrincipalHistoryRow, dite_eq_right e, mul_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.RG.Packet3
