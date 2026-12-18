-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! # Full deletion histories for tagged quartic corrections -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

private theorem zipWith_ofFn {α β γ : Type*} {n : ℕ} (f : α → β → γ)
    (a : Fin n → α) (b : Fin n → β) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => f (a i) (b i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.ofFn_succ, List.zipWith_cons_cons, ih]

/-- Realize the two prescribed original-slot permutations by native row and
column deletions. The sign is the product of the two permutation signs,
including the changes of slot indices after each deletion. -/
theorem physicalT3_fullCorrectionHistory_of_perms
    {q : ℕ} (σ τ : Equiv.Perm (Fin q)) :
    ∃ h : ContractionHistory q q,
      contractionHistoryBlack h = List.ofFn σ ∧
      contractionHistoryWhite h = List.ofFn τ ∧
      contractionHistorySign h = σ.sign * τ.sign := by
  induction q with
  | zero =>
    have hσ : σ = 1 := Subsingleton.elim _ _
    have hτ : τ = 1 := Subsingleton.elim _ _
    subst σ τ
    exact ⟨(), rfl, rfl, by simp [contractionHistorySign]⟩
  | succ q ih =>
    cases q with
    | zero =>
      have hσ : σ = 1 := by
        apply Equiv.ext
        intro i
        apply Fin.ext
        change (σ i).val = i.val
        have := (σ i).isLt
        have := i.isLt
        omega
      have hτ : τ = 1 := by
        apply Equiv.ext
        intro i
        apply Fin.ext
        change (τ i).val = i.val
        have := (τ i).isLt
        have := i.isLt
        omega
      subst σ τ
      exact ⟨(0, 0, ()), rfl, rfl, by simp [contractionHistorySign]⟩
    | succ q =>
      obtain ⟨⟨i, σ'⟩, rfl⟩ := Equiv.Perm.decomposeFin'.symm.surjective σ
      obtain ⟨⟨j, τ'⟩, rfl⟩ := Equiv.Perm.decomposeFin'.symm.surjective τ
      obtain ⟨h, hb, hw, hs⟩ := ih σ' τ'
      refine ⟨(i,j,h), ?_, ?_, ?_⟩
      · rw [contractionHistoryBlack, hb, Equiv.Perm.decomposeFin'_symm]
        conv_rhs => rw [List.ofFn_succ]
        simp only [Equiv.Perm.decomposeFin'Symm_zero,
          Equiv.Perm.decomposeFin'Symm_succ, List.map_ofFn, Function.comp_def]
      · rw [contractionHistoryWhite, hw, Equiv.Perm.decomposeFin'_symm]
        conv_rhs => rw [List.ofFn_succ]
        simp only [Equiv.Perm.decomposeFin'Symm_zero,
          Equiv.Perm.decomposeFin'Symm_succ, List.map_ofFn, Function.comp_def]
      · rw [contractionHistorySign, hs, Equiv.Perm.decomposeFin'_symm,
          Equiv.Perm.decomposeFin'_symm, Equiv.Perm.sign_decomposeFin'Symm,
          Equiv.Perm.sign_decomposeFin'Symm, pow_add]
        ac_rfl

/-- For a full correction tree, enumerate the required pairs in tree-edge
order. Re-enumerating the pairs changes both permutation signs together,
so the net deletion sign and the product in path order are preserved. -/
theorem physicalT3_fullCorrectionHistory_of_edges
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ} (es : List (ForestPair V))
    (hs : es.length = q) (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ)
    (σ τ ρ : Equiv.Perm (Fin q))
    (hedge : ∀ i : Fin es.length,
      s(b (σ (ρ (Fin.cast hs i))), w (τ (ρ (Fin.cast hs i)))) =
        s((es.get i).1.1, (es.get i).1.2)) :
    ∃ h : ContractionHistory q es.length,
      ContractionHistoryCompatible es b w h ∧
      contractionHistoryBlack h = List.ofFn (σ * ρ) ∧
      contractionHistoryWhite h = List.ofFn (τ * ρ) ∧
      contractionHistorySign h = σ.sign * τ.sign ∧
      contractionCovarianceProduct C h = ∏ i, C (σ i) (τ i) := by
  cases hs
  obtain ⟨h, hb, hw, hsign⟩ := physicalT3_fullCorrectionHistory_of_perms (σ * ρ) (τ * ρ)
  refine ⟨h, ?_, hb, hw, ?_, ?_⟩
  · rw [jetKernelOneStep_history_compatible_slots, hb, hw, zipWith_ofFn]
    let endpoints (e : ForestPair V) := s(e.1.1, e.1.2)
    have hmap : List.ofFn (endpoints ∘ es.get) = es.map endpoints :=
      (List.map_ofFn (f := es.get) (g := endpoints)).symm.trans
        (congrArg (List.map endpoints) (List.ofFn_get es))
    exact (congrArg List.ofFn (funext hedge)).trans hmap
  · rw [hsign, map_mul, map_mul]
    have hρ : ρ.sign * ρ.sign = 1 := by
      rcases Int.units_eq_one_or ρ.sign with hρ | hρ <;> simp [hρ]
    calc
      _ = (σ.sign * τ.sign) * (ρ.sign * ρ.sign) := by ac_rfl
      _ = _ := by rw [hρ, mul_one]
  · rw [jetKernelOneStep_history_covariance_slots, hb, hw, zipWith_ofFn, List.prod_ofFn]
    exact Fintype.prod_equiv ρ _ _ (fun _ => rfl)

end TiltedIsing.Impl.RG.Packet3
