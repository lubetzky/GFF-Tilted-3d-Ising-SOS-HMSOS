-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchOrderedPreparedFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTranslatedRemainder
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchResponse
import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPermutation
import TiltedIsing.Impl.Reference.GMT17NativeCovarianceSymmetry
import Mathlib.Tactic

/-! # Restore the complete signed retained-slot sum -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem branchPointSum_permute {s d J : ℕ} {degree : Fin (s + 2) → ℕ}
    (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (r : Fin (s + 2))
    (v : {b : PlaneSlot degree // b.1 ≠ r} → Leg)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (u : Fin (2 * (degree r + 1)) → Leg) (σ : Equiv.Perm (Fin (2 * (degree r + 1)))) :
    let U (u : Fin (2 * (degree r + 1)) → Leg) :=
      secondParentInsertPointChild r (fun b => if h : b.1 ≠ r then v ⟨b, h⟩ else 0) u
    let T (u : Fin (2 * (degree r + 1)) → Leg) :=
      ∑ e, parentOrderedSymbol (dressedLine J z) (fun b => planeFieldAt (U u b)) e γ k
    T (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * T u := by
  classical
  intro U T
  let S (i : Fin (s + 2)) : Equiv.Perm (Fin (2 * (degree i + 1))) :=
    if h : i = r then h.symm ▸ σ else 1
  have hS : S r = σ := dite_eq_left rfl
  have hU : U (u ∘ σ) = U u ∘ Equiv.sigmaCongrRight S := by
    funext b
    obtain ⟨i, j⟩ := b
    by_cases h : i = r
    · subst i
      simp only [U, secondParentInsertPointChild, Function.comp_apply, Equiv.sigmaCongrRight_apply,
        dite_true]
      change u (σ j) = u (S r j)
      rw [hS]
    · simp [U, secondParentInsertPointChild, S, h]
  have hSign : (∏ i, ((Equiv.Perm.sign (S i) : ℤ) : ℂ)) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    rw [Fintype.prod_eq_mul_prod_compl r _]
    have hrest : (∏ i ∈ ({r}ᶜ : Finset (Fin (s + 2))), ((Equiv.Perm.sign (S i) : ℤ) : ℂ)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hn : i ≠ r := by simpa using hi
      simp [S, hn]
    rw [hrest, hS, mul_one]
  have hcov (a b : Leg) : dressedLine J z a b = -dressedLine J z b a :=
    planeCovariance_skew_of_norm_lt_one J hz a b
  dsimp only [T]
  rw [hU]
  have h := secondParent_sum_ordered_permute_inputs (dressedLine J z) hcov (U u) S γ k
  rw [hSign] at h
  exact h

/-- Summing every retained embedding makes the integrated point-field
response alternating in the incoming child. Its equality on prepared
placement series follows from the fixed-embedding Fourier tests. -/
theorem printedBranchPointPreparedFibre_hasSum_of_conserving {s d j : ℕ}
    {degree : Fin (s + 2) → ℕ} (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (r : Fin (s + 2)) (v : {b : PlaneSlot degree // b.1 ≠ r} → Leg)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (hk : ∀ i, k i ∈ allowedModes (j + 2))
    {ι : Type} [Countable ι] {w : ι → ℝ} {P Q : Position → ι → TreeWords} {N : ℕ}
    (hP : PlacedWordControl w P N) (hQ : PlacedWordControl w Q N)
    (hw : Summable fun i => (w i ^ 4)⁻¹) (Echart : TiltedIsing.Impl.RG.InfraredShellData)
    (hEq : ∀ (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (j + 1)) →
      (∑' i, (P 0 i).symbol d c k) = ∑' i, (Q 0 i).symbol d c k) :
    let m := degree r
    let U (u : Fin (2 * (m + 1)) → Leg) :=
      secondParentInsertPointChild r (fun b => if h : b.1 ≠ r then v ⟨b, h⟩ else 0) u
    let T (u : Fin (2 * (m + 1)) → Leg) :=
      ∑ e, parentOrderedSymbol (dressedLine (j + 1) z) (fun b => planeFieldAt (U u b)) e γ k
    ∃ R : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ,
      (∀ V, HasSum (fun x : Position => secondChildTranslationMultilinear m T x V) (R V)) ∧
      ∃ b : ℂ,
        HasSum (fun i => TreeWords.response ((P 0 i).flatMap (prepareWord z)) m R) b ∧
        HasSum (fun i => TreeWords.response ((Q 0 i).flatMap (prepareWord z)) m R) b := by
  classical
  intro m U T
  let I := Fin (2 * (d + 1)) ↪ PlaneSlot degree
  let D (e : I) : PlaneWickDatum (s + 2) d := ⟨degree, e, fun _ => (0, 0)⟩
  let S (e : I) (u : Fin (2 * (m + 1)) → Leg) :=
    parentOrderedSymbol (dressedLine (j + 1) z) (fun b => planeFieldAt (U u b)) e γ k
  choose A hA b hPsum hQsum using fun e : I =>
    printedBranchOrderedPreparedFibre_hasSum_of_conserving z hz (D e) r v γ k hk
      hP hQ hw Echart hEq
  let R : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ := ∑ e : I, A e
  have hR (V : Fin (2 * (m + 1)) → PlaneField) :
      HasSum (fun x : Position => secondChildTranslationMultilinear m T x V) (R V) := by
    have hSplit (x : Position) : secondChildTranslationMultilinear m T x =
        ∑ e : I, secondChildTranslationMultilinear m (S e) x := by
      apply Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne)
      intro u
      change secondChildTranslationMultilinear m T x (fun i => planeFieldAt (u i)) = _
      rw [secondChildTranslationMultilinear_at m T u x, sum_apply]
      calc
        _ = ∑ e : I, translatedChildTerm (S e) u x := by
          simp only [translatedChildTerm, T, S, Finset.mul_sum]
          congr 1
        _ = _ := Finset.sum_congr rfl fun e _ =>
          (secondChildTranslationMultilinear_at m (S e) u x).symm
    simp only [R, sum_apply]
    exact (hasSum_sum (s := Finset.univ) (fun e _ => hA e V)).congr_fun fun x => by
      rw [hSplit, sum_apply]
  have hPerm (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
      R.domDomCongr σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) • R := by
    apply Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne)
    intro u
    change R (fun i => planeFieldAt (u (σ i))) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * R (fun i => planeFieldAt (u i))
    refine (hR (fun i => planeFieldAt ((u ∘ σ) i))).unique
      (((hR (fun i => planeFieldAt (u i))).mul_left ((Equiv.Perm.sign σ : ℤ) : ℂ)).congr_fun fun x => ?_)
    rw [secondChildTranslationMultilinear_at m T (u ∘ σ) x,
      secondChildTranslationMultilinear_at m T u x]
    exact translatedChildTerm_permute T (branchPointSum_permute z hz r v γ k) u σ x
  let a : ℂ := (Nat.factorial (2 * (m + 1)) : ℂ)
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hNorm : R.alternatization.toMultilinearMap = a • R := by
    apply MultilinearMap.ext
    intro V
    simp only [AlternatingMap.coe_multilinearMap, MultilinearMap.alternatization_apply,
      hPerm, smul_apply, smul_eq_mul, Units.smul_def, zsmul_eq_mul]
    have hSign (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (((Equiv.Perm.sign σ : ℤ) : ℂ) * R V) = R V := by
      rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        Int.cast_one, one_mul]
    simp only [hSign, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, a,
      nsmul_eq_mul]
  have heval (W : TreeWords) :
      W.response m R = a⁻¹ * ∑ e : I, W.response m (A e).alternatization.toMultilinearMap := by
    have h₁ : W.response m R.alternatization.toMultilinearMap =
        ∑ e : I, W.response m (A e).alternatization.toMultilinearMap := by
      have hmap : R.alternatization.toMultilinearMap =
          ∑ e : I, (A e).alternatization.toMultilinearMap := by
        apply MultilinearMap.ext
        intro V
        simp only [R, map_sum, sum_apply, AlternatingMap.coe_multilinearMap]
      rw [hmap]
      simpa only [one_mul, one_smul] using branch_response_sum (Finset.univ : Finset I)
        (fun _ => (1 : ℂ)) (fun e => (A e).alternatization.toMultilinearMap) W
    have h₂ : W.response m (a • R : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ) = a * W.response m R := by
      simpa only [Finset.sum_singleton] using branch_response_sum ({()} : Finset Unit)
        (fun _ => a) (fun _ => R) W
    rw [← h₁, hNorm, h₂, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  refine ⟨R, hR, a⁻¹ * ∑ e : I, b e, ?_, ?_⟩
  · exact ((hasSum_sum (s := Finset.univ) (fun e _ => hPsum e)).mul_left _).congr_fun
      (fun p => heval _)
  · exact ((hasSum_sum (s := Finset.univ) (fun e _ => hQsum e)).mul_left _).congr_fun
      (fun p => heval _)

end TiltedIsing.Impl.Reference.GMT17Printed
