-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedSelection
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

/-! # Intermediate retained permutations in a two-shell contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The two directed determinants on one original word, in order of
integration. The final weight reads the surviving occurrences. -/
@[expose] noncomputable def printedPreparedContourTwoFastBlocks {p q N M n : ℕ}
    (h₀ : p + p + M = n) (h₁ : q + q + N = M)
    (L₀ L₁ : Position → Position → ℂ) (x : Fin n → Position)
    (G : (Fin N → Position) → ℂ) : ℂ :=
  let Y (i : Fin M) := x (Fin.cast h₀ (Fin.natAdd (p + p) i))
  printedPreparedDirectedPhysicalDet L₀
    (fun i => x (Fin.cast h₀ (Fin.castAdd M (Fin.castAdd p i))))
    (fun j => x (Fin.cast h₀ (Fin.castAdd M (Fin.natAdd p j)))) *
  (printedPreparedDirectedPhysicalDet L₁
    (fun i => Y (Fin.cast h₁ (Fin.castAdd N (Fin.castAdd q i))))
    (fun j => Y (Fin.cast h₁ (Fin.castAdd N (Fin.natAdd q j)))) *
  G (fun i => Y (Fin.cast h₁ (Fin.natAdd (q + q) i))))

/-- The intermediate retained-order factorial removes the redundant
intermediate permutation sum. The remaining single signed order still
retains both directed determinants, each with its own normalization. -/
theorem printedPreparedContour_nestedFastSum_eq_single_order {p q N M n : ℕ}
    (h₀ : p + p + M = n) (h₁ : q + q + N = M)
    (L₀ L₁ : Position → Position → ℂ) (x : Fin n → Position)
    (G : (Fin N → Position) → ℂ) :
    printedPreparedFibreFactor M *
      printedPreparedContourOrderedFastSum h₀ L₀ x
        (fun y => printedPreparedContourOrderedFastSum h₁ L₁ y G) =
      ((pairNormalization p / (p.factorial : ℂ)^2) *
        (pairNormalization q / (q.factorial : ℂ)^2)) *
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
          printedPreparedContourTwoFastBlocks h₀ h₁ L₀ L₁ (x ∘ σ) G := by
  classical
  let E : Fin (p + p) ⊕ Fin M ≃ Fin n := finSumFinEquiv.trans (finCongr h₀)
  have hE₀ (i : Fin (p + p)) : E (.inl i) = Fin.cast h₀ (Fin.castAdd M i) := by
    simp only [E, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply]
  have hE₁ (i : Fin M) : E (.inr i) = Fin.cast h₀ (Fin.natAdd (p + p) i) := by
    simp only [E, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply]
  let lift (τ : Equiv.Perm (Fin M)) := E.permCongr (Equiv.sumCongr (Equiv.refl (Fin (p + p))) τ)
  have hfix (τ : Equiv.Perm (Fin M)) (i : Fin (p + p)) :
      lift τ (Fin.cast h₀ (Fin.castAdd M i)) = Fin.cast h₀ (Fin.castAdd M i) := by
    rw [← hE₀]
    simp [lift, Equiv.permCongr_apply]
  have hmove (τ : Equiv.Perm (Fin M)) (i : Fin M) :
      lift τ (Fin.cast h₀ (Fin.natAdd (p + p) i)) = Fin.cast h₀ (Fin.natAdd (p + p) (τ i)) := by
    rw [← hE₁, ← hE₁]
    simp [lift, Equiv.permCongr_apply]
  have hsign (τ : Equiv.Perm (Fin M)) : Equiv.Perm.sign (lift τ) = Equiv.Perm.sign τ := by
    simp only [lift, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
    change (Equiv.Perm.sign (1 : Equiv.Perm (Fin (p + p)))) * Equiv.Perm.sign τ = _
    rw [map_one, one_mul]
  let A (σ : Equiv.Perm (Fin n)) :=
    printedPreparedDirectedPhysicalDet L₀
      (fun i => x (σ (Fin.cast h₀ (Fin.castAdd M (Fin.castAdd p i)))))
      (fun j => x (σ (Fin.cast h₀ (Fin.castAdd M (Fin.natAdd p j)))))
  let Y (σ : Equiv.Perm (Fin n)) (i : Fin M) := x (σ (Fin.cast h₀ (Fin.natAdd (p + p) i)))
  let B (y : Fin M → Position) :=
    printedPreparedDirectedPhysicalDet L₁
      (fun i => y (Fin.cast h₁ (Fin.castAdd N (Fin.castAdd q i))))
      (fun j => y (Fin.cast h₁ (Fin.castAdd N (Fin.natAdd q j)))) *
    G (fun i => y (Fin.cast h₁ (Fin.natAdd (q + q) i)))
  let W (σ : Equiv.Perm (Fin n)) :=
    (Equiv.Perm.sign σ : ℂ) * (A σ * B (Y σ))
  let T (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin M)) :=
    (Equiv.Perm.sign σ : ℂ) * (A σ * ((Equiv.Perm.sign τ : ℂ) * B (Y σ ∘ τ)))
  have hT (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin M)) :
      T σ τ = W (σ * lift τ) := by
    have hY : Y (σ * lift τ) = Y σ ∘ τ := by
      funext i
      simp only [Y, Equiv.Perm.mul_apply, hmove, Function.comp_apply]
    have hA : A (σ * lift τ) = A σ := by
      simp only [A, Equiv.Perm.mul_apply, hfix]
    simp only [T, W, hA, hY, map_mul, Units.val_mul, Int.cast_mul, hsign]
    ring
  have hSum (τ : Equiv.Perm (Fin M)) :
      (∑ σ, T σ τ) = ∑ σ, W σ := by
    exact Fintype.sum_equiv (Equiv.mulRight (lift τ)) _ _ (fun σ => hT σ τ)
  let c₀ := pairNormalization p / (p.factorial : ℂ)^2
  let c₁ := pairNormalization q / (q.factorial : ℂ)^2
  change printedPreparedFibreFactor M * (c₀ *
    ∑ σ, (Equiv.Perm.sign σ : ℂ) * (A σ *
      (c₁ * ∑ τ : Equiv.Perm (Fin M), (Equiv.Perm.sign τ : ℂ) * B (Y σ ∘ τ)))) =
    (c₀ * c₁) * ∑ σ, W σ
  have hPull (σ : Equiv.Perm (Fin n)) :
      (Equiv.Perm.sign σ : ℂ) * (A σ *
        (c₁ * ∑ τ : Equiv.Perm (Fin M), (Equiv.Perm.sign τ : ℂ) * B (Y σ ∘ τ))) =
        c₁ * ∑ τ, T σ τ := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by dsimp only [T]; ring
  simp_rw [hPull]
  rw [← Finset.mul_sum, Finset.sum_comm (f := T)]
  simp_rw [hSum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hf : (M.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero M
  rw [printedPreparedFibreFactor]
  field_simp

end TiltedIsing.Impl.Reference.GMT17Printed
