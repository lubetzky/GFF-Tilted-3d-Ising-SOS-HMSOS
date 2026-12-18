-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletGridWords
import Mathlib.Tactic

/-! # Site words for the finite-grid compensating jet -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem lastMode_charPair_sum {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (χ ψ : AddChar Q ℂ) :
    ∑ x : Q, χ x * (ψ x)⁻¹ = if χ = ψ then (Fintype.card Q : ℂ) else 0 := by
  simp_rw [← AddChar.inv_apply', ← AddChar.mul_apply]
  by_cases h : χ = ψ
  · simp [h]
  · rw [if_neg h]
    exact AddChar.sum_eq_zero_of_ne_one (fun he => h (mul_inv_eq_one.mp he))

private theorem lastMode_siteField_select
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (α : Fin 4) (χ : AddChar Q[Γ] ℂ) :
    (∑ x : Q[Γ], (finiteVolumeBBFCharge α χ x)⁻¹ •
      finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) α JetMultiIndex.zero x) =
      (Fintype.card Q[Γ] : ℂ) • finiteVolumeBBFGridField Γ grid α χ := by
  simp only [finiteVolumeBBFSiteField, jetLegMultiplier_zero, one_mul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h (ψ : AddChar Q[Γ] ℂ) :
      (∑ x : Q[Γ], (finiteVolumeBBFCharge α χ x)⁻¹ * finiteVolumeBBFCharge α ψ x) =
        if ψ = χ then (Fintype.card Q[Γ] : ℂ) else 0 := by
    unfold finiteVolumeBBFCharge
    by_cases he : α.val % 2 = 0
    · simpa only [if_pos he, mul_comm] using lastMode_charPair_sum ψ χ
    · rw [if_neg he, if_neg he]
      simp only [AddChar.inv_apply', inv_inv]
      rw [lastMode_charPair_sum]
      by_cases hχ : χ = ψ
      · simp [hχ]
      · simp [hχ, Ne.symm hχ]
  simp [h]

set_option backward.isDefEq.respectTransparency false in
/-- Express a diagonal two-flavour multiplier in the same quotient
site fields used by the ultraviolet words. In particular this applies
to the actual moving compensating jet before the bare matching shell
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastModeGridDiagonal_eq_sitePairs
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (a : FiniteVolumeBBFGrid Γ → ℂ) :
    let volume : ℂ := Fintype.card Q[Γ]
    let B w x := ExteriorAlgebra.ι ℂ
      (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
        (jetBlackLabel w) JetMultiIndex.zero x)
    let W w y := ExteriorAlgebra.ι ℂ
      (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
        (jetWhiteLabel w) JetMultiIndex.zero y)
    bilinearForm d (Matrix.diagonal (a ∘ grid)) =
      ∑ k : FiniteVolumeBBFGrid Γ, ∑ x : Q[Γ], ∑ y : Q[Γ],
        (a k / volume * ((k.2 x)⁻¹ * k.2 y)) • (B k.1 x * W k.1 y) := by
  intro volume B W
  have hv : volume ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hB (k : FiniteVolumeBBFGrid Γ) :
      ∑ x : Q[Γ], (k.2 x)⁻¹ • B k.1 x = psiB (grid.symm k) := by
    have h := lastMode_siteField_select Γ τ grid (jetBlackLabel k.1) k.2
    have hpar : (jetBlackLabel k.1).val % 2 = 0 := by simp [jetBlackLabel]
    have hfl : infraredLabelFlavor (jetBlackLabel k.1) = k.1 := by
      generalize k.1 = w
      fin_cases w <;> decide
    simp only [finiteVolumeBBFCharge, hpar, ite_true, finiteVolumeBBFGridField, hfl] at h
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul] at h
    simpa only [B, psiB, blackVector, map_smul, map_sum] using congrArg (ExteriorAlgebra.ι ℂ) h
  have hW (k : FiniteVolumeBBFGrid Γ) :
      ∑ y : Q[Γ], k.2 y • W k.1 y = volume • psiW (grid.symm k) := by
    have h := lastMode_siteField_select Γ τ grid (jetWhiteLabel k.1) k.2
    have hpar : (jetWhiteLabel k.1).val % 2 ≠ 0 := by simp [jetWhiteLabel]
    have hfl : infraredLabelFlavor (jetWhiteLabel k.1) = k.1 := by
      generalize k.1 = w
      fin_cases w <;> decide
    simp only [finiteVolumeBBFCharge, hpar, ite_false, AddChar.inv_apply', inv_inv,
      finiteVolumeBBFGridField, hfl] at h
    simpa only [W, psiW, whiteVector, volume, map_smul, map_sum] using congrArg (ExteriorAlgebra.ι ℂ) h
  have hdiag : bilinearForm d (Matrix.diagonal (a ∘ grid)) =
      ∑ i : Fin d, a (grid i) • pair i i := by
    simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
  rw [hdiag, ← grid.symm.sum_comp (fun i : Fin d => a (grid i) • pair i i)]
  apply Finset.sum_congr rfl
  intro k _
  rw [Equiv.apply_symm_apply]
  calc
    _ = (a k / volume) •
        ((∑ x : Q[Γ], (k.2 x)⁻¹ • B k.1 x) *
          ∑ y : Q[Γ], k.2 y • W k.1 y) := by
      rw [hB, hW, mul_smul_comm, smul_smul, div_mul_cancel₀ _ hv]
      rfl
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_smul, smul_smul]
      exact Finset.sum_comm

end TiltedIsing.Impl.Transfer
