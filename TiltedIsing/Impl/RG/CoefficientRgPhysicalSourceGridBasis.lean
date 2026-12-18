-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceActiveSymbolTest
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import Mathlib.Tactic

/-! # Exterior coordinates of the actual shifted-grid generators -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The exterior index of a shifted-grid field in the actual black-first
ordering. The flavour and character select a grid index, and the parity
of the label selects its black or white generator. -/
@[expose] def finiteVolumeBBFGridBasisEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) :
    (Fin 4 × AddChar Q[Γ] ℂ) ≃ Fin (2 * d) where
  toFun a :=
    let i := grid.symm (infraredLabelFlavor a.1, a.2)
    if a.1.val % 2 = 0 then i.castLE (by omega)
    else ⟨d + i.val, by omega⟩
  invFun j :=
    if hj : j.val < d then
      let m := grid ⟨j.val, hj⟩
      (jetBlackLabel m.1, m.2)
    else
      let m := grid ⟨j.val - d, by omega⟩
      (jetWhiteLabel m.1, m.2)
  left_inv a := by
    rcases a with ⟨a, χ⟩
    let i := grid.symm (infraredLabelFlavor a, χ)
    have hi : grid i = (infraredLabelFlavor a, χ) := grid.apply_symm_apply _
    by_cases h : a.val % 2 = 0
    · have ha : jetBlackLabel (infraredLabelFlavor a) = a := by
        apply Fin.ext
        change 2 * (a.val / 2) = a.val
        omega
      simp only [h, ite_true]
      change (if hj : (i.castLE (by omega : d ≤ 2 * d)).val < d then
        (jetBlackLabel (grid ⟨i.val, hj⟩).1, (grid ⟨i.val, hj⟩).2) else _) = _
      simp [i.isLt, hi, ha]
    · have ha : jetWhiteLabel (infraredLabelFlavor a) = a := by
        apply Fin.ext
        change 2 * (a.val / 2) + 1 = a.val
        omega
      simp only [h, ite_false]
      change (if hj : d + i.val < d then _ else
        (jetWhiteLabel (grid ⟨d + i.val - d, by omega⟩).1,
          (grid ⟨d + i.val - d, by omega⟩).2)) = _
      simp [show ¬ d + i.val < d by omega, hi, ha]
  right_inv j := by
    by_cases hj : j.val < d
    · let i : Fin d := ⟨j.val, hj⟩
      simp only [hj, dite_true]
      change (if (jetBlackLabel (grid i).1).val % 2 = 0 then _ else _) = j
      have hf : infraredLabelFlavor (jetBlackLabel (grid i).1) = (grid i).1 := by
        apply Fin.ext
        change (2 * (grid i).1.val) / 2 = (grid i).1.val
        omega
      have hc : (jetBlackLabel (grid i).1).val % 2 = 0 := by
        change (2 * (grid i).1.val) % 2 = 0
        omega
      simp only [hc, ite_true]
      apply Fin.ext
      change (grid.symm (infraredLabelFlavor (jetBlackLabel (grid i).1), (grid i).2)).val = j.val
      rw [hf, Prod.mk.eta, Equiv.symm_apply_apply]
    · let i : Fin d := ⟨j.val - d, by omega⟩
      simp only [hj, dite_false]
      change (if (jetWhiteLabel (grid i).1).val % 2 = 0 then _ else _) = j
      have hf : infraredLabelFlavor (jetWhiteLabel (grid i).1) = (grid i).1 := by
        apply Fin.ext
        change (2 * (grid i).1.val + 1) / 2 = (grid i).1.val
        omega
      have hc : ¬ (jetWhiteLabel (grid i).1).val % 2 = 0 := by
        change (2 * (grid i).1.val + 1) % 2 ≠ 0
        omega
      simp only [hc, ite_false]
      apply Fin.ext
      change d + (grid.symm (infraredLabelFlavor (jetWhiteLabel (grid i).1), (grid i).2)).val = j.val
      rw [hf, Prod.mk.eta, Equiv.symm_apply_apply]
      exact Nat.add_sub_of_le (Nat.le_of_not_gt hj)

/-- The physical Fourier field is the exterior basis vector at its
shifted-grid index, with one inverse volume exactly for black fields
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem finiteVolumeBBFGridField_eq_basis
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (a : Fin 4 × AddChar Q[Γ] ℂ) :
    finiteVolumeBBFGridField Γ grid a.1 a.2 =
      (if a.1.val % 2 = 0 then (Fintype.card Q[Γ] : ℂ)⁻¹ else 1) •
        Pi.basisFun ℂ (Fin (2 * d)) (finiteVolumeBBFGridBasisEquiv Γ grid a) := by
  by_cases h : a.1.val % 2 = 0
  · simp [finiteVolumeBBFGridField, finiteVolumeBBFGridBasisEquiv, h, Pi.basisFun_apply,
      blackVector]
  · simp [finiteVolumeBBFGridField, finiteVolumeBBFGridBasisEquiv, h, Pi.basisFun_apply,
      whiteVector]

end TiltedIsing.Impl.RG
