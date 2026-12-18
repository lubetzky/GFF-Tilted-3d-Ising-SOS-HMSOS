-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTwistedLifts
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! # Recentring a full winding contour

Moving the transverse start of a full row by one bond rotates the
(2L) fields by two slots. The two fields crossing the seam each supply
a minus sign, and the even rotation preserves the exterior ordering. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

private theorem rotateTwo_val {d : ℕ} (hd : 1 < d) (i : Fin d) :
    (((finRotate d * finRotate d) i : Fin d) : ℕ) = (i.val + 2) % d := by
  have : NeZero d := ⟨by omega⟩
  simp only [Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, Fin.val_one',
    Nat.mod_eq_of_lt hd]
  rw [Nat.mod_add_mod]

private theorem rotateTwo_sign (d : ℕ) :
    Equiv.Perm.sign (finRotate d * finRotate d) = 1 := by
  rw [Equiv.Perm.sign_mul, ← pow_two]
  exact Int.units_sq _

private theorem windingScalars_prod {d : ℕ} (hd : 1 < d) :
    (∏ i : Fin d, if i.val + 2 < d then (1 : ℂ) else -1) = 1 := by
  classical
  let a : Fin d := ⟨d - 2, by omega⟩
  let b : Fin d := ⟨d - 1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    dsimp [a, b] at this
    omega
  have hset : Finset.univ.filter (fun i : Fin d => ¬ i.val + 2 < d) = {a, b} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, a, b]
    have := i.isLt
    omega
  simp_rw [show ∀ i : Fin d, (if i.val + 2 < d then (1 : ℂ) else -1) =
      if ¬ i.val + 2 < d then (-1 : ℂ) else 1 from fun i => by split_ifs <;> simp_all]
  rw [← Finset.prod_filter, hset, Finset.prod_pair hab]
  norm_num

/-- Changing the transverse start of a full contour leaves its exterior
vertex invariant. The statement holds at any lifted starting point. -/
theorem contourVertex_add_transverse_full (n : ℕ) (v : ℝ) (dir : Bool)
    (x : Position) :
    contourVertex n v dir (side n) (x + transverseDirection dir) =
      contourVertex n v dir (side n) x := by
  classical
  let d := 2 * side n
  let σ : Equiv.Perm (Fin d) := finRotate d * finRotate d
  have hd : 1 < d := by dsimp [d, side]; omega
  have hsv (i : Fin d) : (σ i).val = (i.val + 2) % d := rotateTwo_val hd i
  let u : Fin d → TwoBlock.Gen (pairCount n) :=
    fun i => siteVector n (x + contourOffset dir (side n) i)
  let q := transverseDirection dir
  have hq : windingSign q = -1 := by
    cases dir <;> norm_num [q, transverseDirection, bondDirection, e₁, e₂, windingSign]
  have hw : (fun i : Fin d => siteVector n ((x + q) + contourOffset dir (side n) i)) =
      (fun i : Fin d => (if i.val + 2 < d then (1 : ℂ) else -1) • (u ∘ σ) i) := by
    funext i
    have hi : i.val < d := i.isLt
    by_cases h : i.val + 2 < d
    · simp only [ite_eq_left h, one_smul, Function.comp_apply, u]
      congr 1
      have ha : ((i.val / 2 : ℕ) : ℤ) + 1 = (((σ i).val / 2 : ℕ) : ℤ) := by
        have he := hsv i
        rw [Nat.mod_eq_of_lt h] at he
        omega
      have hb : i.val % 2 = (σ i).val % 2 := by
        have he := hsv i
        rw [Nat.mod_eq_of_lt h] at he
        omega
      cases dir <;> apply Prod.ext <;>
        simp [q, contourOffset, transverseDirection, bondDirection, e₁, e₂, hb, ← ha, add_assoc] <;> ring
    · have he := hsv i
      have hmod : (i.val + 2) % d = i.val + 2 - d := by
        have hlt : i.val + 2 - d < d := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
      rw [hmod] at he
      have ha : ((i.val / 2 : ℕ) : ℤ) + 1 =
          (((σ i).val / 2 : ℕ) : ℤ) + (side n : ℤ) := by
        dsimp [d] at he
        omega
      have hb : i.val % 2 = (σ i).val % 2 := by
        dsimp [d] at he
        omega
      have hx : (x + q) + contourOffset dir (side n) i =
          (x + contourOffset dir (side n) (σ i)) + periodDisplacement n q := by
        cases dir <;> apply Prod.ext <;>
          simp [q, contourOffset, periodDisplacement, transverseDirection, bondDirection,
            e₁, e₂, hb, add_assoc] <;> omega
      rw [hx, siteVector_add_period, hq, ite_eq_right h]
      rfl
  unfold contourVertex
  rw [hw, AlternatingMap.map_smul_univ, windingScalars_prod hd, one_smul,
    AlternatingMap.map_perm, rotateTwo_sign d, one_smul]

end TiltedIsing.Impl.Reference.GMT17Native
