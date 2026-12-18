-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeFiniteStep
public import TiltedIsing.Impl.Reference.GMT17NativeTranslation
import Mathlib.Tactic

/-! # Site and color coordinates in the two native generator blocks -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

private theorem siteFieldIndex_val (n : ℕ) (x : Site n) (γ : Fin 4) :
    (fieldIndex x γ).val = 4 * (x.1.val * side n + x.2.val) + γ.val := by
  have hγ := γ.isLt
  by_cases h : γ.val % 2 = 1 <;>
    simp [fieldIndex, phiIdx, fieldPairIndex, siteIndex, h] <;> omega

theorem inPhi_fieldIndex (n : ℕ) (x : Site n) (γ : Fin 4) :
    InPhiBlock (fieldIndex x γ) := by
  have h := (fieldPairIndex x γ).isLt
  simp only [InPhiBlock, fieldIndex, phiIdx]
  split_ifs <;> omega

/-- The integrated generator at the same site and color as its external twin. -/
@[expose] def internalIndex (n : ℕ) (x : Site n) (γ : Fin 4) : Fin (4 * pairCount n) :=
  ⟨(fieldIndex x γ).val + 2 * pairCount n, by
    have h := inPhi_fieldIndex n x γ
    unfold InPhiBlock at h
    omega⟩

theorem not_inPhi_internalIndex (n : ℕ) (x : Site n) (γ : Fin 4) :
    ¬ InPhiBlock (internalIndex n x γ) := by simp [InPhiBlock, internalIndex]

theorem internalLeg_internalIndex (n : ℕ) (x : Site n) (γ : Fin 4) :
    internalLeg n (internalIndex n x γ) = (liftSite x, γ) := by
  have hq : (fieldIndex x γ).val / 4 = x.1.val * side n + x.2.val := by
    rw [siteFieldIndex_val]
    have := γ.isLt
    omega
  have hL := NeZero.pos (side n)
  have hx := ZMod.val_lt x.2
  have hdiv : (x.1.val * side n + x.2.val) / side n = x.1.val := by
    rw [Nat.mul_comm x.1.val, Nat.mul_add_div hL, Nat.div_eq_of_lt hx, add_zero]
  have hmod : (x.1.val * side n + x.2.val) % side n = x.2.val := by
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hx]
  simp only [internalLeg, internalIndex, Nat.add_sub_cancel, hq, liftSite]
  rw [← Int.natCast_ediv, hdiv, ← Int.natCast_emod, hmod]
  exact congrArg (fun color => (((x.1.val : ℤ), (x.2.val : ℤ)), color))
    (indexColor_fieldIndex x γ)

theorem exists_fieldIndex_of_inPhi (n : ℕ) (i : Fin (4 * pairCount n))
    (hi : InPhiBlock i) : ∃ (x : Site n) (γ : Fin 4), fieldIndex x γ = i := by
  have hL := NeZero.pos (side n)
  have hv : i.val / 4 / side n < side n := by
    apply (Nat.div_lt_iff_lt_mul hL).mpr
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr
    simp only [InPhiBlock, pairCount, siteCount, pow_two] at hi
    omega
  let x : Site n := ((i.val / 4 / side n : ℕ), (i.val / 4 % side n : ℕ))
  have hx₁ : x.1.val = i.val / 4 / side n := by
    dsimp only [x]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv]
  have hx₂ : x.2.val = i.val / 4 % side n := by
    dsimp only [x]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hL)]
  refine ⟨x, indexColor (n := n) i, Fin.ext ?_⟩
  rw [siteFieldIndex_val, hx₁, hx₂, Nat.mul_comm (i.val / 4 / side n) (side n),
    show side n * (i.val / 4 / side n) + i.val / 4 % side n = i.val / 4 by
      rw [add_comm, Nat.mod_add_div]]
  simp only [indexColor]
  omega

theorem exists_internalIndex_of_not_inPhi (n : ℕ) (i : Fin (4 * pairCount n))
    (hi : ¬ InPhiBlock i) : ∃ (x : Site n) (γ : Fin 4), internalIndex n x γ = i := by
  have h₁ : 2 * pairCount n ≤ i.val := Nat.le_of_not_gt hi
  let a : Fin (4 * pairCount n) := ⟨i.val - 2 * pairCount n, by have := i.isLt; omega⟩
  have ha : InPhiBlock a := by
    dsimp only [InPhiBlock, a]
    have := i.isLt
    omega
  obtain ⟨x, γ, hx⟩ := exists_fieldIndex_of_inPhi n a ha
  refine ⟨x, γ, Fin.ext ?_⟩
  simp only [internalIndex, hx, a]
  omega

end TiltedIsing.Impl.Reference.GMT17Native
