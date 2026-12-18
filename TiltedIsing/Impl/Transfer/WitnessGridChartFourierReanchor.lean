-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAlternating
import Mathlib.Tactic

/-! # Fourier tests under reanchoring of quotient rows -/

public section
namespace TiltedIsing.Impl.Transfer
open RG

/-- A momentum-conserving product of quotient characters is invariant
under changing the first position of the ordered test word. -/
theorem witnessGridFourier_reanchor
    {X : Type*} [AddCommGroup X] {n : ℕ} (c : Fin (n + 1) → AddChar X ℂ)
    (hc : ∏ i, c i = 1) (σ : Equiv.Perm (Fin (n + 1))) (x : Fin n → X) :
    (∏ j : Fin n, c (σ j.succ) (finiteVolumeBBFReanchorPermutation σ x j)) =
      ∏ j : Fin n, c j.succ (x j) := by
  let y : Fin (n + 1) → X := Fin.cons 0 x
  let z : Fin (n + 1) → X := fun i => y (σ i) - y (σ 0)
  have hzero : z 0 = 0 := sub_self _
  have hshift : (∏ i, c i (-(y (σ 0)))) = 1 := by
    have h := congrArg (fun f : AddChar X ℂ => f (-(y (σ 0)))) hc
    simpa only [AddChar.prod_apply, AddChar.one_apply] using h
  calc
    _ = ∏ i, c (σ i) (z i) := by
      rw [Fin.prod_univ_succ, hzero, AddChar.map_zero_eq_one, one_mul] <;> rfl
    _ = (∏ i, c (σ i) (y (σ i))) * (∏ i, c (σ i) (-(y (σ 0)))) := by
      simp only [z, sub_eq_add_neg, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
    _ = ∏ i, c i (y i) := by
      rw [Equiv.prod_comp σ (fun i => c i (y i)), Equiv.prod_comp σ (fun i => c i (-(y (σ 0)))),
        hshift, mul_one]
    _ = _ := by rw [Fin.prod_univ_succ, show y 0 = 0 from rfl, AddChar.map_zero_eq_one, one_mul] <;> rfl

end TiltedIsing.Impl.Transfer
