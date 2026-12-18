-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterResidualImages
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! # Patch multiplication on mixed residual minors -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Matrix

/-- The determinant with the marked column supported at one residual
row is precisely the corresponding minor times the marked entry in
absolute value. The other columns retain their full or principal
assignment. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem vacuumFirstChange_markedColumn_norm_eq_minor
    {n : ℕ} (full principal : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i j : Fin (n+1)) (entry : ℂ) :
    let mixed : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
      fun b w => if w < j then principal b w else full b w
    ‖((shellFirstResidualColumn full principal j).updateCol j (Pi.single i entry)).det‖ =
      ‖entry‖ * ‖(mixed.submatrix i.succAbove j.succAbove).det‖ := by
  intro mixed
  let M := (shellFirstResidualColumn full principal j).updateCol j (Pi.single i entry)
  change ‖M.det‖ = _
  rw [det_succ_column M j, Finset.sum_eq_single i]
  · have hn : ‖((-1 : ℂ) ^ (i+j : ℕ))‖ = 1 := by simp
    have hM : M.submatrix i.succAbove j.succAbove =
        mixed.submatrix i.succAbove j.succAbove := by
      ext p q
      have hq : j.succAbove q ≠ j := Fin.succAbove_ne _ _
      change M (i.succAbove p) (j.succAbove q) = mixed (i.succAbove p) (j.succAbove q)
      simp only [M, mixed, Matrix.updateCol_apply, hq, Ne.symm hq, ite_eq_right,
        shellFirstResidualColumn, ite_false]
    rw [hM, norm_mul, norm_mul, hn, one_mul]
    simp [M]
  · intro b _ hb
    simp [M, Pi.single_eq_of_ne hb]
  · simp

/-- Left patch multiplication commutes with the first-column choice
and with forest interpolation when the patch joins only slots in the
same input vertex. This identity preserves the common factor on raw
mixed minors before the Gram estimate. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem vacuumFirstChange_patchMul_mixedInterpolation
    {I J V : Type*} [Fintype I] (black : I → V) (white : J → V)
    (A : Matrix I I ℂ) (full principal : Matrix I J ℂ)
    (hA : ∀ i k, A i k ≠ 0 → black i = black k)
    (keep : J → Bool) (ρ : V → V → ℂ) :
    let row (C : Matrix I J ℂ) : Matrix I J ℂ := fun i j => ρ (black i) (white j) * C i j
    let mix (C D : Matrix I J ℂ) : Matrix I J ℂ := fun i j => if keep j then C i j else D i j
    A * row (mix full principal) = row (mix (A * full) (A * principal)) := by
  intro row mix
  ext i j
  rw [Matrix.mul_apply]
  dsimp only [row, mix]
  by_cases h : keep j
  · simp only [h, ite_true, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : A i k = 0
    · simp [hk]
    · rw [hA i k hk]
      ring
  · simp only [ite_eq_right h, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : A i k = 0
    · simp [hk]
    · rw [hA i k hk]
      ring

end TiltedIsing.Impl.RG.Packet3

