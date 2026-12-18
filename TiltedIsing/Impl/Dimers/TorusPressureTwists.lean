-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureFourier

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Seam twists and Fourier eigenvalues

The four matrices use periodic or antiperiodic seam signs in each torus
coordinate. Their Fourier eigenvalues are evaluated at the correspondingly
shifted roots, as in the finite determinant route to §5.1 [`sec:fat-determinant`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.RG
open scoped BigOperators

/-- The weighted Kasteleyn matrix with arbitrary multiplicative seam factors
on the two wrapped coordinate edges. The four Kasteleyn twists use factors
`1` and `-1`. -/
noncomputable def squareTorusTwistedKasteleynMatrix (n : ℕ)
    (w : LiquidHoneycombWeights) (α β : ℂ) :
    Matrix (ZMod (n + 3) × ZMod (n + 3))
      (ZMod (n + 3) × ZMod (n + 3)) ℂ := fun q r =>
  (if r = q then (w.a : ℂ) else 0) +
    (if r = q + (1, 0) then
      (w.b : ℂ) * (if q.1.val + 1 = n + 3 then α else 1) else 0) +
    (if r = q + (0, 1) then
      (w.c : ℂ) * (if q.2.val + 1 = n + 3 then β else 1) else 0)

private theorem complex_pow_zmod_add_one_twisted {m : ℕ} [NeZero m]
    [Fact (1 < m)] (z α : ℂ) (hz : z ^ m = α) (q : ZMod m) :
    (if q.val + 1 = m then α else 1) * z ^ (q + 1).val = z * z ^ q.val := by
  rw [ZMod.val_add, ZMod.val_one]
  by_cases h : q.val + 1 = m
  · simp only [h, if_pos, Nat.mod_self]
    calc
      α * z ^ 0 = z ^ m := by simp [hz]
      _ = z ^ (q.val + 1) := by rw [h]
      _ = z * z ^ q.val := by rw [pow_succ]; ring
  · have hle : q.val + 1 ≤ m := Nat.succ_le_of_lt q.val_lt
    have hlt : q.val + 1 < m := Nat.lt_of_le_of_ne hle h
    simp only [h, if_false]
    rw [Nat.mod_eq_of_lt hlt, pow_succ]
    ring

private theorem squareTorusFourierMode_twistedShift₁ (n : ℕ) (z u α : ℂ)
    (hz : z ^ (n + 3) = α) (q : ZMod (n + 3) × ZMod (n + 3)) :
    (if q.1.val + 1 = n + 3 then α else 1) *
        squareTorusFourierMode n z u (q + (1, 0)) =
      z * squareTorusFourierMode n z u q := by
  letI : Fact (1 < n + 3) := ⟨by omega⟩
  simp only [squareTorusFourierMode, Prod.fst_add, Prod.snd_add,
    add_zero, zero_add]
  calc
    (if q.1.val + 1 = n + 3 then α else 1) *
        (z ^ (q.1 + 1).val * u ^ q.2.val) =
        ((if q.1.val + 1 = n + 3 then α else 1) *
          z ^ (q.1 + 1).val) * u ^ q.2.val := by ring
    _ = (z * z ^ q.1.val) * u ^ q.2.val := by
      rw [complex_pow_zmod_add_one_twisted z α hz q.1]
    _ = z * (z ^ q.1.val * u ^ q.2.val) := by ring

private theorem squareTorusFourierMode_twistedShift₂ (n : ℕ) (z u β : ℂ)
    (hu : u ^ (n + 3) = β) (q : ZMod (n + 3) × ZMod (n + 3)) :
    (if q.2.val + 1 = n + 3 then β else 1) *
        squareTorusFourierMode n z u (q + (0, 1)) =
      u * squareTorusFourierMode n z u q := by
  letI : Fact (1 < n + 3) := ⟨by omega⟩
  simp only [squareTorusFourierMode, Prod.fst_add, Prod.snd_add,
    add_zero, zero_add]
  calc
    (if q.2.val + 1 = n + 3 then β else 1) *
        (z ^ q.1.val * u ^ (q.2 + 1).val) =
        z ^ q.1.val *
          ((if q.2.val + 1 = n + 3 then β else 1) * u ^ (q.2 + 1).val) := by ring
    _ = z ^ q.1.val * (u * u ^ q.2.val) := by
      rw [complex_pow_zmod_add_one_twisted u β hu q.2]
    _ = u * (z ^ q.1.val * u ^ q.2.val) := by ring

/-- The finite Fourier matrix whose column `k` is the mode with frequencies
`z k.1` and `u k.2`. -/
def squareTorusFourierMatrix (n : ℕ) (z u : ZMod (n + 3) → ℂ) :
    Matrix (ZMod (n + 3) × ZMod (n + 3))
      (ZMod (n + 3) × ZMod (n + 3)) ℂ := fun q k =>
  squareTorusFourierMode n (z k.1) (u k.2) q

/-- The diagonal entry prescribed by the symbol at a Fourier frequency. -/
def squareTorusFourierEigenvalue (n : ℕ) (w : LiquidHoneycombWeights)
    (z u : ZMod (n + 3) → ℂ) (k : ZMod (n + 3) × ZMod (n + 3)) : ℂ :=
  (w.a : ℂ) + (w.b : ℂ) * z k.1 + (w.c : ℂ) * u k.2

/-- Every seam-twisted Kasteleyn matrix has the honeycomb characteristic
polynomial as its Fourier eigenvalue, at roots with the matching seam
monodromy. -/
theorem squareTorusTwistedKasteleynMatrix_fourierEigenvalue (n : ℕ)
    (w : LiquidHoneycombWeights) (α β z u : ℂ)
    (hz : z ^ (n + 3) = α) (hu : u ^ (n + 3) = β) :
    Matrix.mulVec (squareTorusTwistedKasteleynMatrix n w α β)
        (squareTorusFourierMode n z u) =
      fun q => (w.a : ℂ) * squareTorusFourierMode n z u q +
        (w.b : ℂ) * z * squareTorusFourierMode n z u q +
        (w.c : ℂ) * u * squareTorusFourierMode n z u q := by
  classical
  letI : Fact (1 < n + 3) := ⟨by omega⟩
  funext q
  rw [Matrix.mulVec_apply_eq_sum]
  simp_rw [squareTorusTwistedKasteleynMatrix, add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  have hb : ((w.b : ℂ) *
      (if q.1.val + 1 = n + 3 then α else 1)) *
      squareTorusFourierMode n z u (q + (1, 0)) =
      (w.b : ℂ) * z * squareTorusFourierMode n z u q := by
    rw [mul_assoc, squareTorusFourierMode_twistedShift₁ n z u α hz q]
    ring
  have hc : ((w.c : ℂ) *
      (if q.2.val + 1 = n + 3 then β else 1)) *
      squareTorusFourierMode n z u (q + (0, 1)) =
      (w.c : ℂ) * u * squareTorusFourierMode n z u q := by
    rw [mul_assoc, squareTorusFourierMode_twistedShift₂ n z u β hu q]
    ring
  rw [hb, hc]

/-- A finite matrix diagonalized by an invertible basis has determinant equal
to the product of its diagonal eigenvalues. This is the linear-algebra step
used after the Fourier eigenvectors are assembled into a basis. -/
theorem matrix_det_eq_diagonalProduct_of_basis {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A F : Matrix ι ι ℂ) (d : ι → ℂ)
    (hF : IsUnit (Matrix.det F))
    (hAF : A * F = F * Matrix.diagonal d) :
    Matrix.det A = ∏ i, d i := by
  have hdet := congrArg Matrix.det hAF
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
  have hprod : Matrix.det A * Matrix.det F =
      (∏ i, d i) * Matrix.det F := by
    simpa [mul_comm] using hdet
  exact mul_right_cancel₀ hF.ne_zero hprod

/-- Assembled finite Fourier diagonalization of the twisted Kasteleyn matrix.
This identity is conditional only on the Fourier matrix being nonsingular;
the explicit root grid and its orthogonality are the next finite Fourier
input to discharge. -/
theorem squareTorusTwistedKasteleynMatrix_mul_fourierMatrix (n : ℕ)
    (w : LiquidHoneycombWeights) (α β : ℂ)
    (z u : ZMod (n + 3) → ℂ)
    (hz : ∀ j, z j ^ (n + 3) = α)
    (hu : ∀ j, u j ^ (n + 3) = β) :
    squareTorusTwistedKasteleynMatrix n w α β *
        squareTorusFourierMatrix n z u =
      squareTorusFourierMatrix n z u *
        Matrix.diagonal (squareTorusFourierEigenvalue n w z u) := by
  classical
  ext q k
  change (∑ r, squareTorusTwistedKasteleynMatrix n w α β q r *
        squareTorusFourierMatrix n z u r k) =
      ∑ r, squareTorusFourierMatrix n z u q r *
        (if r = k then squareTorusFourierEigenvalue n w z u r else 0)
  calc
    (∑ r, squareTorusTwistedKasteleynMatrix n w α β q r *
        squareTorusFourierMatrix n z u r k) =
        Matrix.mulVec (squareTorusTwistedKasteleynMatrix n w α β)
          (fun r => squareTorusFourierMatrix n z u r k) q := rfl.symm
    _ = squareTorusFourierEigenvalue n w z u k *
        squareTorusFourierMatrix n z u q k := by
      have he := congrFun (squareTorusTwistedKasteleynMatrix_fourierEigenvalue n w α β
        (z k.1) (u k.2) (hz k.1) (hu k.2)) q
      change Matrix.mulVec (squareTorusTwistedKasteleynMatrix n w α β)
          (fun r => squareTorusFourierMode n (z k.1) (u k.2) r) q =
        ((w.a : ℂ) + (w.b : ℂ) * z k.1 + (w.c : ℂ) * u k.2) *
          squareTorusFourierMode n (z k.1) (u k.2) q
      change Matrix.mulVec (squareTorusTwistedKasteleynMatrix n w α β)
          (squareTorusFourierMode n (z k.1) (u k.2)) q = _ at he
      rw [he]
      ring
    _ = squareTorusFourierMatrix n z u q k *
        squareTorusFourierEigenvalue n w z u k := by ring
    _ = ∑ r, squareTorusFourierMatrix n z u q r *
        (if r = k then squareTorusFourierEigenvalue n w z u r else 0) := by
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq']
      simp

/-- Determinant factorization for a twisted torus matrix once its finite
Fourier matrix is known to be nonsingular. -/
theorem squareTorusTwistedKasteleynMatrix_det_eq_product (n : ℕ)
    (w : LiquidHoneycombWeights) (α β : ℂ)
    (z u : ZMod (n + 3) → ℂ)
    (hz : ∀ j, z j ^ (n + 3) = α)
    (hu : ∀ j, u j ^ (n + 3) = β)
    (hFourier : IsUnit (Matrix.det (squareTorusFourierMatrix n z u))) :
    Matrix.det (squareTorusTwistedKasteleynMatrix n w α β) =
      ∏ k, squareTorusFourierEigenvalue n w z u k := by
  exact matrix_det_eq_diagonalProduct_of_basis
    (squareTorusTwistedKasteleynMatrix n w α β)
    (squareTorusFourierMatrix n z u)
    (squareTorusFourierEigenvalue n w z u)
    hFourier
    (squareTorusTwistedKasteleynMatrix_mul_fourierMatrix n w α β z u hz hu)

end TiltedIsing.Impl.Dimers

end
