-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureTwists

import Mathlib.Analysis.Fourier.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite Fourier orthogonality on the square torus

The torus coordinates form `ZMod (n + 3) × ZMod (n + 3)`. This file proves
that the corresponding character matrix has an explicit right inverse, the
finite Fourier step used for §5.1 [`sec:fat-determinant`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open scoped BigOperators

/-- The product of the two standard cyclic characters on the square torus
coordinate group. -/
noncomputable def squareTorusProductChar (n : ℕ) :
    AddChar (ZMod (n + 3) × ZMod (n + 3)) ℂ := by
  letI : NeZero (n + 3) := ⟨by omega⟩
  exact {
    toFun := fun q => ZMod.stdAddChar q.1 * ZMod.stdAddChar q.2
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add,
        ZMod.stdAddChar.map_add_eq_mul]
      ring }

/-- The product character is primitive: a nonzero coordinate is detected by
the corresponding coordinate vector. -/
theorem squareTorusProductChar_primitive (n : ℕ) :
    (squareTorusProductChar n).IsPrimitive := by
  letI : NeZero (n + 3) := ⟨by omega⟩
  intro b hb
  intro h
  by_cases h₁ : b.1 ≠ 0
  · have heval := congrArg (fun χ : AddChar
        (ZMod (n + 3) × ZMod (n + 3)) ℂ => χ (1, 0)) h
    have hchar : ZMod.stdAddChar b.1 = 1 := by
      simpa [squareTorusProductChar, AddChar.mulShift_apply] using heval
    have hbzero : b.1 = 0 := by
      apply ZMod.injective_stdAddChar.eq_iff.mp
      simpa using hchar
    exact h₁ hbzero
  · have h₂ : b.2 ≠ 0 := by
      intro hzero
      apply hb
      exact Prod.ext (not_ne_iff.mp h₁) hzero
    have heval := congrArg (fun χ : AddChar
        (ZMod (n + 3) × ZMod (n + 3)) ℂ => χ (0, 1)) h
    have hchar : ZMod.stdAddChar b.2 = 1 := by
      simpa [squareTorusProductChar, AddChar.mulShift_apply] using heval
    have hbzero : b.2 = 0 := by
      apply ZMod.injective_stdAddChar.eq_iff.mp
      simpa using hchar
    exact h₂ hbzero

/-- The unnormalized product Fourier matrix. -/
noncomputable def squareTorusProductFourierMatrix (n : ℕ) :
    Matrix (ZMod (n + 3) × ZMod (n + 3))
      (ZMod (n + 3) × ZMod (n + 3)) ℂ := fun q k =>
  squareTorusProductChar n (-(q.1 * k.1), -(q.2 * k.2))

/-- The normalized inverse Fourier matrix. -/
noncomputable def squareTorusProductFourierInverse (n : ℕ) :
    Matrix (ZMod (n + 3) × ZMod (n + 3))
      (ZMod (n + 3) × ZMod (n + 3)) ℂ := fun k q =>
  (((n + 3 : ℕ) : ℂ) ^ 2)⁻¹ *
    squareTorusProductChar n (q.1 * k.1, q.2 * k.2)

private theorem squareTorusProductFourier_mul_inverse (n : ℕ) :
    squareTorusProductFourierMatrix n * squareTorusProductFourierInverse n = 1 := by
  classical
  letI : NeZero (n + 3) := ⟨by omega⟩
  let ψ := squareTorusProductChar n
  let m : ℂ := (n + 3 : ℕ)
  have hcard : (Fintype.card (ZMod (n + 3) × ZMod (n + 3)) : ℂ) = m ^ 2 := by
    simp [m, ZMod.card, pow_two]
  ext q r
  rw [Matrix.mul_apply]
  simp only [squareTorusProductFourierMatrix,
    squareTorusProductFourierInverse, Matrix.one_apply]
  change (∑ k : ZMod (n + 3) × ZMod (n + 3),
      ψ (-(q.1 * k.1), -(q.2 * k.2)) *
        ((m ^ 2)⁻¹ * ψ (r.1 * k.1, r.2 * k.2))) =
      if q = r then 1 else 0
  have hterm (k : ZMod (n + 3) × ZMod (n + 3)) :
      ψ (-(q.1 * k.1), -(q.2 * k.2)) *
        ((m ^ 2)⁻¹ * ψ (r.1 * k.1, r.2 * k.2)) =
      (m ^ 2)⁻¹ * ψ ((r.1 - q.1) * k.1, (r.2 - q.2) * k.2) := by
    calc
      _ = (m ^ 2)⁻¹ *
          (ψ (-(q.1 * k.1), -(q.2 * k.2)) *
            ψ (r.1 * k.1, r.2 * k.2)) := by ring
      _ = (m ^ 2)⁻¹ * ψ ((r.1 - q.1) * k.1, (r.2 - q.2) * k.2) := by
        have hchar :
            ψ (-(q.1 * k.1), -(q.2 * k.2)) *
              ψ (r.1 * k.1, r.2 * k.2) =
            ψ ((r.1 - q.1) * k.1, (r.2 - q.2) * k.2) := by
          calc
            _ = ψ ((-(q.1 * k.1), -(q.2 * k.2)) +
                (r.1 * k.1, r.2 * k.2)) :=
              (ψ.map_add_eq_mul _ _).symm
            _ = _ := by
              apply congrArg ψ
              ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
        rw [hchar]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum]
  have hsum :
      (∑ i : ZMod (n + 3) × ZMod (n + 3),
        ψ ((r.1 - q.1) * i.1, (r.2 - q.2) * i.2)) =
        if (r.1 - q.1, r.2 - q.2) = 0 then
          Fintype.card (ZMod (n + 3) × ZMod (n + 3)) else 0 := by
    have hmul := AddChar.sum_mulShift (r.1 - q.1, r.2 - q.2)
      (squareTorusProductChar_primitive n)
    calc
      _ = ∑ i : ZMod (n + 3) × ZMod (n + 3),
          ψ (i * (r.1 - q.1, r.2 - q.2)) := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        ext <;> simp only [Prod.fst_mul, Prod.snd_mul] <;> ring
      _ = ↑(if (r.1 - q.1, r.2 - q.2) = 0 then
          Fintype.card (ZMod (n + 3) × ZMod (n + 3)) else 0) := hmul
      _ = _ := by simp
  rw [hsum]
  by_cases hqr : q = r
  · subst r
    have hm : m ≠ 0 := by
      dsimp [m]
      have hn : n + 3 ≠ 0 := by omega
      exact_mod_cast hn
    have hcond : (q.1 - q.1, q.2 - q.2) = 0 := by simp
    rw [if_pos hcond, if_pos rfl]
    rw [hcard]
    field_simp [hm]
  · have hcond : (r.1 - q.1, r.2 - q.2) ≠ 0 := by
      intro h
      have hcomp := Prod.mk.inj h
      apply hqr
      exact Prod.ext (sub_eq_zero.mp hcomp.1).symm
        (sub_eq_zero.mp hcomp.2).symm
    rw [if_neg hcond, Nat.cast_zero, mul_zero, if_neg hqr]

/-- The standard product Fourier matrix is nonsingular. -/
theorem squareTorusProductFourierMatrix_det_ne_zero (n : ℕ) :
    Matrix.det (squareTorusProductFourierMatrix n) ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (squareTorusProductFourier_mul_inverse n)

/-- Standard cyclic roots of unity indexed by the finite torus frequencies. -/
noncomputable def squareTorusCyclicRoot (n : ℕ) (k : ZMod (n + 3)) : ℂ := by
  letI : NeZero (n + 3) := ⟨by omega⟩
  exact ZMod.stdAddChar (-k)

/-- Every standard cyclic root has order dividing the torus side length. -/
theorem squareTorusCyclicRoot_pow (n : ℕ) (k : ZMod (n + 3)) :
    squareTorusCyclicRoot n k ^ (n + 3) = 1 := by
  letI : NeZero (n + 3) := ⟨by omega⟩
  change ZMod.stdAddChar (-k) ^ (n + 3) = 1
  rw [← (ZMod.stdAddChar).map_nsmul_eq_pow (n + 3) (-k)]
  simp [squareTorusCyclicRoot, nsmul_eq_mul]

private theorem stdAddChar_neg_pow_val {m : ℕ} [NeZero m]
    (q k : ZMod m) :
    ZMod.stdAddChar (-k) ^ q.val = ZMod.stdAddChar (-(q * k)) := by
  have harg : q.val • (-k) = -(q * k) := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    ring
  rw [← (ZMod.stdAddChar).map_nsmul_eq_pow q.val (-k), harg]

/-- A cyclic Fourier mode is the product character on the two coordinates. -/
theorem squareTorusFourierMode_eq_productChar (n : ℕ)
    (q k : ZMod (n + 3) × ZMod (n + 3)) :
    squareTorusFourierMode n (squareTorusCyclicRoot n k.1)
      (squareTorusCyclicRoot n k.2) q =
      squareTorusProductChar n
        (-(q.1 * k.1), -(q.2 * k.2)) := by
  classical
  letI : NeZero (n + 3) := ⟨by omega⟩
  change (ZMod.stdAddChar (-k.1) ^ q.1.val) *
      (ZMod.stdAddChar (-k.2) ^ q.2.val) =
    ZMod.stdAddChar (-(q.1 * k.1)) * ZMod.stdAddChar (-(q.2 * k.2))
  rw [stdAddChar_neg_pow_val, stdAddChar_neg_pow_val]

/-- The row gauge that shifts every cyclic Fourier mode by a fixed complex
phase in the two coordinate directions. -/
def squareTorusFourierRowGauge (n : ℕ) (γ δ : ℂ) :
    Matrix (ZMod (n + 3) × ZMod (n + 3))
      (ZMod (n + 3) × ZMod (n + 3)) ℂ :=
  Matrix.diagonal fun q => γ ^ q.1.val * δ ^ q.2.val

/-- A shifted Fourier matrix is the row gauge times the standard product
Fourier matrix. -/
theorem squareTorusFourierMatrix_eq_rowGauge_mul_product
    (n : ℕ) (γ δ : ℂ) :
    squareTorusFourierMatrix n
        (fun k => γ * squareTorusCyclicRoot n k)
        (fun k => δ * squareTorusCyclicRoot n k) =
      squareTorusFourierRowGauge n γ δ * squareTorusProductFourierMatrix n := by
  classical
  letI : NeZero (n + 3) := ⟨by omega⟩
  ext q k
  change squareTorusFourierMode n (γ * squareTorusCyclicRoot n k.1)
      (δ * squareTorusCyclicRoot n k.2) q =
    ∑ j : ZMod (n + 3) × ZMod (n + 3),
      (if q = j then γ ^ q.1.val * δ ^ q.2.val else 0) *
        squareTorusProductChar n (-(j.1 * k.1), -(j.2 * k.2))
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ q]
  simp only [Finset.mem_univ, ite_true]
  have hmode := squareTorusFourierMode_eq_productChar n q k
  calc
    squareTorusFourierMode n (γ * squareTorusCyclicRoot n k.1)
        (δ * squareTorusCyclicRoot n k.2) q =
      (γ ^ q.1.val * δ ^ q.2.val) *
        (squareTorusCyclicRoot n k.1 ^ q.1.val *
          squareTorusCyclicRoot n k.2 ^ q.2.val) := by
            simp only [squareTorusFourierMode, mul_pow]
            ring
    _ = (γ ^ q.1.val * δ ^ q.2.val) *
        squareTorusProductChar n (-(q.1 * k.1), -(q.2 * k.2)) := by
          rw [← hmode]
          rfl

/-- The shifted Fourier matrix is nonsingular whenever both phase factors
are nonzero. -/
theorem squareTorusFourierMatrix_det_ne_zero_of_rowGauge
    (n : ℕ) (γ δ : ℂ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    Matrix.det (squareTorusFourierMatrix n
      (fun k => γ * squareTorusCyclicRoot n k)
      (fun k => δ * squareTorusCyclicRoot n k)) ≠ 0 := by
  classical
  letI : NeZero (n + 3) := ⟨by omega⟩
  rw [squareTorusFourierMatrix_eq_rowGauge_mul_product,
    Matrix.det_mul, squareTorusFourierRowGauge, Matrix.det_diagonal]
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    exact mul_ne_zero (pow_ne_zero _ hγ) (pow_ne_zero _ hδ)
  · exact squareTorusProductFourierMatrix_det_ne_zero n

end TiltedIsing.Impl.Dimers

end
