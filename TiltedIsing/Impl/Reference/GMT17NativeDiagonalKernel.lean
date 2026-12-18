-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeDiagonalReflection
public import TiltedIsing.Impl.Reference.GMT17NativeHorizontalKernel
import Mathlib.Algebra.Star.Module
import Mathlib.Tactic

/-! # The conjugate diagonal symmetry on the actual local jets

Swapping the axes preserves both seam factors and both centered-lift
weights. The factor in (B.8) is the square of the field multiplier.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

private theorem liftedLegEval_diagonal (n : ℕ) (a : Leg) (u : Gen (pairCount n)) :
    liftedLegEval n (a.1.swap, interchangeDiagonal a.2) (diagonalReflectGen n u) =
      diagonalFieldFactor a.2 * star (liftedLegEval n a u) := by
  let K := (starLinearEquiv ℂ : ℂ ≃ₗ⋆[ℂ] ℂ).toLinearMap
  change ((liftedLegLinear n (a.1.swap, interchangeDiagonal a.2)) ∘ₛₗ diagonalReflectGen n) u =
    (diagonalFieldFactor a.2 • (K ∘ₛₗ liftedLegLinear n a)) u
  apply LinearMap.congr_fun
  refine (Pi.basisFun ℂ _).ext fun i => ?_
  rw [Pi.basisFun_apply]
  change liftedLegEval n (a.1.swap, interchangeDiagonal a.2)
      (diagonalReflectGen n (Pi.single i 1)) =
    diagonalFieldFactor a.2 * star (liftedLegEval n a (Pi.single i 1))
  have hs (c : ℂ) (v : Gen (pairCount n)) (b : Leg) :
      liftedLegEval n b (c • v) = c * liftedLegEval n b v :=
    (liftedLegLinear n b).map_smul c v
  by_cases hi : InPhiBlock i
  · obtain ⟨y, γ, rfl⟩ := exists_fieldIndex_of_inPhi n i hi
    rw [← majoranaVector_lift, diagonalReflectGen_majorana, hs,
      liftedLegEval_majorana n (a.1.swap, interchangeDiagonal a.2)
        ((liftSite y).swap, interchangeDiagonal γ), liftedLegEval_majorana n a (liftSite y, γ)]
    have h (x : Position) : reduceSite n x.swap = (reduceSite n x).swap := rfl
    have hr (p q : Site n) : p.swap = q.swap ↔ p = q :=
      (Equiv.prodComm _ _).apply_eq_iff_eq
    simp only [h, hr, Equiv.apply_eq_iff_eq]
    split_ifs with he
    · rw [seamSign_swap, seamSign_swap, he.2, star_mul, liftSeam_star, liftSeam_star]
      ring
    · simp
  · obtain ⟨y, γ, rfl⟩ := exists_internalIndex_of_not_inPhi n i hi
    rw [← internalVector_lift, diagonalReflectGen_internal, hs,
      liftedLegEval_internal n (a.1.swap, interchangeDiagonal a.2)
        ((liftSite y).swap, interchangeDiagonal γ), liftedLegEval_internal n a (liftSite y, γ)]
    simp

/-- The actual signed row transformed by the Appendix B diagonal action. -/
theorem shiftedQuadraticRow_diagonalReflect (n : ℕ) (V : Alg (pairCount n))
    (γ : Fin 4) (r : Position) :
    shiftedQuadraticRow n (diagonalReflect n V) (interchangeDiagonal γ) r.swap =
      diagonalPairFactor γ * star (shiftedQuadraticRow n V γ r) := by
  let w : Fin 2 → Leg := ![(0, γ), (-r, γ)]
  let τ : Leg → Leg := fun a => (a.1.swap, interchangeDiagonal a.2)
  have hw : τ ∘ w =
      (![(0, interchangeDiagonal γ), (-r.swap, interchangeDiagonal γ)] : Fin 2 → Leg) := by
    funext i
    fin_cases i <;> rfl
  simp only [shiftedQuadraticRow_eq_liftedKernel, ← hw, diagonalReflect]
  rw [liftedKernel_conjugateExterior_of_legEval n _ τ (fun a => diagonalFieldFactor a.2)
    (liftedLegEval_diagonal n)]
  change (∏ _ : Fin 2, diagonalFieldFactor γ) * star (liftedKernel n w V) = _
  simp only [Fin.prod_univ_two, ← pow_two, diagonalFieldFactor_sq]
  rfl

/-- The conjugated exchange of the finite centered first moments,
with the additional minus from conjugating the positive Fourier character. -/
theorem kinetic_moments_diagonalReflect (n : ℕ) (V : Alg (pairCount n)) (γ : Fin 4) :
    kineticA n (diagonalReflect n V) (interchangeDiagonal γ) =
      -diagonalPairFactor γ * star (kineticB n V γ) ∧
    kineticB n (diagonalReflect n V) (interchangeDiagonal γ) =
      -diagonalPairFactor γ * star (kineticA n V γ) := by
  rw [kineticA_shifted, kineticA_shifted, kineticB_shifted, kineticB_shifted]
  constructor
  · rw [star_sum, Finset.mul_sum, ← sum_relative_swap n
      (fun r => liftWeight n r * ((r.1 : ℂ) * Complex.I) *
        shiftedQuadraticRow n (diagonalReflect n V) (interchangeDiagonal γ) r)]
    apply Finset.sum_congr rfl
    intro r _
    rw [liftWeight_swap, shiftedQuadraticRow_diagonalReflect]
    simp only [star_mul, star_intCast, liftWeight_star, Complex.star_def, Complex.conj_I, Prod.swap]
    ring
  · rw [star_sum, Finset.mul_sum, ← sum_relative_swap n
      (fun r => liftWeight n r * ((r.2 : ℂ) * Complex.I) *
        shiftedQuadraticRow n (diagonalReflect n V) (interchangeDiagonal γ) r)]
    apply Finset.sum_congr rfl
    intro r _
    rw [liftWeight_swap, shiftedQuadraticRow_diagonalReflect]
    simp only [star_mul, star_intCast, liftWeight_star, Complex.star_def, Complex.conj_I, Prod.swap]
    ring

theorem diagonalPairFactor_mul_star (γ : Fin 4) :
    diagonalPairFactor γ * star (diagonalPairFactor γ) = 1 := by
  unfold diagonalPairFactor
  split_ifs <;> simp [Complex.star_def, Complex.I_mul_I]

/-- The finite version of (B.8) obtained from the genuine exterior
symmetry of the input polynomial. -/
theorem shiftedQuadraticRow_diagonal_of_invariant (n : ℕ) (V : Alg (pairCount n))
    (hV : diagonalReflect n V = V) (γ : Fin 4) (r : Position) :
    shiftedQuadraticRow n V γ r = diagonalPairFactor γ *
      star (shiftedQuadraticRow n V (interchangeDiagonal γ) r.swap) := by
  have h := shiftedQuadraticRow_diagonalReflect n V γ r
  rw [hV] at h
  rw [h, star_mul, star_star]
  symm
  calc
    _ = (diagonalPairFactor γ * star (diagonalPairFactor γ)) * shiftedQuadraticRow n V γ r :=
      by ring
    _ = _ := by rw [diagonalPairFactor_mul_star, one_mul]

end TiltedIsing.Impl.Reference.GMT17Native
