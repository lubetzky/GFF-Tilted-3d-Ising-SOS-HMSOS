-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeDiagonalKernel
public import TiltedIsing.Impl.Reference.GMT17NativeChiralityTrajectory
import Mathlib.Tactic

/-! # Diagonal symmetry through the regenerated potential

The composition of the two conjugate reflections is linear and preserves
the actual dressed covariance at the original ratio. The diagonal
reflection therefore follows from linear step equivariance and (B.1).
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

private theorem diagonalReflect_kineticWord (n : ℕ) (γ : Fin 4) (x e : Position) :
    diagonalReflect n (kineticWord n γ x e) =
      diagonalPairFactor γ • kineticWord n (interchangeDiagonal γ) x.swap e.swap := by
  have hd : diagonalReflectGen n (symmetricDifference n x e γ) =
      diagonalFieldFactor γ • symmetricDifference n x.swap e.swap (interchangeDiagonal γ) := by
    have hsub : (x - e).swap = x.swap - e.swap := rfl
    unfold symmetricDifference
    simp only [map_smulₛₗ, starRingEnd_apply, star_div₀, star_one, star_ofNat, map_sub,
      diagonalReflectGen_majorana, swap_add_position, hsub, ← smul_sub]
    rw [smul_comm (1 / 2 : ℂ)]
  simp only [diagonalReflect, kineticWord, map_mul, conjugateExterior_ι,
    diagonalReflectGen_majorana, hd, map_smul]
  rw [smul_mul_smul_comm, ← pow_two, diagonalFieldFactor_sq]

/-- The actual sine kinetic subtraction transforms as the source's
diagonal quadratic action under (B.4). -/
theorem diagonalReflect_kineticPotential (n : ℕ) (V : Alg (pairCount n)) :
    diagonalReflect n (kineticPotential n V) = kineticPotential n (diagonalReflect n V) := by
  unfold kineticPotential
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun x => ?_
  rw [map_sum]
  refine Fintype.sum_equiv interchangeDiagonal _ _ fun γ => ?_
  change diagonalReflect n
      ((Complex.I * kineticA n V γ) • kineticWord n γ (liftSite x) e₁ +
        (Complex.I * kineticB n V γ) • kineticWord n γ (liftSite x) e₂) =
    (Complex.I * kineticA n (diagonalReflect n V) (interchangeDiagonal γ)) •
        kineticWord n (interchangeDiagonal γ) (liftSite x.swap) e₁ +
      (Complex.I * kineticB n (diagonalReflect n V) (interchangeDiagonal γ)) •
        kineticWord n (interchangeDiagonal γ) (liftSite x.swap) e₂
  have hsmul (c : ℂ) (W : Alg (pairCount n)) :
      diagonalReflect n (c • W) = star c • diagonalReflect n W :=
    conjugateExterior_smul _ c W
  obtain ⟨ha, hb⟩ := kinetic_moments_diagonalReflect n V γ
  have hcoeff (c : ℂ) :
      star (Complex.I * c) * diagonalPairFactor γ =
        Complex.I * (-diagonalPairFactor γ * star c) := by
    simp only [star_mul, Complex.star_def, Complex.conj_I]
    ring
  simp only [map_add, hsmul, diagonalReflect_kineticWord, ha, hb, smul_smul, hcoeff,
    show e₁.swap = e₂ from rfl, show e₂.swap = e₁ from rfl,
    show (liftSite x).swap = liftSite x.swap from rfl]
  exact add_comm _ _

private noncomputable def quarterTurnGen (n : ℕ) : Gen (pairCount n) →ₗ[ℂ] Gen (pairCount n) where
  toFun U := diagonalReflectGen n (horizontalReflectGen n U)
  map_add' _ _ := by simp only [map_add]
  map_smul' _ _ := by simp only [map_smulₛₗ, starRingEnd_apply, star_star, RingHom.id_apply]

private theorem map_quarterTurnGen (n : ℕ) (V : Alg (pairCount n)) :
    ExteriorAlgebra.map (quarterTurnGen n) V = diagonalReflect n (horizontalReflect n V) := by
  unfold diagonalReflect horizontalReflect
  induction V using ExteriorAlgebra.induction with
  | algebraMap c => rw [AlgHom.commutes, conjugateExterior_algebraMap,
      conjugateExterior_algebraMap, star_star]
  | ι x => rw [ExteriorAlgebra.map_apply_ι, conjugateExterior_ι, conjugateExterior_ι]; rfl
  | mul U V hU hV => simp only [map_mul, hU, hV]
  | add U V hU hV => simp only [map_add, hU, hV]

private def quarterTurnLeg (a : Leg) : Leg :=
  ((reflectY a.1).swap, interchangeDiagonal a.2)

private noncomputable def quarterTurnFactor (a : Leg) : ℂ :=
  star (horizontalFieldSign a.2) * diagonalFieldFactor a.2

private theorem quarterTurnGen_majorana (n : ℕ) (a : Leg) :
    quarterTurnGen n (majoranaVector n a.1 a.2) =
      quarterTurnFactor a • majoranaVector n (quarterTurnLeg a).1 (quarterTurnLeg a).2 := by
  change diagonalReflectGen n (horizontalReflectGen n (majoranaVector n a.1 a.2)) = _
  simp only [horizontalReflectGen_majorana, map_smulₛₗ, starRingEnd_apply,
    diagonalReflectGen_majorana, smul_smul, quarterTurnFactor, quarterTurnLeg]

private theorem quarterTurnGen_internal (n : ℕ) (a : Leg) :
    quarterTurnGen n (internalVector n a.1 a.2) =
      quarterTurnFactor a • internalVector n (quarterTurnLeg a).1 (quarterTurnLeg a).2 := by
  change diagonalReflectGen n (horizontalReflectGen n (internalVector n a.1 a.2)) = _
  simp only [horizontalReflectGen_internal, map_smulₛₗ, starRingEnd_apply,
    diagonalReflectGen_internal, smul_smul, quarterTurnFactor, quarterTurnLeg]

private theorem quarterTurn_covariance (n j : ℕ) (z : ℂ) (a b : Leg) :
    (quarterTurnFactor a * quarterTurnFactor b) *
        finiteCovariance n j z (quarterTurnLeg a) (quarterTurnLeg b) =
      finiteCovariance n j z a b := by
  by_cases h : a.2 = b.2
  · have hfactor : quarterTurnFactor a * quarterTurnFactor b = diagonalPairFactor a.2 := by
      simp only [quarterTurnFactor, ← h, ← pow_two, mul_pow, ← star_pow, horizontalFieldSign_sq,
        star_one, one_mul, diagonalFieldFactor_sq]
    rw [hfactor]
    exact (finiteCovariance_diagonal_star n j z (reflectY a.1, a.2) (reflectY b.1, b.2)).trans
      (by rw [finiteCovariance_reflectY_star, star_star, star_star])
  · have h' : (quarterTurnLeg a).2 ≠ (quarterTurnLeg b).2 :=
      fun hh => h (interchangeDiagonal.injective hh)
    unfold finiteCovariance
    rw [if_neg h, if_neg h', mul_zero]

/-- Appendix B (B.4) for each actual generated finite potential. -/
theorem diagonalReflect_finitePotential (n j : ℕ) (v : ℝ) :
    diagonalReflect n (finitePotential n v j) = finitePotential n v j := by
  induction j with
  | zero => exact diagonalReflect_barePotential n v
  | succ j ih =>
    let V := finitePotential n v j
    have hH : horizontalReflect n V = V := horizontalReflect_finitePotential n j v
    have hV : ExteriorAlgebra.map (quarterTurnGen n) V = V := by
      rw [map_quarterTurnGen, hH]
      exact ih
    have hK : ExteriorAlgebra.map (quarterTurnGen n) (kineticPotential n V) =
        kineticPotential n V := by
      rw [map_quarterTurnGen, horizontalReflect_kineticPotential, hH, diagonalReflect_kineticPotential]
      exact congrArg (kineticPotential n) ih
    have hStep := map_connectedStep_of_fieldSymmetry n j V (quarterTurnGen n) quarterTurnLeg
      quarterTurnFactor (quarterTurnGen_majorana n) (quarterTurnGen_internal n)
      (quarterTurn_covariance n j (ratio n V)) hV hK
    rw [map_quarterTurnGen] at hStep
    change diagonalReflect n (horizontalReflect n (finitePotential n v (j + 1))) =
      finitePotential n v (j + 1) at hStep
    rwa [horizontalReflect_finitePotential] at hStep

/-- The scalar kinetic identities in (6.21) on the generated trajectory.
Lean labels zero and two are the paper's odd labels, and have b = −z. -/
theorem finitePotential_kinetic_readout (n j : ℕ) (v : ℝ) :
    star (ratio n (finitePotential n v j)) = ratio n (finitePotential n v j) ∧
      ∀ γ, kineticA n (finitePotential n v j) γ = Complex.I * ratio n (finitePotential n v j) ∧
        kineticB n (finitePotential n v j) γ =
          if plusChirality γ then -ratio n (finitePotential n v j) else ratio n (finitePotential n v j) := by
  apply kinetic_readout_of_momentSymmetries
  · intro γ r
    simpa only [horizontalReflect_finitePotential] using
      shiftedQuadraticRow_horizontalReflect n (finitePotential n v j) γ r
  · intro γ r
    simpa only [blockInterchange_finitePotential] using
      shiftedQuadraticRow_blockInterchange n (finitePotential n v j) γ r
  · intro γ r
    simpa only [chiralInterchange_finitePotential] using
      shiftedQuadraticRow_chiralInterchange n (finitePotential n v j) γ r
  · exact shiftedQuadraticRow_diagonal_of_invariant n _ (diagonalReflect_finitePotential n j v)

end TiltedIsing.Impl.Reference.GMT17Native
