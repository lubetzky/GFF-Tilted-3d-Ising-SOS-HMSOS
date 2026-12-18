-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTranslation
import Mathlib.Tactic

/-! # Translation of the kinetic subtraction

Each diagonal quadratic summand involves two equal Fermi characters,
whose product is one. Periods in either direction also contribute two
equal seam signs. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

/-- Each of the four Fermi characters of (2.22) has order at most two. -/
theorem fermiPhase_sq (γ : Fin 4) (t : Position) : fermiPhase γ t ^ 2 = 1 := by
  rw [pow_two, ← fermiPhase_add]
  fin_cases γ
  · simp [fermiPhase, fermiPoint, positionCharacter]
  · simp only [fermiPhase, fermiPoint, positionCharacter, Prod.fst_add]
    rw [← Complex.exp_int_mul_two_pi_mul_I t.1]
    congr 1
    push_cast
    ring
  · simp only [fermiPhase, fermiPoint, positionCharacter, Prod.fst_add, Prod.snd_add]
    rw [← Complex.exp_int_mul_two_pi_mul_I (t.1 + t.2)]
    congr 1
    push_cast
    ring
  · simp only [fermiPhase, fermiPoint, positionCharacter, Prod.snd_add]
    rw [← Complex.exp_int_mul_two_pi_mul_I t.2]
    congr 1
    push_cast
    ring

private theorem translateSlowGen_symmetricDifference (n : ℕ) (t x e : Position)
    (γ : Fin 4) :
    translateSlowGen n t (symmetricDifference n x e γ) =
      fermiPhase γ t • symmetricDifference n (x + t) e γ := by
  unfold symmetricDifference
  simp only [map_smul, map_sub, translateSlowGen_majoranaVector, add_right_comm x e t,
    sub_add_eq_add_sub]
  rw [← smul_sub, smul_comm (1 / 2 : ℂ)]

private theorem symmetricDifference_add_period (n : ℕ) (x e q : Position)
    (γ : Fin 4) :
    symmetricDifference n (x + periodDisplacement n q) e γ =
      windingSign q • symmetricDifference n x e γ := by
  unfold symmetricDifference
  rw [add_right_comm x (periodDisplacement n q) e, add_sub_right_comm,
    majoranaVector_add_period, majoranaVector_add_period, ← smul_sub, smul_comm]

@[expose] noncomputable def kineticWord (n : ℕ) (γ : Fin 4) (x e : Position) :
    Alg (pairCount n) :=
  (ExteriorAlgebra.ι ℂ) (majoranaVector n x γ) *
    (ExteriorAlgebra.ι ℂ) (symmetricDifference n x e γ)

theorem kineticWord_add_period (n : ℕ) (γ : Fin 4) (x e q : Position) :
    kineticWord n γ (x + periodDisplacement n q) e = kineticWord n γ x e := by
  have h : windingSign q * windingSign q = 1 := by
    unfold windingSign
    split_ifs <;> norm_num
  simp only [kineticWord, majoranaVector_add_period, symmetricDifference_add_period, map_smul]
  rw [smul_mul_smul_comm, h, one_smul]

private theorem translateSlow_kineticWord (n : ℕ) (γ : Fin 4) (x e t : Position) :
    translateSlow n t (kineticWord n γ x e) = kineticWord n γ (x + t) e := by
  simp only [translateSlow, kineticWord, map_mul, ExteriorAlgebra.map_apply_ι,
    translateSlowGen_majoranaVector, translateSlowGen_symmetricDifference, map_smul]
  rw [smul_mul_smul_comm, ← pow_two, fermiPhase_sq, one_smul]

private theorem kineticWord_translate_lift (n : ℕ) (γ : Fin 4) (x : Site n) (e t : Position) :
    kineticWord n γ (liftSite x + t) e = kineticWord n γ (liftSite (x + reduceSite n t)) e := by
  let y := liftSite x + t
  have hred : reduceSite n y = x + reduceSite n t := by
    have h : reduceSite n (liftSite x + t) = reduceSite n (liftSite x) + reduceSite n t :=
      Prod.ext (Int.cast_add (liftSite x).1 t.1) (Int.cast_add (liftSite x).2 t.2)
    rw [reduceSite_lift] at h
    exact h
  have hrep := liftSite_reduce_add_period n y
  change kineticWord n γ y e = _
  rw [← hred, ← kineticWord_add_period n γ (liftSite (reduceSite n y)) e
    (y.1 / (side n : ℤ), y.2 / (side n : ℤ)), hrep]

/-- The polynomial used for subtraction in (6.46) is translation invariant
for any input. The diagonal jets are scalars in each translated word. -/
theorem translateSlow_kineticPotential (n : ℕ) (V : Alg (pairCount n)) (t : Position) :
    translateSlow n t (kineticPotential n V) = kineticPotential n V := by
  unfold kineticPotential
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.addRight (reduceSite n t)) _ _ ?_
  intro x
  simp only [map_sum, Equiv.coe_addRight]
  apply Finset.sum_congr rfl
  intro γ _
  change translateSlow n t
      ((Complex.I * kineticA n V γ) • kineticWord n γ (liftSite x) e₁ +
       (Complex.I * kineticB n V γ) • kineticWord n γ (liftSite x) e₂) =
      (Complex.I * kineticA n V γ) • kineticWord n γ (liftSite (x + reduceSite n t)) e₁ +
      (Complex.I * kineticB n V γ) • kineticWord n γ (liftSite (x + reduceSite n t)) e₂
  simp only [map_add, map_smul, translateSlow_kineticWord, kineticWord_translate_lift]

/-- In lifted coordinates the Fermi phases of two contracted equal labels
cancel under a simultaneous translation. -/
theorem finiteCovariance_translate_twisted (n j : ℕ) (z : ℂ) (a b : Leg) (t : Position) :
    (fermiPhase a.2 t * fermiPhase b.2 t) *
      finiteCovariance n j z (a.1 + t, a.2) (b.1 + t, b.2) =
      finiteCovariance n j z a b := by
  rw [finiteCovariance_translate]
  by_cases hab : a.2 = b.2
  · rw [hab, ← pow_two, fermiPhase_sq, one_mul]
  · rw [finiteCovariance, ite_eq_right hab, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Native
