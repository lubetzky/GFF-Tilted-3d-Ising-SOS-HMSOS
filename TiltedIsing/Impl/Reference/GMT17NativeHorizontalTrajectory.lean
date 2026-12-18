-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeHorizontalKernel
public import TiltedIsing.Impl.Reference.GMT17NativeHorizontalStep
import TiltedIsing.Impl.Reference.GMT17NativeHorizontalBare
import Mathlib.Tactic

/-! # Horizontal reality at every generated scale

The local kinetic polynomial and the finite sine readout transform with the
same two coordinate signs. This closes the conjugate symmetry induction
through the subtracted and normalized step (6.46)–(6.52).
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

theorem reflectY_sub_position (x y : Position) :
    reflectY (x - y) = reflectY x - reflectY y := by
  apply Prod.ext <;> simp [reflectY, sub_eq_add_neg, add_comm]

private theorem horizontalReflectGen_difference (n : ℕ) (x e : Position) (γ : Fin 4) :
    horizontalReflectGen n (symmetricDifference n x e γ) =
      horizontalFieldSign γ • symmetricDifference n (reflectY x) (reflectY e) γ := by
  unfold symmetricDifference
  simp only [map_smulₛₗ, starRingEnd_apply, star_div₀, star_one, star_ofNat, map_sub,
    horizontalReflectGen_majorana, reflectY_add, reflectY_sub_position, ← smul_sub]
  rw [smul_comm (1 / 2 : ℂ)]

private theorem horizontalReflect_kineticWord (n : ℕ) (γ : Fin 4) (x e : Position) :
    horizontalReflect n (kineticWord n γ x e) = kineticWord n γ (reflectY x) (reflectY e) := by
  simp only [horizontalReflect, kineticWord, map_mul, conjugateExterior_ι,
    horizontalReflectGen_majorana, horizontalReflectGen_difference, map_smul]
  rw [smul_mul_smul_comm, ← pow_two, horizontalFieldSign_sq, one_smul]

theorem kineticWord_neg_direction (n : ℕ) (γ : Fin 4) (x e : Position) :
    kineticWord n γ x (-e) = -kineticWord n γ x e := by
  unfold kineticWord symmetricDifference
  rw [sub_neg_eq_add, ← sub_eq_add_neg, ← neg_sub, smul_neg, map_neg, mul_neg]

def reflectSiteY (n : ℕ) : Equiv.Perm (Site n) :=
  (Equiv.refl _).prodCongr (Equiv.neg _)

theorem kineticWord_reflect_lift (n : ℕ) (γ : Fin 4) (x : Site n) (e : Position) :
    kineticWord n γ (reflectY (liftSite x)) e =
      kineticWord n γ (liftSite (reflectSiteY n x)) e := by
  let y : Position := reflectY (liftSite x)
  have hy : reduceSite n y = reflectSiteY n x := by
    change reduceSite n (reflectY (liftSite x)) = _
    have h (z : Position) : reduceSite n (reflectY z) = reflectY (reduceSite n z) := by
      simp [reflectY, reduceSite]
    rw [h, reduceSite_lift]
    rfl
  have hlift := liftSite_reduce_add_period n y
  rw [hy] at hlift
  change kineticWord n γ y e = _
  rw [← hlift, kineticWord_add_period]

/-- The exact finite sine subtraction commutes with the Appendix B
horizontal conjugate reflection (B.1). -/
theorem horizontalReflect_kineticPotential (n : ℕ) (V : Alg (pairCount n)) :
    horizontalReflect n (kineticPotential n V) = kineticPotential n (horizontalReflect n V) := by
  unfold kineticPotential
  rw [map_sum]
  refine Fintype.sum_equiv (reflectSiteY n) _ _ fun x => ?_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro γ _
  change horizontalReflect n
      ((Complex.I * kineticA n V γ) • kineticWord n γ (liftSite x) e₁ +
        (Complex.I * kineticB n V γ) • kineticWord n γ (liftSite x) e₂) =
    (Complex.I * kineticA n (horizontalReflect n V) γ) •
        kineticWord n γ (liftSite (reflectSiteY n x)) e₁ +
      (Complex.I * kineticB n (horizontalReflect n V) γ) •
        kineticWord n γ (liftSite (reflectSiteY n x)) e₂
  have hsmul (c : ℂ) (W : Alg (pairCount n)) :
      horizontalReflect n (c • W) = star c • horizontalReflect n W :=
    conjugateExterior_smul _ c W
  obtain ⟨ha, hb⟩ := kinetic_moments_horizontalReflect n V γ
  simp only [map_add, hsmul, horizontalReflect_kineticWord, ha, hb,
    star_mul, Complex.star_def, Complex.conj_I, mul_neg]
  simp only [show reflectY e₁ = e₁ from rfl, show reflectY e₂ = -e₂ from rfl,
    kineticWord_reflect_lift, kineticWord_neg_direction, smul_neg, neg_smul, neg_neg, mul_comm]

/-- The actual finite trajectory preserves (B.1) through every scale,
at each period and real bare coupling. -/
theorem horizontalReflect_finitePotential (n j : ℕ) (v : ℝ) :
    horizontalReflect n (finitePotential n v j) = finitePotential n v j := by
  induction j with
  | zero => exact horizontalReflect_barePotential n v
  | succ j ih =>
    simp only [finitePotential]
    rw [horizontalReflect_connectedStep_of_localization n j _ (ratio_horizontalReflect n _)
      (horizontalReflect_kineticPotential n _).symm, ih]

/-- Reality of the two scalar readouts in (6.33) and (6.40)
for each actual generated finite potential. -/
theorem finitePotential_readouts_real (n j : ℕ) (v : ℝ) :
    star (ell n (finitePotential n v j)) = ell n (finitePotential n v j) ∧
      star (ratio n (finitePotential n v j)) = ratio n (finitePotential n v j) := by
  have h := horizontalReflect_finitePotential n j v
  exact ⟨ell_star_of_horizontalReflect n _ h,
    (ratio_horizontalReflect n (finitePotential n v j)).symm.trans (congrArg (ratio n) h)⟩

end TiltedIsing.Impl.Reference.GMT17Native
