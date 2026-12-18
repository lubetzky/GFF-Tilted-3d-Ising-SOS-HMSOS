-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeWickStepTranslation
public import TiltedIsing.Impl.Reference.GMT17NativeConjugateExterior
import Mathlib.Tactic

/-! # The horizontal conjugate reflection of native Majorana fields

The two Grassmann blocks carry the same signs in (B.1).
The reflection sends a winding `(a,b)` to `(a,-b)`, whose
antiperiodic character is the same. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

/-- The four field signs in Appendix B (B.1), in paper order. -/
@[expose] def horizontalFieldSign (γ : Fin 4) : ℂ := ![1, -1, -1, 1] γ

theorem horizontalFieldSign_sq (γ : Fin 4) : horizontalFieldSign γ ^ 2 = 1 := by
  fin_cases γ <;> norm_num [horizontalFieldSign]

private def externalTwin (n : ℕ) (i : Fin (4 * pairCount n)) (hi : InPhiBlock i) :
    Fin (4 * pairCount n) :=
  ⟨i.val + 2 * pairCount n, by
    unfold InPhiBlock at hi
    omega⟩

private noncomputable def horizontalImage (n : ℕ) (i : Fin (4 * pairCount n)) :
    Gen (pairCount n) :=
  if hi : InPhiBlock i then
    let a := internalLeg n (externalTwin n i hi)
    horizontalFieldSign a.2 • majoranaVector n (reflectY a.1) a.2
  else
    let a := internalLeg n i
    horizontalFieldSign a.2 • internalVector n (reflectY a.1) a.2

/-- The conjugate-linear generator map for the horizontal reflection in
(B.1). Coefficients are conjugated before the signs and reflection. -/
noncomputable def horizontalReflectGen (n : ℕ) :
    Gen (pairCount n) →ₛₗ[starRingEnd ℂ] Gen (pairCount n) where
  toFun U := ∑ i, star (U i) • horizontalImage n i
  map_add' U V := by
    simp only [Pi.add_apply, star_add, add_smul, Finset.sum_add_distrib]
  map_smul' c U := by
    change (∑ i, star (c * U i) • horizontalImage n i) =
      star c • ∑ i, star (U i) • horizontalImage n i
    simp only [star_mul, Finset.smul_sum, mul_smul]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm (star (U i)) (star c) _

private theorem horizontalReflectGen_single (n : ℕ) (i : Fin (4 * pairCount n)) :
    horizontalReflectGen n (Pi.single i 1) = horizontalImage n i := by
  change ∑ j, star ((Pi.single i 1 : Gen (pairCount n)) j) • horizontalImage n j = _
  classical
  simp [Pi.single_apply]

theorem reflectY_add (x y : Position) : reflectY (x + y) = reflectY x + reflectY y :=
  Prod.ext rfl (neg_add _ _)

theorem reflectY_periodDisplacement (n : ℕ) (q : Position) :
    reflectY (periodDisplacement n q) = periodDisplacement n (reflectY q) :=
  Prod.ext rfl (neg_mul_eq_mul_neg _ _)

theorem windingSign_reflectY (q : Position) :
    windingSign (reflectY q) = windingSign q := by
  unfold windingSign
  have h : (q.1 + -q.2) % 2 = 0 ↔ (q.1 + q.2) % 2 = 0 := by omega
  change (if (q.1 + -q.2) % 2 = 0 then 1 else -1) = _
  simp only [h]

private theorem windingSign_star (q : Position) : star (windingSign q) = windingSign q := by
  unfold windingSign
  split_ifs <;> simp

theorem reflectY_lift (n : ℕ) (x : Position) :
    reflectY x = reflectY (liftSite (reduceSite n x)) +
      periodDisplacement n (reflectY (x.1 / (side n : ℤ), x.2 / (side n : ℤ))) := by
  rw [← reflectY_periodDisplacement, ← reflectY_add, liftSite_reduce_add_period]

theorem horizontalReflectGen_majorana (n : ℕ) (x : Position) (γ : Fin 4) :
    horizontalReflectGen n (majoranaVector n x γ) =
      horizontalFieldSign γ • majoranaVector n (reflectY x) γ := by
  let y := reduceSite n x
  let q : Position := (x.1 / (side n : ℤ), x.2 / (side n : ℤ))
  have hs : seamSign n x = windingSign q := by rfl
  have hb : horizontalImage n (fieldIndex y γ) =
      horizontalFieldSign γ • majoranaVector n (reflectY (liftSite y)) γ := by
    unfold horizontalImage
    rw [dite_eq_left (inPhi_fieldIndex n y γ)]
    have ht : externalTwin n (fieldIndex y γ) (inPhi_fieldIndex n y γ) =
        internalIndex n y γ := rfl
    rw [ht, internalLeg_internalIndex]
  have hr : majoranaVector n (reflectY x) γ =
      windingSign q • majoranaVector n (reflectY (liftSite y)) γ := by
    rw [reflectY_lift, majoranaVector_add_period, windingSign_reflectY]
  change horizontalReflectGen n (seamSign n x • Pi.single (fieldIndex y γ) 1) = _
  rw [map_smulₛₗ, horizontalReflectGen_single, hb, show (starRingEnd ℂ) _ = star _ from rfl,
    hs, windingSign_star, hr, smul_comm (windingSign q)]

theorem internalVector_add_period_reflect (n : ℕ) (x q : Position) (γ : Fin 4) :
    internalVector n (x + periodDisplacement n q) γ = windingSign q • internalVector n x γ := by
  simp only [internalVector, reduceSite_add_period, seamSign_add_period, mul_smul]

theorem horizontalReflectGen_internal (n : ℕ) (x : Position) (γ : Fin 4) :
    horizontalReflectGen n (internalVector n x γ) =
      horizontalFieldSign γ • internalVector n (reflectY x) γ := by
  let y := reduceSite n x
  let q : Position := (x.1 / (side n : ℤ), x.2 / (side n : ℤ))
  have hs : seamSign n x = windingSign q := by rfl
  have hb : horizontalImage n (internalIndex n y γ) =
      horizontalFieldSign γ • internalVector n (reflectY (liftSite y)) γ := by
    rw [horizontalImage, dite_eq_right (not_inPhi_internalIndex n y γ), internalLeg_internalIndex]
  have hr : internalVector n (reflectY x) γ =
      windingSign q • internalVector n (reflectY (liftSite y)) γ := by
    rw [reflectY_lift, internalVector_add_period_reflect, windingSign_reflectY]
  change horizontalReflectGen n (seamSign n x • Pi.single (internalIndex n y γ) 1) = _
  rw [map_smulₛₗ, horizontalReflectGen_single, hb, show (starRingEnd ℂ) _ = star _ from rfl,
    hs, windingSign_star, hr, smul_comm (windingSign q)]

/-- The conjugate reflection on both sets of Grassmann fields in (B.1). -/
@[expose] noncomputable def horizontalReflect (n : ℕ) : Alg (pairCount n) →+* Alg (pairCount n) :=
  conjugateExterior (horizontalReflectGen n)

theorem fermiPhase_star (γ : Fin 4) (x : Position) :
    star (fermiPhase γ x) = fermiPhase γ x := by
  have h := eq_or_eq_neg_of_sq_eq_sq (fermiPhase γ x) 1 (by simp [fermiPhase_sq])
  rcases h with h | h <;> simp [h]

theorem fermiPhase_neg_position (γ : Fin 4) (x : Position) :
    fermiPhase γ (-x) = fermiPhase γ x := by
  have h₁ : fermiPhase γ x * fermiPhase γ (-x) = 1 := by
    rw [← fermiPhase_add, add_neg_cancel]
    simp [fermiPhase, positionCharacter]
  have h₂ : fermiPhase γ x * fermiPhase γ x = 1 := by
    rw [← pow_two, fermiPhase_sq]
  apply mul_left_cancel₀ (a := fermiPhase γ x)
  · intro h
    rw [h, zero_mul] at h₂
    exact zero_ne_one h₂
  · rw [h₁, h₂]

theorem fermiPhase_reflectY (γ : Fin 4) (x : Position) :
    fermiPhase γ (reflectY x) = fermiPhase γ x := by
  have hx : reflectY x = (x.1, 0) + -(0, x.2) := by
    apply Prod.ext <;> simp [reflectY]
  have hy : x = (x.1, 0) + (0, x.2) := by
    apply Prod.ext <;> simp
  rw [hx, fermiPhase_add, fermiPhase_neg_position, ← fermiPhase_add, ← hy]

private theorem fermiPrefactor_star_mul_sign (γ : Fin 4) :
    star (fermiPrefactor γ) * horizontalFieldSign γ = fermiPrefactor γ := by
  fin_cases γ <;> norm_num [fermiPrefactor, horizontalFieldSign, Complex.star_def]

/-- In the phased variables of (2.22), (B.1) acts by ordinary horizontal
reflection on an original lattice field, at every signed lift. -/
theorem horizontalReflectGen_siteVector (n : ℕ) (x : Position) :
    horizontalReflectGen n (siteVector n x) = siteVector n (reflectY x) := by
  unfold siteVector
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro γ _
  rw [map_smulₛₗ, horizontalReflectGen_majorana]
  change star (fermiPrefactor γ * fermiPhase γ x) •
    (horizontalFieldSign γ • majoranaVector n (reflectY x) γ) = _
  rw [star_mul, fermiPhase_star, smul_smul, fermiPhase_reflectY]
  congr 1
  rw [mul_assoc, fermiPrefactor_star_mul_sign, mul_comm]

private theorem horizontalReflect_ι_site (n : ℕ) (x : Position) :
    horizontalReflect n (ExteriorAlgebra.ι ℂ (siteVector n x)) =
      ExteriorAlgebra.ι ℂ (siteVector n (reflectY x)) := by
  rw [horizontalReflect, conjugateExterior_ι, horizontalReflectGen_siteVector]

/-- The oriented bilinear `E_b` of (2.10)–(2.11), at zero mass. -/
noncomputable def nativeBond (n : ℕ) (horizontal : Bool) (x : Position) :
    Alg (pairCount n) :=
  bondPrefactor horizontal •
    (ExteriorAlgebra.ι ℂ (siteVector n x) *
      ExteriorAlgebra.ι ℂ (siteVector n (x + bondDirection horizontal)))

/-- Equation (B.1) on an individual oriented horizontal bond. -/
theorem horizontalReflect_nativeBond_horizontal (n : ℕ) (x : Position) :
    horizontalReflect n (nativeBond n true x) = nativeBond n true (reflectY x) := by
  have h : reflectY (x + bondDirection true) = reflectY x + bondDirection true := by
    rw [reflectY_add]
    rfl
  unfold nativeBond
  change conjugateExterior (horizontalReflectGen n)
      (bondPrefactor true •
        (ExteriorAlgebra.ι ℂ (siteVector n x) *
          ExteriorAlgebra.ι ℂ (siteVector n (x + bondDirection true)))) = _
  rw [conjugateExterior_smul, map_mul]
  change star (bondPrefactor true) •
    (horizontalReflect n (ExteriorAlgebra.ι ℂ (siteVector n x)) *
      horizontalReflect n (ExteriorAlgebra.ι ℂ (siteVector n (x + bondDirection true)))) = _
  simp only [horizontalReflect_ι_site, h, bondPrefactor, ite_true, star_one]

/-- Equation (B.1) on an individual oriented vertical bond. Its
Grassmann swap cancels the conjugation of the vertical prefactor i. -/
theorem horizontalReflect_nativeBond_vertical (n : ℕ) (x : Position) :
    horizontalReflect n (nativeBond n false x) = nativeBond n false (reflectY (x + e₂)) := by
  have h : reflectY (x + e₂) + bondDirection false = reflectY x := by
    rw [reflectY_add]
    apply Prod.ext <;> simp [reflectY, bondDirection, e₂]
  unfold nativeBond
  change conjugateExterior (horizontalReflectGen n)
      (bondPrefactor false •
        (ExteriorAlgebra.ι ℂ (siteVector n x) *
          ExteriorAlgebra.ι ℂ (siteVector n (x + e₂)))) = _
  rw [conjugateExterior_smul, map_mul]
  change star (bondPrefactor false) •
    (horizontalReflect n (ExteriorAlgebra.ι ℂ (siteVector n x)) *
      horizontalReflect n (ExteriorAlgebra.ι ℂ (siteVector n (x + e₂)))) = _
  rw [horizontalReflect_ι_site, horizontalReflect_ι_site, h]
  simp only [bondPrefactor, Complex.star_def]
  rw [show ExteriorAlgebra.ι ℂ (siteVector n (reflectY x)) *
      ExteriorAlgebra.ι ℂ (siteVector n (reflectY (x + e₂))) =
      -(ExteriorAlgebra.ι ℂ (siteVector n (reflectY (x + e₂))) *
        ExteriorAlgebra.ι ℂ (siteVector n (reflectY x))) from
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)]
  simp

end TiltedIsing.Impl.Reference.GMT17Native
