-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeKernelConjugation
public import TiltedIsing.Impl.Reference.GMT17NativeHorizontalReflection
public import TiltedIsing.Impl.Reference.GMT17NativeMomentSymmetry
import Mathlib.Algebra.Star.Module
import Mathlib.Tactic

/-! # Appendix B (B.1) on the actual finite kernels

Signed external probes use the same twisted lifts as the generators.
Their overlaps do not change when both probes are reflected.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

private theorem fieldIndex_eq_iff (n : ℕ) (x y : Site n) (a b : Fin 4) :
    fieldIndex x a = fieldIndex y b ↔ x = y ∧ a = b := by
  constructor
  · intro h
    have he : internalIndex n x a = internalIndex n y b :=
      Fin.ext (congrArg (fun (i : Fin (4 * pairCount n)) => i.val + 2 * pairCount n) h)
    have hp := congrArg (internalLeg n) he
    rw [internalLeg_internalIndex, internalLeg_internalIndex] at hp
    have hxy := congrArg (fun l : Leg => reduceSite n l.1) hp
    exact ⟨by simpa only [reduceSite_lift] using hxy, congrArg Prod.snd hp⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem liftSeam_sq (n : ℕ) (x : Position) : seamSign n x ^ 2 = 1 := by
  unfold seamSign
  split_ifs <;> norm_num

theorem liftSeam_star (n : ℕ) (x : Position) : star (seamSign n x) = seamSign n x := by
  unfold seamSign
  split_ifs <;> simp

theorem reflected_seam_product (n : ℕ) (x y : Position)
    (h : reduceSite n x = reduceSite n y) :
    seamSign n (reflectY x) * seamSign n (reflectY y) = seamSign n x * seamSign n y := by
  have hs (z : Position) :
      seamSign n (reflectY z) = seamSign n z * seamSign n (reflectY (liftSite (reduceSite n z))) := by
    rw [reflectY_lift, seamSign_add_period, windingSign_reflectY]
    rfl
  rw [hs x, hs y, h]
  calc
    _ = seamSign n x * seamSign n y * seamSign n (reflectY (liftSite (reduceSite n y))) ^ 2 :=
      by ring
    _ = _ := by rw [liftSeam_sq, mul_one]

theorem liftedLegEval_majorana (n : ℕ) (a b : Leg) :
    liftedLegEval n a (majoranaVector n b.1 b.2) =
      if reduceSite n a.1 = reduceSite n b.1 ∧ a.2 = b.2 then
        seamSign n a.1 * seamSign n b.1 else 0 := by
  simp [liftedLegEval, majoranaVector, Pi.single_apply, fieldIndex_eq_iff, Pi.smul_apply,
    smul_eq_mul, mul_ite]

theorem liftedLegEval_internal (n : ℕ) (a b : Leg) :
    liftedLegEval n a (internalVector n b.1 b.2) = 0 := by
  have hn : fieldIndex (reduceSite n a.1) a.2 ≠ internalIndex n (reduceSite n b.1) b.2 := by
    intro h
    exact not_inPhi_internalIndex n _ _ (h ▸ inPhi_fieldIndex n _ _)
  simp [liftedLegEval, internalVector, Pi.smul_apply, Pi.single_eq_of_ne hn]

@[expose] noncomputable def liftedLegLinear (n : ℕ) (a : Leg) : Gen (pairCount n) →ₗ[ℂ] ℂ where
  toFun := liftedLegEval n a
  map_add' _ _ := mul_add _ _ _
  map_smul' c u := by
    change _ * (c * _) = c * (_ * _)
    ring

private theorem liftedLegEval_horizontal (n : ℕ) (a : Leg) (u : Gen (pairCount n)) :
    liftedLegEval n (reflectY a.1, a.2) (horizontalReflectGen n u) =
      horizontalFieldSign a.2 * star (liftedLegEval n a u) := by
  let K := (starLinearEquiv ℂ : ℂ ≃ₗ⋆[ℂ] ℂ).toLinearMap
  change ((liftedLegLinear n (reflectY a.1, a.2)) ∘ₛₗ horizontalReflectGen n) u =
    (horizontalFieldSign a.2 • (K ∘ₛₗ liftedLegLinear n a)) u
  apply LinearMap.congr_fun
  refine (Pi.basisFun ℂ _).ext fun i => ?_
  rw [Pi.basisFun_apply]
  change liftedLegEval n (reflectY a.1, a.2) (horizontalReflectGen n (Pi.single i 1)) =
    horizontalFieldSign a.2 * star (liftedLegEval n a (Pi.single i 1))
  have hs (c : ℂ) (v : Gen (pairCount n)) (b : Leg) :
      liftedLegEval n b (c • v) = c * liftedLegEval n b v :=
    (liftedLegLinear n b).map_smul c v
  by_cases hi : InPhiBlock i
  · obtain ⟨y, γ, rfl⟩ := exists_fieldIndex_of_inPhi n i hi
    rw [← majoranaVector_lift, horizontalReflectGen_majorana, hs,
      liftedLegEval_majorana n (reflectY a.1, a.2) (reflectY (liftSite y), γ),
      liftedLegEval_majorana n a (liftSite y, γ)]
    have h (x : Position) : reduceSite n (reflectY x) = reflectY (reduceSite n x) := by
      simp [reduceSite, reflectY]
    have hr : ∀ p q : Site n, reflectY p = reflectY q ↔ p = q := fun p q => by
      simp only [reflectY, Prod.mk.injEq, neg_inj]
      exact Prod.ext_iff.symm
    simp only [h, hr]
    split_ifs with he
    · rw [reflected_seam_product n _ _ he.1, he.2, star_mul, liftSeam_star, liftSeam_star]
      ring
    · simp
  · obtain ⟨y, γ, rfl⟩ := exists_internalIndex_of_not_inPhi n i hi
    rw [← internalVector_lift, horizontalReflectGen_internal, hs,
      liftedLegEval_internal n (reflectY a.1, a.2) (reflectY (liftSite y), γ),
      liftedLegEval_internal n a (liftSite y, γ)]
    simp

/-- Equation (B.1) on the actual signed exterior coordinates, in all degrees. -/
theorem liftedKernel_horizontalReflect (n : ℕ) (V : Alg (pairCount n)) {k : ℕ}
    (w : Fin k → Leg) :
    liftedKernel n (fun i => (reflectY (w i).1, (w i).2)) (horizontalReflect n V) =
      (∏ i, horizontalFieldSign (w i).2) * star (liftedKernel n w V) :=
  liftedKernel_conjugateExterior_of_legEval n (horizontalReflectGen n)
    (fun a => (reflectY a.1, a.2)) (fun a => horizontalFieldSign a.2)
    (liftedLegEval_horizontal n) V w

/-- Equation (B.1) for the ordered coefficients of (6.5)–(6.6). -/
theorem phaseStrippedKernel_horizontalReflect (n : ℕ) (V : Alg (pairCount n)) {k : ℕ}
    (w : Fin k → Leg) :
    phaseStrippedKernel n (horizontalReflect n V) (fun i => (reflectY (w i).1, (w i).2)) =
      (∏ i, horizontalFieldSign (w i).2) * star (phaseStrippedKernel n V w) := by
  simp only [phaseStrippedKernel_eq_liftedKernel_div, liftedKernel_horizontalReflect,
    fermiPhase_reflectY, star_div₀, star_prod, fermiPhase_star, mul_div_assoc]

theorem shiftedQuadraticRow_eq_liftedKernel (n : ℕ) (V : Alg (pairCount n))
    (γ : Fin 4) (r : Position) :
    shiftedQuadraticRow n V γ r =
      liftedKernel n (![(0, γ), (-r, γ)] : Fin 2 → Leg) V := by
  unfold shiftedQuadraticRow rootedQuadratic
  rw [phaseStrippedKernel_eq_liftedKernel_div]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 : fermiPhase γ (0 : Position) = 1 := by simp [fermiPhase, positionCharacter]
  rw [h0, one_mul, fermiPhase_neg_position, ← fermiPhase, mul_comm]
  exact div_mul_cancel₀ _ (show fermiPhase γ r ≠ 0 from Complex.exp_ne_zero _)

/-- Horizontal reflection conjugates the centered diagonal quadratic row. -/
theorem shiftedQuadraticRow_horizontalReflect (n : ℕ) (V : Alg (pairCount n))
    (γ : Fin 4) (r : Position) :
    shiftedQuadraticRow n (horizontalReflect n V) γ (reflectY r) =
      star (shiftedQuadraticRow n V γ r) := by
  simp only [shiftedQuadraticRow_eq_liftedKernel]
  let w : Fin 2 → Leg := ![(0, γ), (-r, γ)]
  have hw : (fun i => (reflectY (w i).1, (w i).2)) =
      (![(0, γ), (-reflectY r, γ)] : Fin 2 → Leg) := by
    funext i
    fin_cases i <;> simp [w, reflectY]
  rw [← hw, liftedKernel_horizontalReflect]
  change (∏ _ : Fin 2, horizontalFieldSign γ) * star (liftedKernel n w V) = _
  simp only [Fin.prod_univ_two, ← pow_two, horizontalFieldSign_sq, one_mul]
  rfl

theorem kinetic_moments_horizontalReflect (n : ℕ) (V : Alg (pairCount n)) (γ : Fin 4) :
    kineticA n (horizontalReflect n V) γ = -star (kineticA n V γ) ∧
      kineticB n (horizontalReflect n V) γ = star (kineticB n V γ) := by
  rw [kineticA_shifted, kineticA_shifted, kineticB_shifted, kineticB_shifted]
  constructor
  · rw [star_sum, ← Finset.sum_neg_distrib, ← sum_relative_reflectY n
      (fun r => liftWeight n r * ((r.1 : ℂ) * Complex.I) *
        shiftedQuadraticRow n (horizontalReflect n V) γ r)]
    apply Finset.sum_congr rfl
    intro r _
    rw [liftWeight_reflectY, shiftedQuadraticRow_horizontalReflect]
    simp only [reflectY, star_mul, star_intCast, liftWeight_star, Complex.star_def, Complex.conj_I]
    ring
  · rw [star_sum, ← sum_relative_reflectY n
      (fun r => liftWeight n r * ((r.2 : ℂ) * Complex.I) *
        shiftedQuadraticRow n (horizontalReflect n V) γ r)]
    apply Finset.sum_congr rfl
    intro r _
    rw [liftWeight_reflectY, shiftedQuadraticRow_horizontalReflect]
    simp only [reflectY, Int.cast_neg, star_mul, star_intCast, liftWeight_star,
      Complex.star_def, Complex.conj_I]
    ring

theorem ratio_horizontalReflect (n : ℕ) (V : Alg (pairCount n)) :
    ratio n (horizontalReflect n V) = star (ratio n V) := by
  rw [ratio, ratio, (kinetic_moments_horizontalReflect n V 0).1, star_mul, star_neg,
    Complex.star_def, Complex.conj_I, neg_neg]
  ring

theorem ell_star_of_horizontalReflect (n : ℕ) (V : Alg (pairCount n))
    (hV : horizontalReflect n V = V) :
    star (ell n V) = ell n V := by
  apply ell_star_of_reflected_terms
  intro x y z σ
  let w := localizedQuarticWord x y z σ
  have hw : (fun i => (reflectY (w i).1, (w i).2)) =
      localizedQuarticWord (reflectY x) (reflectY y) (reflectY z) σ := by
    funext i
    fin_cases i <;> simp [w, localizedQuarticWord, reflectY]
  have hs : (∏ i, horizontalFieldSign (w i).2) = 1 := by
    change (∏ i, horizontalFieldSign (σ i)) = 1
    rw [Fintype.prod_equiv σ _ _ (fun i => rfl)]
    norm_num [Fin.prod_univ_four, horizontalFieldSign]
  have he := phaseStrippedKernel_horizontalReflect n V w
  rw [hV, hw, hs, one_mul] at he
  unfold quarticPermutationTerm
  change star (((Equiv.Perm.sign σ : ℤ) : ℂ) * phaseStrippedKernel n V w *
    ∏ i, fermiPhase (w i).2 (w i).1) = _
  simp only [star_mul, star_intCast, star_prod, fermiPhase_star]
  rw [← he, ← hw]
  simp only [fermiPhase_reflectY]
  ring

end TiltedIsing.Impl.Reference.GMT17Native
