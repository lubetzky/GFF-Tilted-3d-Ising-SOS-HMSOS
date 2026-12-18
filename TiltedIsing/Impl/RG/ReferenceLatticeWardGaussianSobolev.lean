-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardGeneratingPolynomial
public import TiltedIsing.Impl.RG.ReferenceLatticeChiralDeterminant
import TiltedIsing.Impl.RG.ReferenceLatticeChiralBandTrace
import TiltedIsing.Impl.RG.ReferenceLatticeGaussianSample
import TiltedIsing.Impl.RG.ReferenceLatticeShellDifference
import Mathlib.Tactic

/-! # Sobolev cost of the oriented auxiliary field -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The squared (H^2) weight of a periodic Fourier label. -/
@[expose] noncomputable def referenceLatticeWardSobolevWeight
    (B : Matrix (Fin 2) (Fin 2) ℝ) (p : ℤ × ℤ) : ℝ :=
  (1 + momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2) ^ 2

/-- The Sobolev weight is even in the Fourier label. -/
theorem referenceLatticeWardSobolevWeight_neg (B : Matrix (Fin 2) (Fin 2) ℝ) (p : ℤ × ℤ) :
    referenceLatticeWardSobolevWeight B (-p) = referenceLatticeWardSobolevWeight B p := by
  have hp : referenceLatticePeriodicMomentum B (-p) = -referenceLatticePeriodicMomentum B p := by
    ext <;> simp [referenceLatticePeriodicMomentum, referenceLatticeMatrixApply] <;> ring
  rw [referenceLatticeWardSobolevWeight, hp, referenceLatticeWardSobolevWeight]
  simp [momentumNorm]

private noncomputable def referenceLatticeWardChiralDifferenceEnumeration
    (D : ReferenceLatticeCarrierDatum) (ω : Bool) :
    Fin (Fintype.card (ReferenceLatticeWardDifference D)) ≃ ReferenceLatticeWardDifference D :=
  (referenceLatticeWardDifferenceEnumeration D).trans
    (if ω then Equiv.refl _ else
      { toFun := fun p => ⟨-p.val, referenceLatticeCarrierDifferenceSet_neg_mem D p.property⟩
        invFun := fun p => ⟨-p.val, referenceLatticeCarrierDifferenceSet_neg_mem D p.property⟩
        left_inv := fun p => Subtype.ext (neg_neg p.val)
        right_inv := fun p => Subtype.ext (neg_neg p.val) })

private theorem referenceLatticeWardChiralDifferenceEnumeration_apply
    (D : ReferenceLatticeCarrierDatum) (ω : Bool)
    (i : Fin (Fintype.card (ReferenceLatticeWardDifference D))) :
    (referenceLatticeWardChiralDifferenceEnumeration D ω i).val =
      if ω then (referenceLatticeWardDifferenceEnumeration D i).val
      else -(referenceLatticeWardDifferenceEnumeration D i).val := by
  cases ω <;> rfl

/-- Each retained label sees exactly one auxiliary coefficient, with reflection for the minus
chirality. The two components have equal real scaling. -/
theorem referenceLatticeWardAuxiliaryCoefficient_enum (D : ReferenceLatticeCarrierDatum)
    (V : ℝ) (s : (ℤ × ℤ) → ℝ) (x : ReferenceLatticeWardGaussianCoordinate D → ℝ)
    (ω : Bool) (i : Fin (Fintype.card (ReferenceLatticeWardDifference D))) :
    let p := (referenceLatticeWardDifferenceEnumeration D i).val
    referenceLatticeWardAuxiliaryCoefficient D V s x ω (if ω then p else -p) =
      (referenceLatticeWardAuxiliaryScale V s p : ℂ) *
        ((x (.inl i) : ℂ) + (if ω then Complex.I else -Complex.I) * (x (.inr i) : ℂ)) := by
  intro p
  unfold referenceLatticeWardAuxiliaryCoefficient
  rw [Finset.sum_eq_single i]
  · simp [p]
  · intro j hj hji
    have hne : (referenceLatticeWardChiralDifferenceEnumeration D ω j).val ≠
        (referenceLatticeWardChiralDifferenceEnumeration D ω i).val :=
      fun h => hji ((referenceLatticeWardChiralDifferenceEnumeration D ω).injective (Subtype.ext h))
    rw [referenceLatticeWardChiralDifferenceEnumeration_apply,
      referenceLatticeWardChiralDifferenceEnumeration_apply] at hne
    exact ite_eq_right hne
  · simp

/-- The squared modulus of the two scaled real components gives the variance in integral Fourier
normalization. The same formula holds in either chirality. -/
theorem referenceLatticeWardAuxiliaryCoefficient_enum_norm_sq
    (D : ReferenceLatticeCarrierDatum) (V : ℝ) (hV : 0 ≤ V)
    (s : (ℤ × ℤ) → ℝ) (hs : ∀ p, 0 ≤ s p) (x : ReferenceLatticeWardGaussianCoordinate D → ℝ)
    (ω : Bool) (i : Fin (Fintype.card (ReferenceLatticeWardDifference D))) :
    let p := (referenceLatticeWardDifferenceEnumeration D i).val
    ‖referenceLatticeWardAuxiliaryCoefficient D V s x ω (if ω then p else -p)‖ ^ 2 =
      (V * s p / 2) * (x (.inl i) ^ 2 + x (.inr i) ^ 2) := by
  intro p
  rw [referenceLatticeWardAuxiliaryCoefficient_enum, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, referenceLatticeWardAuxiliaryScale,
    Real.sq_sqrt (div_nonneg (mul_nonneg hV (hs _)) (by norm_num)), Complex.sq_norm]
  congr 1
  cases ω <;> simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]

/-- The unnormalized spatial Sobolev cost of the auxiliary field. Dividing integral Fourier
coefficients by area cancels the area factor in their variance. The two chiral costs agree. -/
theorem referenceLatticeWardAuxiliary_sobolevCost_eq
    (D : ReferenceLatticeCarrierDatum) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (V : ℝ) (hV : 0 < V) (s : (ℤ × ℤ) → ℝ) (hs : ∀ p, 0 ≤ s p)
    (x : ReferenceLatticeWardGaussianCoordinate D → ℝ) (ω : Bool) :
    (∑ p ∈ referenceLatticeCarrierDifferenceSet D, referenceLatticeWardSobolevWeight B p *
        ‖referenceLatticeWardAuxiliaryCoefficient D V s x ω p‖ ^ 2) / V =
      ∑ i : Fin (Fintype.card (ReferenceLatticeWardDifference D)),
        let p := (referenceLatticeWardDifferenceEnumeration D i).val
        referenceLatticeWardSobolevWeight B p * s p / 2 *
          (x (.inl i) ^ 2 + x (.inr i) ^ 2) := by
  let f := fun p => referenceLatticeWardSobolevWeight B p *
    ‖referenceLatticeWardAuxiliaryCoefficient D V s x ω p‖ ^ 2
  change (∑ p ∈ referenceLatticeCarrierDifferenceSet D, f p) / V = _
  rw [Finset.sum_subtype (p := (· ∈ referenceLatticeCarrierDifferenceSet D))
    (F := inferInstanceAs (Fintype (ReferenceLatticeWardDifference D)))
    (referenceLatticeCarrierDifferenceSet D) (fun _ => Iff.rfl) f]
  rw [← (referenceLatticeWardChiralDifferenceEnumeration D ω).sum_comp
    (fun p => f p.val), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [f]
  rw [referenceLatticeWardChiralDifferenceEnumeration_apply,
    referenceLatticeWardAuxiliaryCoefficient_enum_norm_sq D V hV.le s hs]
  simp only [apply_ite (referenceLatticeWardSobolevWeight B),
    referenceLatticeWardSobolevWeight_neg, ite_self]
  field_simp

/-- The (H^2) weight times the covariance has a bounded Gaussian envelope in physical
momentum. Its prefactor depends on the physical shift alone. -/
theorem referenceLatticeWardGaussianSobolevWeight_le
    (B : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ × ℝ) (p : ℤ × ℤ) :
    referenceLatticeWardSobolevWeight B p *
        referenceLatticeWardGaussianWeight a (referenceLatticePeriodicMomentum B p) ≤
      (1024 * Real.exp (2 * (a.1 ^ 2 + a.2 ^ 2))) *
        Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 16) := by
  let q := referenceLatticePeriodicMomentum B p
  let r := momentumNorm q ^ 2
  have hr : r = q.1 ^ 2 + q.2 ^ 2 := by
    exact Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := sq_nonneg _
  have hs :
      -(a.1 * q.1 + a.2 * q.2) - (q.1 ^ 2 + q.2 ^ 2) / 4 ≤
        2 * (a.1 ^ 2 + a.2 ^ 2) - r / 8 := by
    rw [hr]
    nlinarith [sq_nonneg (q.1 + 4 * a.1), sq_nonneg (q.2 + 4 * a.2)]
  have hp : 1 + r ≤ 32 * Real.exp (r / 32) := by
    linarith [Real.add_one_le_exp (r / 32)]
  have hp2 : (1 + r) ^ 2 ≤ (32 * Real.exp (r / 32)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hp 2
  change (1 + r) ^ 2 * Real.exp (-(a.1 * q.1 + a.2 * q.2) -
    (q.1 ^ 2 + q.2 ^ 2) / 4) ≤ _
  calc
    _ ≤ (32 * Real.exp (r / 32)) ^ 2 * Real.exp (2 * (a.1 ^ 2 + a.2 ^ 2) - r / 8) :=
      mul_le_mul hp2 (Real.exp_le_exp.mpr hs) (Real.exp_pos _).le (sq_nonneg _)
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add,
        mul_assoc, ← Real.exp_add]
      congr 2 <;> ring

/-- At fixed invertible periods the full-grid Sobolev covariance trace is summable.
The corresponding coordinatewise bound is common over all period matrices. -/
theorem referenceLatticeWardGaussianSobolevWeight_summable
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (a : ℝ × ℝ) :
    Summable (fun p => referenceLatticeWardSobolevWeight B p *
      referenceLatticeWardGaussianWeight a (referenceLatticePeriodicMomentum B p)) := by
  have h₂ : ((2 : ℝ) • B).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hB
  have hs := (referenceLatticeGaussianSample_summable ((2 : ℝ) • B) h₂).mul_left
    (1024 * Real.exp (2 * (a.1 ^ 2 + a.2 ^ 2)))
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (fun p => (referenceLatticeWardGaussianSobolevWeight_le B a p).trans_eq ?_) hs
  rw [referenceLatticeGaussianSample, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), referenceLatticePeriodicMomentum_dilate B hB 2 (by norm_num)]
  congr 2
  change -(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 16 =
    -(momentumNorm ((2 : ℝ)⁻¹ * (referenceLatticePeriodicMomentum B p).1,
        (2 : ℝ)⁻¹ * (referenceLatticePeriodicMomentum B p).2)) ^ 2 / 4
  rw [momentumNorm_scale _ _ (by norm_num)]
  ring

end TiltedIsing.Impl.RG
