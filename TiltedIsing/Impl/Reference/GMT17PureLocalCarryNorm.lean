-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalDerivativeExponent
public import TiltedIsing.Impl.RG.ShortMemoryExponents
import TiltedIsing.Impl.RG.JetKernelCarry

/-!
# Dimensionless norm of a site carry with derivative labels

For a fixed root, sum the weighted absolute coefficients of words containing
that root. A degree-`n` word of total derivative order `m` carries
`s^(n/2-2) s^m`. Shrinking the spatial weight at scale `s/2` cannot
increase the norm. A subcritical field ratio retains the constant-one
engineering gain when the quadratic, quartic, and higher-degree sectors
have respectively at least two, one, and zero derivatives. The scalar
estimate comes from the RG carry. This is a norm helper for,
the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.22 [`lem:reference-history-derivatives`], and GMT20 §6.4.1 (arXiv:1904.07526).
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

variable {d : ℕ}

/-- Rooted absolute activity of a derivative-labelled site polynomial.
The spatial and valence weights are held in `w`; each derivative costs
one additional power of the current momentum scale. -/
noncomputable def rootedJetActivity (s : ℝ) (order : Fin (2 * d) → ℕ)
    (w : Finset (Fin (2 * d)) → ℝ≥0∞) (Y : Algebra d) (g : Fin (2 * d)) : ℝ≥0∞ :=
  ∑ S ∈ Finset.univ.filter (fun S => g ∈ S),
    ENNReal.ofReal (‖(monomialBasis d).repr Y S‖ *
      (s ^ ((S.card : ℝ) / 2 - 2) * s ^ (∑ x ∈ S, order x))) * w S

private theorem repr_siteRescaleEven (c : ℂ) (Y : Algebra d) (S : Finset (Fin (2 * d))) :
    (monomialBasis d).repr (siteRescaleEven c Y) S =
      c ^ (S.card / 2) * (monomialBasis d).repr Y S := by
  have h : ((monomialBasis d).coord S).comp (siteRescaleEven c) =
      (c ^ (S.card / 2)) • (monomialBasis d).coord S := by
    refine (monomialBasis d).ext fun T => ?_
    simp only [LinearMap.comp_apply, siteRescaleEven, Module.Basis.constr_basis,
      LinearMap.smul_apply, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      smul_eq_mul, Finsupp.single_apply]
    split_ifs with hT
    · subst hT
      rfl
    · simp
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
    using LinearMap.congr_fun h Y

/-- The normalized carry contracts uniformly under one dyadic scale change.
The support condition concerns the actual coefficients of the chosen
representative. It is the sector condition that Taylor trimming must produce. -/
theorem rootedJetActivity_carry_le_of_support {s : ℝ} (hs : 0 < s)
    (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) (order : Fin (2 * d) → ℕ)
    (w w' : Finset (Fin (2 * d)) → ℝ≥0∞) (hw : ∀ S, w' S ≤ w S)
    (Y : Algebra d)
    (hY : ∀ S, (monomialBasis d).repr Y S ≠ 0 →
      Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤ ∑ x ∈ S, order x)
    (g : Fin (2 * d)) :
    rootedJetActivity (s / 2) order w' (siteRescaleEven ζ⁻¹ Y) g ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * rootedJetActivity s order w Y g := by
  unfold rootedJetActivity
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [repr_siteRescaleEven, norm_mul]
  by_cases hS : (monomialBasis d).repr Y S = 0
  · simp [hS]
  · obtain ⟨he, htwo, hm⟩ := hY S hS
    let b := (monomialBasis d).repr Y S
    let m := ∑ x ∈ S, order x
    have hdim := jetCarry_dimensional_factor ζ hζ s hs S.card m he htwo hm
    have hdim' := mul_le_mul_of_nonneg_right
      (hdim.trans (mul_le_mul_of_nonneg_right jetCarry_reserve_le_rpow
        (Real.rpow_nonneg hs.le _))) (show 0 ≤ ‖b‖ * s ^ m by positivity)
    have hcoef :
        ‖ζ⁻¹ ^ (S.card / 2)‖ * ‖b‖ *
            ((s / 2) ^ ((S.card : ℝ) / 2 - 2) * (s / 2) ^ m) ≤
          (2 : ℝ) ^ (-(15 / 16 : ℝ)) *
            (‖b‖ * (s ^ ((S.card : ℝ) / 2 - 2) * s ^ m)) := by
      rw [show s / 2 = (1 / 2 : ℝ) * s by ring, mul_pow] at ⊢
      have heq : ((1 / 2 : ℝ) * s) ^ ((S.card : ℝ) / 2 - 2) =
          (s / 2) ^ ((S.card : ℝ) / 2 - 2) := by rw [show (1 / 2 : ℝ) * s = s / 2 by ring]
      rw [heq]
      convert hdim' using 1 <;> ring
    have hfactor : 0 ≤ (2 : ℝ) ^ (-(15 / 16 : ℝ)) := by positivity
    simpa only [b, m, mul_assoc, ENNReal.ofReal_mul hfactor] using
      mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) (hw S)

/-- A fixed polynomial position weight cannot supply an extra first
Taylor moment from halving the scale. This rules out absorbing the
displacement cost by the dyadic change in that weight alone. -/
theorem not_polynomialWeight_pays_taylorMoment (p : ℕ) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℝ, 0 ≤ D →
      D * (1 + D) ^ p ≤ C * (1 + 2 * D) ^ p := by
  rintro ⟨C, hC, h⟩
  let D := C * (2 : ℝ) ^ p + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hpow : (1 + 2 * D) ^ p ≤ (2 : ℝ) ^ p * (1 + D) ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hp : D * (1 + D) ^ p ≤ (C * (2 : ℝ) ^ p) * (1 + D) ^ p := by
    calc
      _ ≤ C * (1 + 2 * D) ^ p := h D hD
      _ ≤ C * ((2 : ℝ) ^ p * (1 + D) ^ p) := mul_le_mul_of_nonneg_left hpow hC
      _ = _ := by rw [mul_assoc]
  have hcancel := le_of_mul_le_mul_right hp (by positivity : 0 < (1 + D) ^ p)
  dsimp [D] at hcancel
  linarith

end TiltedIsing.Impl.Reference.SiteCluster
