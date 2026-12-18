-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsCentralSector
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformWitness
import Mathlib.Tactic

/-! # The bare-symbol part of the fixed-zero dispersion estimate -/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Transfer

private theorem normalizedWeightRatios_max (w : LiquidHoneycombWeights) :
    max (w.a / w.c) (max (w.b / w.c) 1) = 1 / w.c := by
  have hc : w.c / w.c = 1 := div_self w.c_pos.ne'
  nth_rw 1 [← hc]
  rw [max_div_div_right w.c_pos.le, max_div_div_right w.c_pos.le, w.max_eq_one]

private theorem fixedZeroWeightRatios_bound (w : LiquidHoneycombWeights) (ρ : OpenDensitySimplex)
    (i : Fin 3) :
    |coefficientRgLiquidEdgeWeight w i / w.c -
      coefficientRgLiquidEdgeWeight (coefficientRgOrientedFreeWeights ρ) i /
        (coefficientRgOrientedFreeWeights ρ).c| ≤
      coefficientRgLiquidWeightRatioDistance w ρ := by
  let u := coefficientRgOrientedFreeWeights ρ
  let g (v : LiquidHoneycombWeights) (j : Fin 3) :=
    coefficientRgLiquidEdgeWeight v j / coefficientRgLiquidEdgeWeight v 0 -
      freeWeights ρ j / freeWeights ρ 0
  have hu : |g u i| ≤ coefficientRgLiquidWeightRatioDistance u ρ :=
    PiLp.norm_apply_le (WithLp.toLp 2 (g u)) i
  rw [(coefficientRgOrientedFreeWeights_consistent ρ).1, abs_nonpos_iff] at hu
  have hw : |g w i| ≤ coefficientRgLiquidWeightRatioDistance w ρ :=
    PiLp.norm_apply_le (WithLp.toLp 2 (g w)) i
  change |coefficientRgLiquidEdgeWeight w i / w.c - freeWeights ρ i / freeWeights ρ 0| ≤ _ at hw
  change coefficientRgLiquidEdgeWeight u i / u.c - freeWeights ρ i / freeWeights ρ 0 = 0 at hu
  rw [sub_eq_zero.mp hu]
  exact hw

private theorem fixedZeroWeightNormalized_bound (w : LiquidHoneycombWeights)
    (ρ : OpenDensitySimplex) :
    let u := coefficientRgOrientedFreeWeights ρ
    let R := coefficientRgLiquidWeightRatioDistance w ρ
    |w.a - u.a| ≤ 2 * R ∧ |w.b - u.b| ≤ 2 * R ∧ |w.c - u.c| ≤ R := by
  intro u R
  have ha : |w.a / w.c - u.a / u.c| ≤ R := fixedZeroWeightRatios_bound w ρ 2
  have hb : |w.b / w.c - u.b / u.c| ≤ R := fixedZeroWeightRatios_bound w ρ 1
  have hR : 0 ≤ R := (abs_nonneg _).trans ha
  have hmax {a b c d : ℝ} (h₁ : |a - c| ≤ R) (h₂ : |b - d| ≤ R) :
      |max a b - max c d| ≤ R := by
    rcases abs_le.mp h₁ with ⟨hl₁, hu₁⟩
    rcases abs_le.mp h₂ with ⟨hl₂, hu₂⟩
    apply abs_le.mpr
    constructor
    · have h := max_le
        (show c ≤ max a b + R from by linarith [le_max_left a b])
        (show d ≤ max a b + R from by linarith [le_max_right a b])
      linarith
    · have h := max_le
        (show a ≤ max c d + R from by linarith [le_max_left c d])
        (show b ≤ max c d + R from by linarith [le_max_right c d])
      linarith
  have hInv := hmax ha (hmax hb (show |(1 : ℝ) - 1| ≤ R by simpa using hR))
  rw [normalizedWeightRatios_max, normalizedWeightRatios_max] at hInv
  have hwc : w.c ≤ 1 := w.max_eq_one ▸ (le_max_right w.b w.c).trans (le_max_right _ _)
  have huc : u.c ≤ 1 := u.max_eq_one ▸ (le_max_right u.b u.c).trans (le_max_right _ _)
  have hua : u.a ≤ 1 := u.max_eq_one ▸ le_max_left _ _
  have hub : u.b ≤ 1 := u.max_eq_one ▸ (le_max_left u.b u.c).trans (le_max_right _ _)
  have hcomp (x y : ℝ) (hy : 0 ≤ y) (hy₁ : y ≤ 1)
      (h : |x / w.c - y / u.c| ≤ R) :
      |x - y| ≤ 2 * R := by
    have he : x - y = w.c * (x / w.c - y / u.c + y * (1 / u.c - 1 / w.c)) := by
      field_simp [w.c_pos.ne', u.c_pos.ne']
      ring
    rw [he, abs_mul, abs_of_pos w.c_pos]
    calc
      _ ≤ w.c * (|x / w.c - y / u.c| + |y * (1 / u.c - 1 / w.c)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) w.c_pos.le
      _ ≤ 1 * (R + 1 * R) := by
        rw [abs_mul, abs_of_nonneg hy, abs_sub_comm (1 / u.c) (1 / w.c)]
        gcongr
      _ = 2 * R := by ring
  refine ⟨hcomp w.a u.a u.a_pos.le hua ha, hcomp w.b u.b u.b_pos.le hub hb, ?_⟩
  have he : w.c - u.c = (w.c * u.c) * (1 / u.c - 1 / w.c) := by
    field_simp [w.c_pos.ne', u.c_pos.ne']
  rw [he, abs_mul, abs_of_pos (mul_pos w.c_pos u.c_pos), abs_sub_comm (1 / u.c) (1 / w.c)]
  calc
    _ ≤ (1 * 1) * R :=
      mul_le_mul (mul_le_mul hwc huc u.c_pos.le zero_le_one) hInv (abs_nonneg _) (by norm_num)
    _ = R := by ring

private theorem fixedZeroBare_phase_jets (L : (ℝ × ℝ) →L[ℝ] ℝ)
    (hL : ‖L‖ ≤ 1) :
    ∀ (n : ℕ) (q : ℝ × ℝ),
      ‖iteratedFDeriv ℝ n (fun k => Complex.exp (Complex.I * (L k : ℂ))) q‖ ≤ 1 := by
  let A : (ℝ × ℝ) →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM.comp L
  have hA : ‖A‖ ≤ 1 := by
    apply A.opNorm_le_bound zero_le_one
    intro k
    simpa [A, mul_comm Complex.I, one_mul] using L.le_of_opNorm_le hL k
  have hre (k : ℝ × ℝ) : (A k).re = 0 := by simp [A]
  intro n q
  change ‖iteratedFDeriv ℝ n (fun k => Complex.exp (A k)) q‖ ≤ 1
  exact (firstIntegration_phase_iteratedFDeriv_bound A hre n q).trans
    (pow_le_one₀ (norm_nonneg _) hA)

/-- On the max-normalized liquid weights, each momentum derivative of
 the bare-symbol displacement is bounded by five times the physical
 weight-ratio displacement. In particular this controls the bare term
 through order three in fixed-zero tuning (eq. (5.52) [`eq:fixed-zero-tuning`]). -/
theorem coefficientRgFixedZeroBareDeviation_le
    (ρ : OpenDensitySimplex) (w : LiquidHoneycombWeights) (n : ℕ) (q : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n
      (fun k => kasteleynSymbol w k - kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k) q‖ ≤
      5 * coefficientRgLiquidWeightRatioDistance w ρ := by
  let u := coefficientRgOrientedFreeWeights ρ
  let R := coefficientRgLiquidWeightRatioDistance w ρ
  let E₁ (k : ℝ × ℝ) := Complex.exp (Complex.I * (k.1 : ℂ))
  let E₂ (k : ℝ × ℝ) := Complex.exp (Complex.I * (k.2 : ℂ))
  let B₀ (_ : ℝ × ℝ) : ℂ := ((w.a - u.a : ℝ) : ℂ)
  let B₁ (k : ℝ × ℝ) : ℂ := ((w.b - u.b : ℝ) : ℂ) • E₁ k
  let B₂ (k : ℝ × ℝ) : ℂ := ((w.c - u.c : ℝ) : ℂ) • E₂ k
  obtain ⟨ha, hb, hc⟩ := fixedZeroWeightNormalized_bound w ρ
  have hR : 0 ≤ R := (abs_nonneg _).trans hc
  have hExp : ContDiff ℝ (n : ℕ) Complex.exp :=
    (Complex.contDiff_exp : ContDiff ℂ (n : ℕ) Complex.exp).restrict_scalars ℝ
  have hPhase₁ : ContDiff ℝ (n : ℕ) (fun k : ℝ × ℝ => Complex.I * (k.1 : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)
  have hPhase₂ : ContDiff ℝ (n : ℕ) (fun k : ℝ × ℝ => Complex.I * (k.2 : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  have hE₁ : ContDiff ℝ (n : ℕ) E₁ := hExp.comp hPhase₁
  have hE₂ : ContDiff ℝ (n : ℕ) E₂ := hExp.comp hPhase₂
  have hB₁ : ContDiff ℝ (n : ℕ) B₁ := hE₁.const_smul ((w.b - u.b : ℝ) : ℂ)
  have hB₂ : ContDiff ℝ (n : ℕ) B₂ := hE₂.const_smul ((w.c - u.c : ℝ) : ℂ)
  have h₀ : ‖iteratedFDeriv ℝ n B₀ q‖ ≤ 2 * R := by
    cases n with
    | zero => simpa only [norm_iteratedFDeriv_zero, B₀, Complex.norm_real,
        Real.norm_eq_abs] using ha
    | succ n => simpa [B₀, iteratedFDeriv_succ_const] using mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hR
  have h₁ : ‖iteratedFDeriv ℝ n B₁ q‖ ≤ 2 * R := by
    change ‖iteratedFDeriv ℝ n (fun k => ((w.b - u.b : ℝ) : ℂ) • E₁ k) q‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' hE₁.contDiffAt, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hE := fixedZeroBare_phase_jets (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) n q
    calc
      _ ≤ (2 * R) * 1 := mul_le_mul hb hE (norm_nonneg _) (by positivity)
      _ = 2 * R := mul_one _
  have h₂ : ‖iteratedFDeriv ℝ n B₂ q‖ ≤ R := by
    change ‖iteratedFDeriv ℝ n (fun k => ((w.c - u.c : ℝ) : ℂ) • E₂ k) q‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' hE₂.contDiffAt, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hE := fixedZeroBare_phase_jets (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) n q
    calc
      _ ≤ R * 1 := mul_le_mul hc hE (norm_nonneg _) hR
      _ = R := mul_one _
  have he : (fun k => kasteleynSymbol w k - kasteleynSymbol u k) = B₀ + (B₁ + B₂) := by
    funext k
    simp [kasteleynSymbol, B₀, B₁, B₂, E₁, E₂]
    ring
  change ‖iteratedFDeriv ℝ n (fun k => kasteleynSymbol w k - kasteleynSymbol u k) q‖ ≤ _
  have hB₀ : ContDiff ℝ (n : ℕ) B₀ := contDiff_const
  rw [he, iteratedFDeriv_add_apply (f := B₀) (g := B₁ + B₂) (x := q)
    hB₀.contDiffAt (hB₁.add hB₂).contDiffAt,
    iteratedFDeriv_add_apply (f := B₁) (g := B₂) (x := q) hB₁.contDiffAt hB₂.contDiffAt]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n B₀ q‖ +
        (‖iteratedFDeriv ℝ n B₁ q‖ + ‖iteratedFDeriv ℝ n B₂ q‖) :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ 2 * R + (2 * R + R) := add_le_add h₀ (add_le_add h₁ h₂)
    _ = 5 * R := by ring

end TiltedIsing.Impl.RG
