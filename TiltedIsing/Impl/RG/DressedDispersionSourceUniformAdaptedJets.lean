-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceUniformGlobalGevrey
public import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedFixedSpatial
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffRemainder

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Family-uniform adapted denominator jets

The common Gevrey bounds of the physical dressed family and the common adapted chart bounds
give one set of normalized-denominator jets for every parameter and shell. The local lower bound
uses the source family's common simple-zero estimate (Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff Topology

/-- A common radius containing the adapted elliptic annuli, obtained from the source's uniform
inverse-chart estimate. -/
noncomputable def DressedDispersionSourceFamilySmall.adaptedAnnulusRadius
    (F : DressedDispersionSourceFamilySmall) : ℝ :=
  2 * max (2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹) 1

theorem DressedDispersionSourceFamilySmall.adaptedAnnulusRadius_pos
    (F : DressedDispersionSourceFamilySmall) : 0 < F.adaptedAnnulusRadius := by
  dsimp [DressedDispersionSourceFamilySmall.adaptedAnnulusRadius]
  positivity

theorem DressedDispersionSourceFamilySmall.adaptedNormalizedRescaledDispersion_uniform_jets
    (F : DressedDispersionSourceFamilySmall) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j flavor q,
        ‖q‖ ≤ F.adaptedAnnulusRadius → ∀ n : ℕ,
          ‖iteratedFDeriv ℝ n
            (adaptedNormalizedRescaledDispersion (F.adaptedShellData y) j flavor) q‖ ≤
              C * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  obtain ⟨Cg, Bg, hCg, hBg, hsm, hbound⟩ :=
    F.physicalDressedDispersion_uniformGevreyTwo
  let S : ℝ := max F.adaptedShellScale.1 1
  have hS : 1 ≤ S := le_max_right _ _
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  let Q := F.adaptedAnnulusRadius
  have hQ : 0 < Q := F.adaptedAnnulusRadius_pos
  refine ⟨Cg + Cg * Bg * Q, Bg * S, by positivity,
    mul_pos hBg hSpos, ?_⟩
  intro y j flavor q hq n
  let D := F.adaptedShellData y
  let s := infraredScale D.shell j
  let f : ℝ × ℝ → ℂ := D.shell.D
  let H : ℝ × ℝ → ℂ := fun z => f (D.shell.p flavor + s • z)
  have hs : 0 < s := by
    dsimp [s, infraredScale]
    exact div_pos D.shell.dStar.property (by positivity)
  have hsScale : s ≤ S := by
    have hle : s ≤ F.adaptedShellScale.1 := by
      exact (infraredScale_le_dStar D.shell j).trans_eq (by rfl)
    exact hle.trans (le_max_left _ _)
  have hD : f = physicalDressedDispersion (dressedDispersionSourceFamilySetup F.toSourceFamily y) := by
    dsimp [f, D]
    change (F.sourceShellData y).D = _
    exact F.sourceShellData_D_eq y
  have hf : ContDiff ℝ ∞ f := by
    rw [hD]
    exact hsm y
  have hboundF (m : ℕ) (z : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ m f z‖ ≤ Cg * Bg ^ m * (Nat.factorial m : ℝ) ^ 2 := by
    rw [hD]
    exact hbound y m z
  have hH : ContDiff ℝ ∞ H := hf.comp (contDiff_const.add (contDiff_id.const_smul s))
  have heq : adaptedNormalizedRescaledDispersion D j flavor = fun z =>
      (s : ℂ)⁻¹ • H z := by
    funext z
    simp [adaptedNormalizedRescaledDispersion, localDispersion, H, f, s,
      smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [heq, iteratedFDeriv_const_smul_apply'
    (hH.contDiffAt.of_le (by simp)), norm_smul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  cases n with
  | zero =>
    simp only [norm_iteratedFDeriv_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, one_pow, mul_one]
    have hder : ∀ z, ‖fderiv ℝ f z‖ ≤ Cg * Bg := by
      intro z
      simpa [norm_iteratedFDeriv_one] using hboundF 1 z
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := Set.univ) (fun z _ => hf.differentiable (by simp) z)
      (fun z _ => hder z) convex_univ
      (Set.mem_univ (D.shell.p flavor))
      (Set.mem_univ (D.shell.p flavor + s • q))
    have hpzero : f (D.shell.p flavor) = 0 := D.shell.zero flavor
    rw [hpzero, sub_zero, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs] at hlip
    have hHbound : ‖H q‖ ≤ (Cg * Bg) * s * Q := by
      dsimp [H]
      calc
        _ ≤ Cg * Bg * (s * ‖q‖) := hlip
        _ ≤ Cg * Bg * (s * Q) := by gcongr
        _ = _ := by ring
    have h := mul_le_mul_of_nonneg_left hHbound (inv_nonneg.mpr hs.le)
    have hcancel : s⁻¹ * ((Cg * Bg) * s * Q) = Cg * Bg * Q := by
      field_simp
    rw [hcancel] at h
    change s⁻¹ * ‖H q‖ ≤ Cg + Cg * Bg * Q
    linarith
  | succ n =>
    have hdil := infrared_iteratedFDeriv_translate_scale_bound hf
      (D.shell.p flavor) s hs (n + 1) q
    have hraw : ‖iteratedFDeriv ℝ (n + 1) H q‖ ≤
        (Cg * Bg ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) ^ 2) * s ^ (n + 1) :=
      hdil.trans (mul_le_mul_of_nonneg_right (hboundF (n + 1)
        (D.shell.p flavor + s • q)) (by positivity))
    have hpow : s ^ n ≤ S ^ (n + 1) :=
      (pow_le_pow_left₀ hs.le hsScale n).trans (pow_le_pow_right₀ hS (by omega))
    calc
      _ ≤ s⁻¹ * ((Cg * Bg ^ (n + 1) *
          (Nat.factorial (n + 1) : ℝ) ^ 2) * s ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hs.le)
      _ = Cg * Bg ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) ^ 2 * s ^ n := by
        rw [pow_succ]
        field_simp
        ring
      _ ≤ Cg * Bg ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) ^ 2 * S ^ (n + 1) := by
        gcongr
      _ ≤ (Cg + Cg * Bg * Q) * (Bg * S) ^ (n + 1) *
          (Nat.factorial (n + 1) : ℝ) ^ 2 := by
        rw [mul_pow]
        have hC : Cg ≤ Cg + Cg * Bg * Q :=
          le_add_of_nonneg_right (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hC
          (show 0 ≤ Bg ^ (n + 1) * S ^ (n + 1) *
            (Nat.factorial (n + 1) : ℝ) ^ 2 by positivity)]

/-- The normalized nonlinear denominator has one lower bound on all adapted annuli in the
parameter family. This uses the source family's common local lower bound and the uniform chart
operator bound. -/
theorem DressedDispersionSourceFamilySmall.adaptedNormalizedRescaledDispersion_uniform_lower
    (F : DressedDispersionSourceFamilySmall) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j flavor q,
        1 / 2 ≤ momentumNorm ((F.adaptedShellData y).A q) →
        momentumNorm ((F.adaptedShellData y).A q) ≤ 2 →
          δ ≤ ‖adaptedNormalizedRescaledDispersion (F.adaptedShellData y) j flavor q‖ := by
  let M := (dressedSourceChartControl F.source).matrixBound
  let c := F.sourceShellFamilyData.localConstant
  let δ := c / (8 * M)
  have hM : 0 < M := (dressedSourceChartControl F.source).matrixBound_pos
  have hc : 0 < c := F.sourceShellFamilyData.localConstant_pos
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro y j flavor q hlow hupp
  let D := F.adaptedShellData y
  let s := infraredScale D.shell j
  have hs : 0 < s := by
    dsimp [s, infraredScale]
    exact div_pos D.shell.dStar.property (by positivity)
  have hsle : s ≤ F.adaptedShellScale.1 := by
    exact (infraredScale_le_dStar D.shell j).trans_eq (by rfl)
  have hAop : ‖D.A.toContinuousLinearMap‖ ≤ 2 * M := by
    simpa [D, DressedDispersionSourceFamilySmall.adaptedShellData] using
      F.adaptedCoordinateEquiv_norm_le y
  have hAq : momentumNorm (D.A q) ≤ 4 * M * momentumNorm q := by
    have hsqrt : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
    calc
      momentumNorm (D.A q) ≤ Real.sqrt 2 * ‖D.A q‖ :=
        momentumNorm_le_sqrt_two_mul_productNorm (D.A q)
      _ ≤ 2 * ‖D.A q‖ := mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)
      _ ≤ 2 * ‖D.A.toContinuousLinearMap‖ * ‖q‖ := by
        calc
          _ ≤ 2 * (‖D.A.toContinuousLinearMap‖ * ‖q‖) := by
            exact mul_le_mul_of_nonneg_left
              (D.A.toContinuousLinearMap.le_opNorm q) (by norm_num)
          _ = _ := by ring
      _ ≤ 2 * ‖D.A.toContinuousLinearMap‖ * momentumNorm q := by
        gcongr
        exact momentumProductNorm_le q
      _ ≤ 4 * M * momentumNorm q := by
        calc
          _ ≤ (2 * (2 * M)) * momentumNorm q :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hAop (by norm_num))
              (momentumNorm_nonneg q)
          _ = 4 * M * momentumNorm q := by ring
  have hqLower : 1 / (8 * M) ≤ momentumNorm q := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * M)).2
    have hmul : (1 / 2 : ℝ) ≤ 4 * M * momentumNorm q := hlow.trans (hAq)
    nlinarith
  have hqnorm : ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
    calc
      ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
        D.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
        gcongr
        exact momentumProductNorm_le _
  have hmargin := F.adaptedShellScale_chart_margin y
  have hsourceScale :
      (uniformInfraredShellScale F.sourceShellFamilyData).1 ≤
        F.sourceShellFamilyData.localRadius / 16 := by
    dsimp [uniformInfraredShellScale]
    exact (min_le_left _ _).trans (div_le_div_of_nonneg_right
      (min_le_right 1 F.sourceShellFamilyData.localRadius) (by norm_num))
  have hsmall : s * ‖q‖ ≤
      F.sourceShellFamilyData.localRadius / 64 := by
    calc
      s * ‖q‖ ≤ s * (‖D.A.symm.toContinuousLinearMap‖ * 2) := by
        gcongr
        exact hqnorm.trans (mul_le_mul_of_nonneg_left hupp (norm_nonneg _))
      _ ≤ F.adaptedShellScale.1 * (‖D.A.symm.toContinuousLinearMap‖ * 2) := by
        gcongr
      _ = 2 * (F.adaptedShellScale.1 *
          ‖D.A.symm.toContinuousLinearMap‖) := by ring
      _ ≤ (uniformInfraredShellScale F.sourceShellFamilyData).1 / 4 := by
        simpa [D, DressedDispersionSourceFamilySmall.adaptedShellData] using hmargin
      _ ≤ F.sourceShellFamilyData.localRadius / 64 := by
        nlinarith [hsourceScale]
  have hball : s • q ∈ Metric.ball (0 : ℝ × ℝ)
      F.sourceShellFamilyData.localRadius := by
    have hnorm : ‖s • q‖ = s * ‖q‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    have hstrict : s * ‖q‖ < F.sourceShellFamilyData.localRadius := by
      have hr := F.sourceShellFamilyData.localRadius_pos
      nlinarith
    simpa [Metric.mem_ball, dist_eq_norm, hnorm] using hstrict
  have hsource := F.sourceShellFamilyData.localLowerBound y flavor (s • q) hball
  have hdisp : D.shell.toShellDispersionData = F.sourceShellFamilyData.dispersion y := by
    change (F.sourceShellData y).toShellDispersionData = _
    rfl
  have hDfield := congrArg (fun S : ShellDispersionData => S.D) hdisp
  have hpfield := congrArg (fun S : ShellDispersionData => S.p flavor) hdisp
  rw [← hDfield, ← hpfield] at hsource
  have hlocal : c * momentumNorm (s • q) ≤
      ‖localDispersion D.shell flavor (s • q)‖ := by
    simpa [c, localDispersion] using hsource.1
  have hscaleNorm : momentumNorm (s • q) = s * momentumNorm q :=
    momentumNorm_scale q s hs
  have hdivision : c * momentumNorm q ≤
      ‖localDispersion D.shell flavor (s • q)‖ / s := by
    apply (le_div_iff₀ hs).2
    rw [hscaleNorm] at hlocal
    calc
      (c * momentumNorm q) * s = c * (s * momentumNorm q) := by ring
      _ ≤ ‖localDispersion D.shell flavor (s • q)‖ := hlocal
  have hnormalized :
      ‖adaptedNormalizedRescaledDispersion D j flavor q‖ =
        ‖localDispersion D.shell flavor (s • q)‖ / s := by
    change ‖localDispersion D.shell flavor (s • q) / (s : ℂ)‖ = _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hlowq : δ ≤ c * momentumNorm q := by
    have hqLower' : (8 * M)⁻¹ ≤ momentumNorm q := by
      simpa [div_eq_mul_inv] using hqLower
    calc
      δ = c * (8 * M)⁻¹ := by dsimp [δ, c]; ring
      _ ≤ c * momentumNorm q :=
        mul_le_mul_of_nonneg_left hqLower' hc.le
  rw [hnormalized]
  exact hlowq.trans hdivision

/-- The reciprocal of the normalized dressed denominator has one common Gevrey jet bound on
all moving adapted annuli. -/
theorem DressedDispersionSourceFamilySmall.adaptedNormalizedRescaledDispersion_inverse_uniform_jets
    (F : DressedDispersionSourceFamilySmall) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j flavor q,
        1 / 2 ≤ momentumNorm ((F.adaptedShellData y).A q) →
        momentumNorm ((F.adaptedShellData y).A q) ≤ 2 → ∀ a b : ℕ,
          ‖shellMultiPartial (fun z =>
            (adaptedNormalizedRescaledDispersion (F.adaptedShellData y) j flavor z)⁻¹)
            (a, b) q‖ ≤ C * R ^ (a + b) *
              (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hderiv⟩ :=
    F.adaptedNormalizedRescaledDispersion_uniform_jets
  obtain ⟨δ, hδ, hlower⟩ :=
    F.adaptedNormalizedRescaledDispersion_uniform_lower
  let C := δ⁻¹
  let R := 4 * B₀ * (1 + δ⁻¹ * A₀)
  have hC : 0 < C := by dsimp [C]; exact inv_pos.mpr hδ
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨C, R, hC, hR, ?_⟩
  intro y j flavor q hlow hupp a b
  let D := F.adaptedShellData y
  let f := adaptedNormalizedRescaledDispersion D j flavor
  let U := {x | f x ≠ 0}
  have hf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (normalizedRescaledLocalDispersion D.shell j flavor)
    exact normalizedRescaledLocalDispersion_contDiff D.shell j flavor
  have hU : IsOpen U := isOpen_ne_fun hf.continuous continuous_const
  have hboundQ : ‖q‖ ≤ F.adaptedAnnulusRadius := by
    have hinv : ‖D.A.symm.toContinuousLinearMap‖ ≤
        2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹ := by
      simpa [D, DressedDispersionSourceFamilySmall.adaptedShellData] using
        dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F y
    have hqnorm : ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ *
        momentumNorm (D.A q) := by
      calc
        ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
        _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
          D.A.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
          gcongr
          exact momentumProductNorm_le _
    dsimp [DressedDispersionSourceFamilySmall.adaptedAnnulusRadius]
    calc
      ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * 2 :=
        le_trans hqnorm (mul_le_mul_of_nonneg_left hupp (norm_nonneg _))
      _ ≤ (2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹) * 2 := by
        exact mul_le_mul_of_nonneg_right hinv (by norm_num)
      _ ≤ 2 * max (2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹) 1 := by
        nlinarith [le_max_left (2 * (dressedSourceAdaptedLinearLowerConstant F)⁻¹) 1]
  have hmem : q ∈ U := by
    change f q ≠ 0
    exact norm_pos_iff.mp (hδ.trans_le (hlower y j flavor q hlow hupp))
  apply shellMultiPartial_inverse_gevreyTwo hU hf.contDiffOn (fun _ hx => hx)
    q hmem δ A₀ B₀ hδ hA₀ hB₀ (hlower y j flavor q hlow hupp)
  intro u v
  exact (shellMultiPartial_norm_le_iteratedFDeriv hU hf.contDiffOn q hmem u v).trans
    (hderiv y j flavor q hboundQ (u + v))

private theorem uniformGevreyTwoFamily_sub_local
    {ι : Type*} {f g : ι → ℝ × ℝ → ℂ}
    (hf : UniformGevreyTwoFamily ι ℂ f)
    (hg : UniformGevreyTwoFamily ι ℂ g) :
    UniformGevreyTwoFamily ι ℂ (fun i q => f i q - g i q) := by
  obtain ⟨Cf, Rf, hCf, hRf, hfs, hfb⟩ := hf
  obtain ⟨Cg, Rg, hCg, hRg, hgs, hgb⟩ := hg
  let C := Cf + Cg
  let R := max Rf Rg
  have hC : 0 < C := by dsimp [C]; positivity
  have hR : 0 < R := lt_of_lt_of_le hRf (le_max_left _ _)
  refine ⟨C, R, hC, hR, ?_, ?_⟩
  · intro i
    exact (hfs i).sub (hgs i)
  · intro i n q
    have hfN : ContDiffAt ℝ (n : ℕ∞ω) (f i) q :=
      (hfs i).contDiffAt.of_le (by simp)
    have hgN : ContDiffAt ℝ (n : ℕ∞ω) (g i) q :=
      (hgs i).contDiffAt.of_le (by simp)
    have hp : Rf ^ n ≤ R ^ n := pow_le_pow_left₀ hRf.le (le_max_left _ _) n
    have hq : Rg ^ n ≤ R ^ n := pow_le_pow_left₀ hRg.le (le_max_right _ _) n
    change ‖iteratedFDeriv ℝ n (fun z => f i z - g i z) q‖ ≤ _
    have hfun : (fun z => f i z - g i z) = f i - g i := by
      funext z
      rfl
    rw [hfun, iteratedFDeriv_sub_apply (i := n) hfN hgN]
    have hfact : 0 ≤ (Nat.factorial n : ℝ) ^ 2 := sq_nonneg _
    have hfb' : Cf * Rf ^ n * (Nat.factorial n : ℝ) ^ 2 ≤
        Cf * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp hCf.le) hfact
    have hgb' : Cg * Rg ^ n * (Nat.factorial n : ℝ) ^ 2 ≤
        Cg * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq hCg.le) hfact
    calc
      _ ≤ ‖iteratedFDeriv ℝ n (f i) q‖ +
          ‖iteratedFDeriv ℝ n (g i) q‖ := norm_sub_le _ _
      _ ≤ Cf * Rf ^ n * (Nat.factorial n : ℝ) ^ 2 +
          Cg * Rg ^ n * (Nat.factorial n : ℝ) ^ 2 := add_le_add (hfb i n q) (hgb i n q)
      _ ≤ Cf * R ^ n * (Nat.factorial n : ℝ) ^ 2 +
          Cg * R ^ n * (Nat.factorial n : ℝ) ^ 2 := add_le_add hfb' hgb'
      _ = C * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by simp [C]; ring

/-- One factorial-square jet bound for every rescaled adapted cutoff in the moving family. The
cutoff is evaluated in the source chart `A_y`, as required at §5.4.1 [`sec:infrared-scales`]. -/
theorem DressedDispersionSourceFamilySmall.adaptedRescaledShellCutoff_uniform_jets
    (F : DressedDispersionSourceFamilySmall) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j q a b,
        ‖shellMultiPartial (fun z =>
          (adaptedRescaledShellCutoff (F.adaptedShellData y) j z : ℂ)) (a, b) q‖ ≤
          C * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  let ι := DressedSourceParameter F.s₀.1 F.bStar
  let M := (dressedSourceChartControl F.source).matrixBound
  have hM : 0 < M := (dressedSourceChartControl F.source).matrixBound_pos
  let L₁ : ι → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun y =>
    (F.adaptedShellData y).A.toContinuousLinearMap
  let L₂ : ι → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun y => (2 : ℝ) • L₁ y
  have hL₁ : ∀ y, ‖L₁ y‖ ≤ 2 * M := by
    intro y
    simpa [L₁, M, DressedDispersionSourceFamilySmall.adaptedShellData] using
      F.adaptedCoordinateEquiv_norm_le y
  have hL₂ : ∀ y, ‖L₂ y‖ ≤ 4 * M := by
    intro y
    change ‖(2 : ℝ) • L₁ y‖ ≤ 4 * M
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * ‖L₁ y‖ ≤ 2 * (2 * M) :=
        mul_le_mul_of_nonneg_left (hL₁ y) (by norm_num)
      _ = 4 * M := by ring
  let fchi : ℝ × ℝ → ℂ := fun q => (F.source.chart.chi q : ℂ)
  have hchi : IsGevreyTwo fchi := isGevreyTwo_ofReal F.source.cutoffGevreyTwo
  have hfirst := uniformGevreyTwo_comp_linearMap fchi hchi L₁ (2 * M)
    (by positivity) hL₁
  have hsecond := uniformGevreyTwo_comp_linearMap fchi hchi L₂ (4 * M)
    (by positivity) hL₂
  let first : ι → ℝ × ℝ → ℂ := fun y q => fchi (L₁ y q)
  let second : ι → ℝ × ℝ → ℂ := fun y q => fchi (L₂ y q)
  have hdiff := uniformGevreyTwoFamily_sub_local
    (by simpa [first] using hfirst) (by simpa [second] using hsecond)
  have hprofile : (fun y q => first y q - second y q) = fun y q =>
      (adaptedRescaledShellCutoff (F.adaptedShellData y) 0 q : ℂ) := by
    funext y q
    have hchi : (F.adaptedShellData y).shell.chi = F.source.chart.chi := rfl
    simp [first, second, fchi, L₁, L₂, hchi, adaptedRescaledShellCutoff,
      Complex.ofReal_sub]
  rw [hprofile] at hdiff
  obtain ⟨C, R, hC, hR, hsm, hbound⟩ := hdiff
  refine ⟨C, R, hC, hR, ?_⟩
  intro y j q a b
  have hjet := hbound y (a + b) q
  have hsm' : ContDiff ℝ ∞ (fun z =>
      (adaptedRescaledShellCutoff (F.adaptedShellData y) j z : ℂ)) := by
    have h := hsm y
    convert h using 1
    funext z
    simp [adaptedRescaledShellCutoff]
  exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hsm'.contDiffOn q
    (Set.mem_univ q) a b).trans hjet

private def dressedFamilyAdaptedRescaledAnnulus (D : AdaptedInfraredCutoffData) :
    Set (ℝ × ℝ) :=
  {q | 1 / 2 ≤ momentumNorm (D.A q) ∧ momentumNorm (D.A q) ≤ 2}

private theorem dressedFamilyAdaptedRescaledAnnulus_isClosed
    (D : AdaptedInfraredCutoffData) :
    IsClosed (dressedFamilyAdaptedRescaledAnnulus D) := by
  have hcont : Continuous (fun q : ℝ × ℝ => momentumNorm (D.A q)) := by
    unfold momentumNorm
    fun_prop
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

private theorem dressedFamilyAdaptedRescaledCutoff_zero_of_not_mem
    (D : AdaptedInfraredCutoffData) (j : ℕ) {q : ℝ × ℝ}
    (hq : q ∉ dressedFamilyAdaptedRescaledAnnulus D) :
    adaptedRescaledShellCutoff D j q = 0 := by
  by_contra hne
  exact hq (adaptedRescaledShellCutoff_window D j q hne)

/-- The actual adapted scale-one multiplier has a factorial-square jet bound with one pair of
constants for every moving parameter. This is an intermediate uniformity step toward the
covariance estimates at Lemma 5.26 [`lem:dressed-dispersion-family`]. -/
theorem DressedDispersionSourceFamilySmall.adaptedRescaledShellMultiplier_uniform_jets
    (F : DressedDispersionSourceFamilySmall) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j flavor q a b,
        ‖shellMultiPartial
          (adaptedRescaledShellMultiplier (F.adaptedShellData y) j flavor) (a, b) q‖ ≤
          C * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨Ccut, Rcut, hCcut, hRcut, hcut⟩ :=
    F.adaptedRescaledShellCutoff_uniform_jets
  obtain ⟨Cinv, Rinv, hCinv, hRinv, hinv⟩ :=
    F.adaptedNormalizedRescaledDispersion_inverse_uniform_jets
  let S := max Rcut Rinv
  have hS : 0 < S := lt_of_lt_of_le hRcut (le_max_left _ _)
  refine ⟨Ccut * Cinv, 2 * S, mul_pos hCcut hCinv, by positivity, ?_⟩
  intro y j flavor q a b
  let D := F.adaptedShellData y
  let Ann := dressedFamilyAdaptedRescaledAnnulus D
  by_cases hq : q ∈ Ann
  · have hlow : 1 / 2 ≤ momentumNorm (D.A q) := hq.1
    have hupp : momentumNorm (D.A q) ≤ 2 := hq.2
    let f := adaptedNormalizedRescaledDispersion D j flavor
    let U := {x | f x ≠ 0}
    have hf : ContDiff ℝ ∞ f := by
      change ContDiff ℝ ∞ (normalizedRescaledLocalDispersion D.shell j flavor)
      exact normalizedRescaledLocalDispersion_contDiff D.shell j flavor
    have hU : IsOpen U := isOpen_ne_fun hf.continuous continuous_const
    have hmem : q ∈ U := by
      change f q ≠ 0
      obtain ⟨δ, hδ, hlower⟩ :=
        F.adaptedNormalizedRescaledDispersion_uniform_lower
      exact norm_pos_iff.mp (hδ.trans_le (hlower y j flavor q hlow hupp))
    rw [adaptedRescaledShellMultiplier_eq_normalized]
    apply shellMultiPartial_mul_gevreyTwo_bound hU
      (adaptedRescaledShellCutoff_isGevreyTwo D j).1.contDiffOn
      (hf.contDiffOn.inv (fun _ hx => hx)) q hmem Ccut Cinv S
      hCcut.le hCinv.le hS.le
    · intro u v
      exact (hcut y j q u v).trans (by
        gcongr
        exact le_max_left _ _)
    · intro u v
      exact (hinv y j flavor q hlow hupp u v).trans
        (by gcongr; exact le_max_right _ _)
  · have hclosed := dressedFamilyAdaptedRescaledAnnulus_isClosed D
    have hnear : adaptedRescaledShellMultiplier D j flavor =ᶠ[𝓝 q]
        (fun _ : ℝ × ℝ => (0 : ℂ)) := by
      filter_upwards [hclosed.isOpen_compl.mem_nhds hq] with z hz
      rw [adaptedRescaledShellMultiplier_eq_normalized]
      simp [dressedFamilyAdaptedRescaledCutoff_zero_of_not_mem D j hz]
    have hzero : shellMultiPartial (adaptedRescaledShellMultiplier D j flavor) (a, b) q = 0 := by
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) a
        (infraredDirectionalJet_congr (0, 1) b hnear)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hzero, norm_zero]
    positivity

end TiltedIsing.Impl.RG

/-! ## Family-uniform adapted normalized-denominator jets, helper only

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFamilySmall.adaptedNormalizedRescaledDispersion_uniform_jets
    (F : DressedDispersionSourceFamilySmall) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j flavor q,
        ‖q‖ ≤ F.adaptedAnnulusRadius → ∀ n : ℕ,
          ‖iteratedFDeriv ℝ n
            (adaptedNormalizedRescaledDispersion (F.adaptedShellData y) j flavor) q‖ ≤
              C * R ^ n * (Nat.factorial n : ℝ) ^ 2
```

The parameter, shell, flavor, and all-order derivative quantifiers are displayed verbatim. The
bound is derived from the bare source Gevrey assumptions via
`physicalDressedDispersion_uniformGevreyTwo` and the common scale. It is an intermediate estimate,
not the `lem:dressed-dispersion-family` node.
-/

