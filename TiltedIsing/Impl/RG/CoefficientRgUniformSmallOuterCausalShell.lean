-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSmallOuterShellJets
public import TiltedIsing.Impl.RG.CoefficientRgSmallOuterGram
import TiltedIsing.Impl.RG.CoefficientRgScaledRemainderJets
import TiltedIsing.Impl.RG.RunningCurvatureJets
import Mathlib.Tactic

/-! # Ordinary and reference curvature shell estimates at a common small cutoff -/

public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

/-- The relative curvature of the shell decays geometrically on the
whole small causal history, with the outer cutoff as its prefactor
(§5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgCausalShell_curvatureFactor_le_geometric
    (D : InfraredShellData) (z Z : ℕ → ℝ) (hZ₀ : Z 0 = 1)
    (hstep : ∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) (j : ℕ)
    (hz : ∀ k ≤ j, |z k| ≤ 1 / 4) :
    0 < infraredScale D j / Z (j - 1) ∧
    infraredScale D j / Z (j - 1) ≤ D.dStar.val * (2 / 3 : ℝ) ^ j := by
  have hj : j - 1 ≤ j := Nat.sub_le _ _
  have hZ := (criticalNormalization_cumulative_bounds (ε₁ := 1 / 4) (by norm_num) le_rfl
    z Z hZ₀ hstep (j - 1) (fun k hk => hz k (hk.trans hj))).1
  have hpow : (3 / 4 : ℝ) ^ j ≤ Z (j - 1) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj).trans (by simpa using hZ)
  have hZpos := (by positivity : 0 < (3 / 4 : ℝ) ^ j).trans_le hpow
  have hs : 0 < infraredScale D j := div_pos D.dStar.property (by positivity)
  refine ⟨div_pos hs hZpos, (div_le_iff₀ hZpos).mpr ?_⟩
  calc
    infraredScale D j = (D.dStar.val * (2 / 3 : ℝ) ^ j) * (3 / 4 : ℝ) ^ j := by
      rw [mul_assoc, ← mul_pow, show (2 / 3 : ℝ) * (3 / 4) = 2⁻¹ by norm_num,
        infraredScale, div_eq_mul_inv, inv_pow]
    _ ≤ (D.dStar.val * (2 / 3 : ℝ) ^ j) * Z (j - 1) :=
      mul_le_mul_of_nonneg_left hpow (by positivity [D.dStar.property])

private theorem reference_rescaledShell_norm_le
    (D : AdaptedInfraredCutoffData) (j : ℕ) (w : Fin 2) (z : ℝ)
    (hz : |z| ≤ 1 / 4) (q : ℝ × ℝ) :
    ‖criticalRescaledRunningShell D j w z 0 q‖ ≤ 5 := by
  by_cases hq : q ∈ criticalRescaledAnnulus D
  · have hc₁ := infraredCutoff_value_bounds D.shell (D.A q)
    have hc₂ := infraredCutoff_value_bounds D.shell (D.A ((2 : ℝ) • q))
    have hχ : ‖(D.shell.chi (D.A q) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc₁.1]
      exact hc₁.2
    have hcut : ‖(adaptedRescaledShellCutoff D j q : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, adaptedRescaledShellCutoff]
      exact abs_le.mpr ⟨by linarith [hc₁.1, hc₂.2], by linarith [hc₁.2, hc₂.1]⟩
    have hpert : ‖(z : ℂ) * (D.shell.chi (D.A q) : ℂ)‖ ≤ 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) hχ).trans hz
    have hfac : 3 / 4 ≤ ‖(1 : ℂ) + (z : ℂ) * (D.shell.chi (D.A q) : ℂ)‖ :=
      (by linarith : (3 / 4 : ℝ) ≤ 1 - ‖(z : ℂ) * (D.shell.chi (D.A q) : ℂ)‖).trans
        norm_one_add_ge
    have hden : 1 / 4 ≤ ‖criticalRescaledRunningDenominator D j w z 0 q‖ := by
      simp only [criticalRescaledRunningDenominator, Complex.ofReal_zero, zero_mul, add_zero, norm_mul]
      rw [adaptedLinearDispersion_norm]
      exact (by norm_num : (1 / 4 : ℝ) ≤ (3 / 4) * (1 / 2)).trans
        (mul_le_mul hfac hq.1 (by norm_num) (norm_nonneg _))
    have hnum : ‖1 + (z : ℂ)‖ ≤ 5 / 4 :=
      (norm_add_le _ _).trans (by rw [norm_one, Complex.norm_real, Real.norm_eq_abs]; linarith)
    have hinv : ‖(criticalRescaledRunningDenominator D j w z 0 q)⁻¹‖ ≤ 4 := by
      rw [norm_inv]
      exact ((inv_le_inv₀ ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hden)
        (by norm_num : (0 : ℝ) < 1 / 4)).mpr hden).trans_eq (by norm_num)
    rw [criticalRescaledRunningShell, norm_mul, norm_mul]
    exact (mul_le_mul hnum (mul_le_mul hcut hinv (norm_nonneg _) zero_le_one)
      (by positivity) (by norm_num)).trans_eq (by norm_num)
  · have hcut : adaptedRescaledShellCutoff D j q = 0 := by
      by_contra hc
      exact hq (adaptedRescaledShellCutoff_window D j q hc)
    simp [criticalRescaledRunningShell, hcut]

/-- Common weighted line bounds for the ordinary causal shell and for
the difference from the absorbed reference shell divided by its
relative curvature. The rescaled Taylor jet hypothesis permits the
higher symbol derivatives to grow as the outer cutoff shrinks.
The ordinary Gram constant is chosen using only the inverse chart
bound. This lets the degree reserve and the spatial estimates use
the same small chart (Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.20 [`lem:running-curvature`]). -/
theorem coefficientRgSmallOuterCausalShells_uniform_of_scaledHigherDerivatives
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData) (χ : ℝ × ℝ → ℝ)
    (hχ : IsGevreyTwo χ) (hprofile : ∀ i, (D i).shell.chi = χ)
    {M I B R : ℝ} (hM : 0 < M) (hI : 0 < I) (hB : 0 < B) (hR : 0 < R)
    (hmap : ∀ i, ‖(D i).A.toContinuousLinearMap‖ ≤ M)
    (hinv : ∀ i, ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hjets : ∀ i n q, ‖iteratedFDeriv ℝ (n + 2) (D i).shell.D q‖ ≤
      B * (R / (D i).shell.dStar.val) ^ n * (Nat.factorial (n + 2) : ℝ) ^ 2) :
    ∃ a S κ c₁ cΓ γ : ℝ, 0 < a ∧ 0 < S ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < γ ∧
      ∀ i, (D i).shell.dStar.val ≤ S → ∀ (z Z : ℕ → ℝ), z 0 = 0 → Z 0 = 1 →
        (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
        ∀ j, (∀ k ≤ j, |z k| ≤ a) →
          let d := D i
          let dh := criticalHalfCutoff d
          let χ₀ := adaptedInfraredCutoff d 0
          let g := criticalCausalShells dh (criticalMatchingShell dh χ₀ false) z Z false j
          let g₀ := criticalCausalShells dh (criticalMatchingShell dh χ₀ true) z Z true j
          let μ := infraredScale d.shell j / Z (j - 1)
          SourceRGShellBounds d j κ c₁ cΓ g ∧
          SourceRGShellBounds d j κ c₁ cΓ g₀ ∧
          SourceRGShellBounds d j κ c₁ γ (fun w q => (μ : ℂ)⁻¹ * (g w q - g₀ w q)) ∧
          0 < μ ∧ μ ≤ d.shell.dStar.val * (2 / 3 : ℝ) ^ j := by
  obtain ⟨E, Q, hE, hQ, hjet⟩ := coefficientRgRescaledRemainder_uniform_of_scaledHigherDerivatives
    (fun i => (D i).shell) hB hR (by positivity : 0 ≤ 2 * max I 1) hjets
  obtain ⟨a, t, A, T, ha, haq, ht, hA, hT, hsmall⟩ :=
    coefficientRgSmallOuterShell_uniformJets D χ hχ hprofile hM hI hE hQ hmap hinv hjet
  obtain ⟨κ, C, γ, hκ, hC, hγ, hpair⟩ :=
    coefficientRgShellPairing_uniform_of_rescaledJets I 1 A T hI one_pos hA hT
  obtain ⟨cΓ, hcΓ, hgram⟩ := coefficientRgCausalShell_gramReserve_of_rescaled_norm hI
  let S := min 1 (min t ((1 / 8) / E))
  have hS : 0 < S := lt_min one_pos (lt_min ht (by positivity))
  refine ⟨a, S, κ, C, cΓ, γ, ha, hS, hκ, hC, hcΓ, hγ, ?_⟩
  intro i hi z Z hz₀ hZ₀ hstep j hz d dh χ₀ g g₀ μ
  let s := infraredScale d.shell j
  let G := fun reference w => jetWickAdaptedRunningMultiplier d j w
    (fun q => 1 + (z j : ℂ) * (adaptedInfraredCutoff d j q : ℂ)) (Z (j - 1)) (1 + (z j : ℂ)) reference
  have hg : g = G false := criticalCausalShells_eq_outer d z Z hz₀ hZ₀ false j
  have hg₀ : g₀ = G true := criticalCausalShells_eq_outer d z Z hz₀ hZ₀ true j
  have hs : s ≤ 1 := (infraredScale_le_dStar _ _).trans (hi.trans (min_le_left _ _))
  have hh k hk := (hz k hk).trans haq
  obtain ⟨hμ, hμdec⟩ := coefficientRgCausalShell_curvatureFactor_le_geometric d.shell z Z hZ₀ hstep j hh
  have hμs : μ ≤ d.shell.dStar.val :=
    (coefficientRgCausalShell_curvatureFactor_le_outer d.shell z Z hZ₀ hstep j hh).2
  have hμt : μ ≤ t := (hμs.trans hi).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hj w := hsmall i j w (z j) μ (hz j le_rfl) hμ.le hμt
  have hj₀ w := hsmall i j w (z j) 0 (hz j le_rfl) le_rfl ht.le
  have hsm (r : Bool) w : ContDiff ℝ ∞ (G r w) := by
    change ContDiff ℝ ∞ (jetWickAdaptedRunningMultiplier d j w
      (fun q => 1 + (z j : ℂ) * (adaptedInfraredCutoff d j q : ℂ)) (Z (j - 1)) (1 + (z j : ℂ)) r)
    rw [jetWickAdaptedRunningMultiplier_eq_dilation]
    cases r
    · exact contDiff_const.mul ((hj w).1.comp (contDiff_id.const_smul _))
    · exact contDiff_const.mul ((hj₀ w).1.comp (contDiff_id.const_smul _))
  have hsup (r : Bool) w : Function.support (G r w) ⊆ adaptedInfraredMomentumAnnulus d j :=
    jetWickAdaptedRunningMultiplier_support d j w _ _ _ r
  have hres (r : Bool) w : shellRescaledMultiplier (G r w) s =
      criticalRescaledRunningShell d j w (z j) (criticalRunningShellParameter d j (Z (j - 1)) r) :=
    funext (jetWickAdaptedRunningMultiplier_rescaled d j w (z j) (Z (j - 1)) r)
  have hGjet w : ShellRescaledGevreyJets (G false w) s A T := by
    unfold ShellRescaledGevreyJets
    rw [hres]
    exact (hj w).2.1
  have hG : SourceRGShellBounds d j κ C γ (G false) :=
    ⟨⟨hsup false, hpair d j _ (hinv i) hs (hsm false) (hsup false) hGjet⟩,
      fun w => contDiff_infty.mp (hsm false w)⟩
  have hcurv w q (hq : q ∈ criticalRescaledAnnulus d) :
      ‖normalizedRescaledDispersionRemainder d.shell j w q‖ ≤ E := by
    have hr := (criticalRescaledAnnulus_norm_le d hq).trans
      (mul_le_mul_of_nonneg_left (max_le_max (hinv i) le_rfl) (by norm_num))
    simpa using hjet i j w q hr 0
  have hcut : d.shell.dStar.val * E ≤ 1 / 8 :=
    (le_div_iff₀ hE).mp (hi.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hn := coefficientRgCausalShell_rescaled_norm_le_of_smallOuter d z Z hz₀ hZ₀ hstep j hh hcut hcurv
  change ∀ w q, ‖shellRescaledMultiplier (g w) s q‖ ≤ 5 at hn
  rw [hg] at hn
  have hG₀jet w : ShellRescaledGevreyJets (G true w) s A T := by
    unfold ShellRescaledGevreyJets
    rw [hres]
    exact (hj₀ w).2.1
  have hG₀ : SourceRGShellBounds d j κ C γ (G true) :=
    ⟨⟨hsup true, hpair d j _ (hinv i) hs (hsm true) (hsup true) hG₀jet⟩,
      fun w => contDiff_infty.mp (hsm true w)⟩
  have hn₀ w q : ‖shellRescaledMultiplier (G true w) s q‖ ≤ 5 := by
    rw [hres]
    exact reference_rescaledShell_norm_le d j w (z j) (hh j le_rfl) q
  let V : Fin 2 → ℝ × ℝ → ℂ := fun w q => (μ : ℂ)⁻¹ * (G false w q - G true w q)
  have hVsm w : ContDiff ℝ ∞ (V w) := contDiff_const.mul ((hsm false w).sub (hsm true w))
  have hVsup w : Function.support (V w) ⊆ adaptedInfraredMomentumAnnulus d j := by
    intro q hq
    by_contra h
    have hzero r : G r w q = 0 := Function.notMem_support.mp (fun hn => h (hsup r w hn))
    exact hq (by simp [V, hzero])
  have hVjet w : ShellRescaledGevreyJets (V w) s A T := by
    have heq : shellRescaledMultiplier (V w) s = fun q => (μ : ℂ)⁻¹ *
        (criticalRescaledRunningShell d j w (z j) μ q - criticalRescaledRunningShell d j w (z j) 0 q) := by
      funext q
      have hfull : shellRescaledMultiplier (G false w) s q =
          criticalRescaledRunningShell d j w (z j) μ q := congrFun (hres false w) q
      have href : shellRescaledMultiplier (G true w) s q =
          criticalRescaledRunningShell d j w (z j) 0 q := congrFun (hres true w) q
      rw [← hfull, ← href]
      simp only [V, shellRescaledMultiplier]
      ring
    intro q b c
    rw [heq, runningMultiPartial_const_mul ((hj w).1.sub (hj₀ w).1), norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ]
    refine (mul_le_mul_of_nonneg_left ((hj w).2.2 q b c) (inv_nonneg.mpr hμ.le)).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
  rw [hg, hg₀]
  exact ⟨hgram d j _ κ C γ (hinv i) hn hG, hgram d j _ κ C γ (hinv i) hn₀ hG₀,
    ⟨⟨hVsup, hpair d j _ (hinv i) hs hVsm hVsup hVjet⟩, fun w => contDiff_infty.mp (hVsm w)⟩,
    hμ, hμdec⟩

end TiltedIsing.Impl.RG
