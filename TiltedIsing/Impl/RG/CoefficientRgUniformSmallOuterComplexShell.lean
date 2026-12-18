-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSmallOuterComplexShellJets
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
import TiltedIsing.Impl.RG.CoefficientRgScaledRemainderJets
import TiltedIsing.Impl.RG.CoefficientRgSmallOuterGram
import TiltedIsing.Impl.RG.CoefficientRgUniformCausalShellControl
import TiltedIsing.Impl.RG.CriticalFlowComplexCurvature
import Mathlib.Tactic

/-! # Spatial bounds for complex causal shells at small outer cutoffs -/

public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

private theorem complexRescaledRunningShell_norm_le
    (D : AdaptedInfraredCutoffData) (j : ℕ) (w : Fin 2) (z μ : ℂ)
    (hz : ‖z‖ ≤ 1 / 4)
    (hμ : ∀ q ∈ criticalRescaledAnnulus D,
      ‖μ * normalizedRescaledDispersionRemainder D.shell j w q‖ ≤ 1 / 8)
    (q : ℝ × ℝ) :
    ‖coefficientRgComplexRescaledRunningShell D j w z μ q‖ ≤ 5 := by
  by_cases hq : q ∈ criticalRescaledAnnulus D
  · have hc₁ := infraredCutoff_value_bounds D.shell (D.A q)
    have hc₂ := infraredCutoff_value_bounds D.shell (D.A ((2 : ℝ) • q))
    have hχ : ‖(D.shell.chi (D.A q) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc₁.1]
      exact hc₁.2
    have hcut : ‖(adaptedRescaledShellCutoff D j q : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, adaptedRescaledShellCutoff]
      exact abs_le.mpr ⟨by linarith [hc₁.1, hc₂.2], by linarith [hc₁.2, hc₂.1]⟩
    have hpert : ‖z * (D.shell.chi (D.A q) : ℂ)‖ ≤ 1 / 4 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hχ).trans hz
    let u := (1 : ℂ) + z * (D.shell.chi (D.A q) : ℂ)
    let l := linearDispersion D.shell w q
    let e := μ * normalizedRescaledDispersionRemainder D.shell j w q
    have hu : 3 / 4 ≤ ‖u‖ :=
      (by linarith : (3 / 4 : ℝ) ≤ 1 - ‖z * (D.shell.chi (D.A q) : ℂ)‖).trans norm_one_add_ge
    have hl : 1 / 2 ≤ ‖l‖ := by
      dsimp [l]
      rw [adaptedLinearDispersion_norm]
      exact hq.1
    have hul : 3 / 8 ≤ ‖u * l‖ := by
      rw [norm_mul, show (3 / 8 : ℝ) = 3 / 4 * (1 / 2) by norm_num]
      exact mul_le_mul hu hl (by norm_num) (norm_nonneg _)
    have hden : 1 / 4 ≤ ‖u * l + e‖ := by
      have h := norm_sub_le (u * l + e) e
      rw [add_sub_cancel_right] at h
      linarith [hμ q hq]
    have hnum : ‖1 + z‖ ≤ 5 / 4 :=
      (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    change ‖((1 + z) * (adaptedRescaledShellCutoff D j q : ℂ)) / (u * l + e)‖ ≤ _
    rw [norm_div, norm_mul, div_le_iff₀ ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hden)]
    calc
      _ ≤ (5 / 4 : ℝ) * 1 := mul_le_mul hnum hcut (norm_nonneg _) (by norm_num)
      _ ≤ _ := by linarith
  · have hcut : adaptedRescaledShellCutoff D j q = 0 := by
      by_contra hc
      exact hq (adaptedRescaledShellCutoff_window D j q hc)
    simp [coefficientRgComplexRescaledRunningShell, hcut]

private theorem contDiff_of_shellRescaledMultiplier
    {G : ℝ × ℝ → ℂ} {s : ℝ} (hs : 0 < s)
    (h : ContDiff ℝ ∞ (shellRescaledMultiplier G s)) :
    ContDiff ℝ ∞ G := by
  have heq : G = fun q => (s : ℂ)⁻¹ * shellRescaledMultiplier G s (s⁻¹ • q) := by
    funext q
    simp [shellRescaledMultiplier, smul_smul, hs.ne']
  rw [heq]
  exact contDiff_const.mul (h.comp (contDiff_id.const_smul _))

/-- The actual shells on a complex absorption ball have simultaneous
line and Gram bounds, including the signed ordinary-minus-reference
pairing divided by its causal curvature factor. The ordinary Gram
constant depends only on the inverse adapted chart bound. All bounds
are uniform in the cutoff and the length of the complex history
(Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.20 [`lem:running-curvature`]). -/
theorem coefficientRgSmallOuterComplexShells_uniform_of_scaledHigherDerivatives
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData) (χ : ℝ × ℝ → ℝ)
    (hχ : IsGevreyTwo χ) (hprofile : ∀ i, (D i).shell.chi = χ)
    {M I B R : ℝ} (hM : 0 < M) (hI : 0 < I) (hB : 0 < B) (hR : 0 < R)
    (hmap : ∀ i, ‖(D i).A.toContinuousLinearMap‖ ≤ M)
    (hinv : ∀ i, ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hjets : ∀ i n q, ‖iteratedFDeriv ℝ (n + 2) (D i).shell.D q‖ ≤
      B * (R / (D i).shell.dStar.val) ^ n * (Nat.factorial (n + 2) : ℝ) ^ 2) :
    ∃ a S κ c₁ cΓ γ : ℝ, 0 < a ∧ 0 < S ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < γ ∧
      ∀ i, (D i).shell.dStar.val ≤ S → ∀ z : ℕ → ℂ, (∀ k, ‖z k‖ ≤ a) →
        ∀ j,
          let d := D i
          let g := criticalComplexShells d z false j
          let g₀ := criticalComplexShells d z true j
          let μ := (infraredScale d.shell j : ℂ) / criticalComplexCumulativeNormalization z (j - 1)
          SourceRGShellBounds d j κ c₁ cΓ g ∧
          SourceRGShellBounds d j κ c₁ cΓ g₀ ∧
          SourceRGShellBounds d j κ c₁ γ (fun w q => (‖μ‖ : ℂ)⁻¹ * (g w q - g₀ w q)) ∧
          0 < ‖μ‖ ∧ ‖μ‖ ≤ d.shell.dStar.val * (2 / 3 : ℝ) ^ j := by
  obtain ⟨E, Q, hE, hQ, hjet⟩ := coefficientRgRescaledRemainder_uniform_of_scaledHigherDerivatives
    (fun i => (D i).shell) hB hR (by positivity : 0 ≤ 2 * max I 1) hjets
  obtain ⟨a, t, A, T, ha, haq, ht, hA, hT, hsmall⟩ :=
    coefficientRgSmallOuterComplexShell_uniformJets D χ hχ hprofile hM hI hE hQ hmap hinv hjet
  obtain ⟨κ, C, γ, hκ, hC, hγ, hpair⟩ :=
    coefficientRgShellPairing_uniform_of_rescaledJets I 1 A T hI one_pos hA hT
  obtain ⟨cΓ, hcΓ, hgram⟩ := coefficientRgCausalShell_gramReserve_of_rescaled_norm hI
  let S := min 1 (min t ((1 / 8) / E))
  have hS : 0 < S := lt_min one_pos (lt_min ht (by positivity))
  refine ⟨a, S, κ, C, cΓ, γ, ha, hS, hκ, hC, hcΓ, hγ, ?_⟩
  intro i hi z hz j d g g₀ μ
  let s := infraredScale d.shell j
  let Z := criticalComplexCumulativeNormalization z (j - 1)
  have hs : 0 < s := div_pos d.shell.dStar.property (by positivity)
  have hs₁ : s ≤ 1 := (infraredScale_le_dStar _ _).trans (hi.trans (min_le_left _ _))
  obtain ⟨hZ, hμgain⟩ := criticalComplexShell_ratio_le_gain d z (ε := 1 / 4)
    (by norm_num) (by norm_num) (fun k => (hz k).trans haq) j
  change ‖μ‖ ≤ _ at hμgain
  have hμ : 0 < ‖μ‖ := by
    change 0 < ‖(s : ℂ) / Z‖
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact div_pos hs hZ
  have hgain : runningCurvatureGain d.shell 0 (1 / 4) j =
      d.shell.dStar.val * (2 / 3 : ℝ) ^ j := by
    unfold runningCurvatureGain
    rw [← runningCurvatureRatio_eq_rpow (by norm_num : (1 / 4 : ℝ) < 1)]
    norm_num [runningCurvatureRatio, infraredScale]
    rw [div_eq_mul_inv, ← inv_pow]
    norm_num
  have hμdec := hμgain.trans_eq hgain
  have hμs : ‖μ‖ ≤ d.shell.dStar.val :=
    hμdec.trans (mul_le_of_le_one_right d.shell.dStar.property.le
      (pow_le_one₀ (by norm_num) (by norm_num)))
  have hμt := (hμs.trans hi).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμE : ‖μ‖ * E ≤ (1 / 8 : ℝ) :=
    (le_div_iff₀ hE).mp ((hμs.trans hi).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let V : Fin 2 → ℝ × ℝ → ℂ := fun w q => (‖μ‖ : ℂ)⁻¹ * (g w q - g₀ w q)
  have hj w := hsmall i j w (z j) μ (hz j) hμt
  have hfull w : shellRescaledMultiplier (g w) s =
      coefficientRgComplexRescaledRunningShell d j w (z j) μ := by
    simpa only [Bool.false_eq_true, ite_false] using coefficientRgComplexShells_rescaled d z false j w
  have href w : shellRescaledMultiplier (g₀ w) s =
      coefficientRgComplexRescaledRunningShell d j w (z j) 0 := by
    simpa only [ite_true] using coefficientRgComplexShells_rescaled d z true j w
  have hmark w : shellRescaledMultiplier (V w) s = fun q => (‖μ‖ : ℂ)⁻¹ *
      (coefficientRgComplexRescaledRunningShell d j w (z j) μ q -
        coefficientRgComplexRescaledRunningShell d j w (z j) 0 q) := by
    funext q
    have hf := congrFun (hfull w) q
    have hr := congrFun (href w) q
    change shellRescaledMultiplier (g w) s q = _ at hf
    change shellRescaledMultiplier (g₀ w) s q = _ at hr
    rw [← hf, ← hr]
    simp only [shellRescaledMultiplier, V]
    ring
  have hgs (r : Bool) w : Function.support (criticalComplexShells d z r j w) ⊆
      adaptedInfraredMomentumAnnulus d j :=
    jetWickAdaptedRunningMultiplier_support d j w _ _ _ r
  have hVs w : Function.support (V w) ⊆ adaptedInfraredMomentumAnnulus d j := by
    intro q hq
    by_contra h
    have h₀ r : criticalComplexShells d z r j w q = 0 :=
      Function.notMem_support.mp (fun hn => h (hgs r w hn))
    exact hq (by simp [V, g, g₀, h₀])
  have hbounds (G : Fin 2 → ℝ × ℝ → ℂ)
      (hG : ∀ w, ContDiff ℝ ∞ (shellRescaledMultiplier (G w) s) ∧
        ShellRescaledGevreyJets (G w) s A T)
      (hGs : ∀ w, Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus d j) :
      SourceRGShellBounds d j κ C γ G := by
    have hsm w := contDiff_of_shellRescaledMultiplier hs (hG w).1
    exact ⟨⟨hGs, hpair d j G (hinv i) hs₁ hsm hGs (fun w => (hG w).2)⟩,
      fun w => contDiff_infty.mp (hsm w)⟩
  have hfg := hbounds g (fun w => by
    unfold ShellRescaledGevreyJets
    rw [hfull w]
    exact (hj w).1) (hgs false)
  have hrg := hbounds g₀ (fun w => by
    unfold ShellRescaledGevreyJets
    rw [href w]
    exact (hj w).2.1) (hgs true)
  have hV := hbounds V (fun w => by
    unfold ShellRescaledGevreyJets
    rw [hmark w]
    exact (hj w).2.2) hVs
  have hcurv w q (hq : q ∈ criticalRescaledAnnulus d) :
      ‖normalizedRescaledDispersionRemainder d.shell j w q‖ ≤ E := by
    have hr := (criticalRescaledAnnulus_norm_le d hq).trans
      (mul_le_mul_of_nonneg_left (max_le_max (hinv i) le_rfl) (by norm_num))
    simpa using hjet i j w q hr 0
  have hn w q : ‖shellRescaledMultiplier (g w) s q‖ ≤ 5 := by
    rw [hfull w]
    exact complexRescaledRunningShell_norm_le d j w (z j) μ ((hz j).trans haq)
      (fun u hu => by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hcurv w u hu) hμ.le).trans hμE) q
  have hn₀ w q : ‖shellRescaledMultiplier (g₀ w) s q‖ ≤ 5 := by
    rw [href w]
    exact complexRescaledRunningShell_norm_le d j w (z j) 0 ((hz j).trans haq)
      (fun u _ => by simp) q
  exact ⟨hgram d j g κ C γ (hinv i) hn hfg, hgram d j g₀ κ C γ (hinv i) hn₀ hrg, hV, hμ, hμdec⟩

end TiltedIsing.Impl.RG
