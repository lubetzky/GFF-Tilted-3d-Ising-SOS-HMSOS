-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartShellDenominator
import all TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import all TiltedIsing.Impl.Reference.GMT17NativePlaneLine
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import all TiltedIsing.Impl.RG.CoefficientRgPhysicalMovingFastScaledJets
import TiltedIsing.Impl.RG.FirstIntegrationSymbolGevrey
import Mathlib.Tactic

/-! # Uniform Gevrey jets for the actual folded old-unit line

The scale-one cutoff functions are independent of the positive depth.
The sine denominator and the incoming dressing are inverted on the
closed support of the rescaled line. Outside it the whole multiplier
vanishes locally, so no derivative of a singular inverse is used.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG GMT17NativeShell
open scoped ContDiff Topology

private noncomputable def chartRescaledProfile (D : InfraredShellData) (u : ℝ × ℝ) : ℂ :=
  TiltedIsing.Impl.Reference.GMT17NativeShell.cutoff 0 (chartRescaledPhysicalMap D u)

private noncomputable def chartRescaledBand (D : InfraredShellData) (u : ℝ × ℝ) : ℂ :=
  TiltedIsing.Impl.Reference.GMT17NativeShell.shell 0 (chartRescaledPhysicalMap D u)

private theorem chartRescaledProfile_eq (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (q : ℝ × ℝ) :
    chartRescaledProfile D q =
      (cutoffLift j (GMT17NativeShell.radius j • chartRescaledPhysicalMap D q) : ℂ) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  let r := GMT17NativeShell.radius (n + 1)
  have hr : 0 < r := by dsimp [r, GMT17NativeShell.radius]; positivity
  simp only [chartRescaledProfile, cutoffLift, GMT17NativeShell.cutoff, pow_zero, one_mul]
  simp only [Prod.smul_def, smul_eq_mul]
  rw [momentumNorm_scale _ _ hr]
  have hm : (2 : ℝ) ^ (n + 1) * r = 1 := mul_inv_cancel₀ (by positivity)
  rw [← mul_assoc, hm, one_mul]

private theorem chartRescaledBand_eq (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (q : ℝ × ℝ) :
    chartRescaledBand D q =
      (shellLift j (GMT17NativeShell.radius j • chartRescaledPhysicalMap D q) : ℂ) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [shellLift_rescale]
  rfl

private theorem chartRescaledProfile_gevrey (D : InfraredShellData) :
    IsGevreyTwo (chartRescaledProfile D) :=
  isGevreyTwo_comp_continuousLinearMap _ (isGevreyTwo_ofReal (radialCutoff_gevrey 0)) _

private theorem chartRescaledBand_gevrey (D : InfraredShellData) :
    IsGevreyTwo (chartRescaledBand D) := by
  obtain ⟨hs, A, B, hA, hB, h⟩ := rescaledShell_gevrey
  have hb : IsGevreyTwo (rescaledShell 1) := ⟨hs 1, A, B, hA, hB, h 1⟩
  exact isGevreyTwo_comp_continuousLinearMap _ (isGevreyTwo_ofReal hb) _

private noncomputable def chartRescaledPhaseMap (D : InfraredShellData) (j : ℕ) :
    (ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.I • ((GMT17NativeShell.radius j) •
    (Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (chartRescaledPhysicalMap D))))

private theorem chartRescaledPhaseMap_apply (D : InfraredShellData) (j : ℕ) (q : ℝ × ℝ) :
    chartRescaledPhaseMap D j q =
      (((GMT17NativeShell.radius j • chartRescaledPhysicalMap D q).1 : ℝ) : ℂ) * Complex.I := by
  simp [chartRescaledPhaseMap, Prod.smul_def, smul_eq_mul, mul_comm]

private theorem chartRescaledPhaseMap_re (D : InfraredShellData) (j : ℕ) (q : ℝ × ℝ) :
    (chartRescaledPhaseMap D j q).re = 0 := by
  rw [chartRescaledPhaseMap_apply]
  simp [Complex.mul_re]

private theorem chartRescaledPhase_gevrey (D : InfraredShellData) :
    ∃ B : ℝ, 0 < B ∧ ∀ j q a b,
      ‖shellMultiPartial (fun u => Complex.exp (chartRescaledPhaseMap D j u)) (a, b) q‖ ≤
        B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  let T := Complex.ofRealCLM.comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (chartRescaledPhysicalMap D))
  let B := max ‖T‖ 1
  refine ⟨B, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro j q a b
  have hf := (firstIntegration_phase_isGevreyTwo
    (chartRescaledPhaseMap D j) (chartRescaledPhaseMap_re D j)).1
  have hR : GMT17NativeShell.radius j ≤ 1 := by
    unfold GMT17NativeShell.radius
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hR₀ : 0 ≤ GMT17NativeShell.radius j := by unfold GMT17NativeShell.radius; positivity
  have hT : ‖chartRescaledPhaseMap D j‖ ≤ B := by
    change ‖Complex.I • (GMT17NativeShell.radius j • T)‖ ≤ B
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs, abs_of_nonneg hR₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) hR).trans (le_max_left _ _)
  refine (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hf.contDiffOn
    q (Set.mem_univ _) a b).trans ?_
  refine (firstIntegration_phase_iteratedFDeriv_bound _ (chartRescaledPhaseMap_re D j)
    (a + b) q).trans ?_
  have hfac : (1 : ℝ) ≤ ((a + b).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (a + b)
  exact (pow_le_pow_left₀ (norm_nonneg _) hT _).trans
    (le_mul_of_one_le_right (by positivity) (by nlinarith))

private theorem chartRescaledDressing_inverse_jets (D : InfraredShellData) :
    ∃ B : ℝ, 0 < B ∧ ∀ {z : ℂ}, ‖z‖ ≤ 1 / 2 → ∀ q a b,
      ‖shellMultiPartial (fun u => (1 + z * chartRescaledProfile D u)⁻¹) (a, b) q‖ ≤
        2 * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨hχ, A, B, hA, hB, hχjet⟩ := chartRescaledProfile_gevrey D
  refine ⟨4 * B * (1 + 2 * (1 + A)), by positivity, ?_⟩
  intro z hz q a b
  let P := chartRescaledProfile D
  let f (u : ℝ × ℝ) := (1 : ℂ) + z * P u
  have hf : ContDiff ℝ ∞ f := contDiff_const.add (contDiff_const.mul hχ)
  have hlow (u : ℝ × ℝ) : 1 / 2 ≤ ‖f u‖ := by
    have h := chartDressing_norm_lower hz 1 (GMT17NativeShell.radius 1 • chartRescaledPhysicalMap D u)
    rwa [← chartRescaledProfile_eq D (show 1 ≤ 1 by rfl) u] at h
  have hnonzero (u : ℝ × ℝ) : f u ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hlow u))
  have he := shellMultiPartial_inverse_gevreyTwo isOpen_univ hf.contDiffOn
    (fun u _ => hnonzero u) q (Set.mem_univ q) (1 / 2) (1 + A) B
    (by norm_num) (by positivity) hB (hlow q)
  refine (he ?_ a b).trans_eq (by norm_num)
  intro k l
  unfold f
  rw [shellMultiPartial_add_const_mul contDiff_const hχ]
  have hz' : ‖z‖ ≤ 1 := hz.trans (by norm_num)
  have hP := shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hχ.contDiffOn
    q (Set.mem_univ _) k l
  by_cases hkl : k + l = 0
  · have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst k l
    have h := hP.trans (hχjet 0 q)
    simp only [Nat.add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] at h ⊢
    refine (norm_add_le _ _).trans ?_
    rw [show shellMultiPartial (fun _ : ℝ × ℝ => (1 : ℂ)) (0, 0) q = 1 by rfl,
      norm_one, norm_mul]
    linarith only [(mul_le_of_le_one_left (norm_nonneg _) hz').trans h]
  · rw [congrFun (shellMultiPartial_const k l 1 (by omega)) q, zero_add, norm_mul]
    refine ((mul_le_of_le_one_left (norm_nonneg _) hz').trans
      (hP.trans (hχjet (k + l) q))).trans ?_
    gcongr
    linarith

private theorem chartRescaledOldUnit_eq (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (w : Fin 2) (q : ℝ × ℝ) :
    shellRescaledMultiplier (chartOldUnitMultiplier j z w) (infraredScale D j) q =
      (D.dStar.val / 2 : ℂ) *
        ((Complex.exp (chartRescaledPhaseMap D j q) * chartRescaledBand D q) *
        ((1 + z * chartRescaledProfile D q)⁻¹ * (chartNormalizedSineDenominator D j w q)⁻¹)) := by
  let r := GMT17NativeShell.radius j
  let p := r • chartRescaledPhysicalMap D q
  have hs : (infraredScale D j : ℂ) = (D.dStar.val : ℂ) * (r : ℂ) := by
    norm_cast
  have hz₁ : 1 + z ≠ 0 := one_add_ne_zero_of_small hz
  simp only [shellRescaledMultiplier, hs, chartOldUnitMultiplier, chartCellMultiplier,
    chartRescaledPhysicalMap_scale, covarianceLift,
    chartRescaledProfile_eq D hj, chartRescaledBand_eq D hj, chartRescaledPhaseMap_apply,
    chartNormalizedSineDenominator, div_eq_mul_inv, mul_inv_rev, inv_inv]
  rw [show ((↑(D.dStar.val) : ℂ) * (r : ℂ)) = (D.dStar.val : ℂ) * (r : ℂ) from rfl]
  calc
    _ = (1 + z) * (1 + z)⁻¹ *
      ((↑(D.dStar.val) / 2 : ℂ) *
        ((Complex.exp ((p.1 : ℂ) * Complex.I) * (shellLift j p : ℂ)) *
          ((1 + z * (cutoffLift j p : ℂ))⁻¹ *
            (dirac (plusChirality (chartFirstMajorana w)) (sineMomentum p))⁻¹ * (r : ℂ)))) := by
      simp only [div_eq_mul_inv, p, r]
      ring
    _ = _ := by rw [mul_inv_cancel₀ hz₁, one_mul]; dsimp only [p, r]; ring

/-- Uniform mixed-derivative bounds of Gevrey order two for the full
dressed multiplier in the same shell units as the cell norm. -/
theorem chartOldUnitMultiplier_rescaled_jets (D : InfraredShellData) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ {j : ℕ}, 1 ≤ j → ∀ {z : ℂ}, ‖z‖ ≤ 1 / 2 →
      ∀ w, ShellRescaledGevreyJets (chartOldUnitMultiplier j z w) (infraredScale D j) A B := by
  obtain ⟨hband, C, R₀, hC, hR₀, hbandjet⟩ := chartRescaledBand_gevrey D
  obtain ⟨R₁, hR₁, hphasejet⟩ := chartRescaledPhase_gevrey D
  obtain ⟨R₂, hR₂, hdressingjet⟩ := chartRescaledDressing_inverse_jets D
  obtain ⟨E, R₃, hE, hR₃, hsinejet⟩ := chartNormalizedSineDenominator_inverse_jets D
  let R := max (max R₀ R₁) (max R₂ R₃)
  let A := (D.dStar.val / 2) * (C * (2 * E))
  have hR : 0 < R := hR₀.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hA : 0 < A := mul_pos (half_pos D.dStar.property) (by positivity)
  refine ⟨A, 4 * R, hA, by positivity, ?_⟩
  intro j hj z hz w q a b
  let F := shellRescaledMultiplier (chartOldUnitMultiplier j z w) (infraredScale D j)
  change ‖shellMultiPartial F (a, b) q‖ ≤ _
  by_cases hq : q ∈ tsupport F
  · let S := chartNormalizedSineDenominator D j w
    have hsm := chartNormalizedSineDenominator_contDiff D j w
    have hS : 1 / 3 ≤ ‖S q‖ := by
      apply closure_minimal _ (isClosed_le continuous_const hsm.continuous.norm) hq
      intro u hu
      have hnonzero : shellLift j (GMT17NativeShell.radius j • chartRescaledPhysicalMap D u) ≠ 0 := by
        intro hzero
        apply hu
        change shellRescaledMultiplier (chartOldUnitMultiplier j z w) (infraredScale D j) u = 0
        rw [chartRescaledOldUnit_eq D hj hz, chartRescaledBand_eq D hj, hzero]
        simp
      exact chartNormalizedSineDenominator_norm_lower D hj w u hnonzero
    have hqR : ‖q‖ ≤ chartInnerLineRadius D := by
      have hclosed := closure_minimal (chartOldUnitMultiplier_rescaled_support D hj z w)
        Metric.isClosed_closedBall hq
      simpa only [Metric.mem_closedBall, dist_zero_right] using hclosed
    let U := {u | S u ≠ 0}
    have hU : IsOpen U := isOpen_ne_fun hsm.continuous continuous_const
    have hqU : q ∈ U := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hS)
    let P (u : ℝ × ℝ) := Complex.exp (chartRescaledPhaseMap D j u)
    let Z (u : ℝ × ℝ) := (1 + z * chartRescaledProfile D u)⁻¹
    have hP : ContDiff ℝ ∞ P :=
      (firstIntegration_phase_isGevreyTwo _ (chartRescaledPhaseMap_re D j)).1
    have hZ : ContDiff ℝ ∞ Z := by
      refine (contDiff_const.add (contDiff_const.mul (chartRescaledProfile_gevrey D).1)).inv ?_
      intro u
      have hn := chartDressing_norm_lower hz 1
        (GMT17NativeShell.radius 1 • chartRescaledPhysicalMap D u)
      rw [← chartRescaledProfile_eq D (show 1 ≤ 1 by rfl)] at hn
      exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hn)
    have hSinv : ContDiffOn ℝ ∞ (fun u => (S u)⁻¹) U :=
      hsm.contDiffOn.inv (fun _ hu => hu)
    have hmono {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hBR : B ≤ R)
        {k : ℕ} : M * B ^ k * (k.factorial : ℝ) ^ 2 ≤ M * R ^ k * (k.factorial : ℝ) ^ 2 := by
      gcongr
    have hnum : ∀ i k, ‖shellMultiPartial (fun u => P u * chartRescaledBand D u) (i, k) q‖ ≤
        C * (2 * R) ^ (i + k) * ((i + k).factorial : ℝ) ^ 2 := by
      intro i k
      have h := shellMultiPartial_mul_gevreyTwo_bound hU hP.contDiffOn hband.contDiffOn
        q hqU 1 C R (by norm_num) hC.le hR.le
        (fun i k => (hphasejet j q i k).trans_eq (by ring) |>.trans
          (hmono (by norm_num) hR₁.le ((le_max_right _ _).trans (le_max_left _ _))))
        (fun i k => ((shellMultiPartial_norm_le_iteratedFDeriv hU hband.contDiffOn q hqU i k).trans
          (hbandjet _ q)).trans (hmono hC.le hR₀.le ((le_max_left _ _).trans (le_max_left _ _))))
        i k
      simpa only [one_mul] using h
    have hden : ∀ i k, ‖shellMultiPartial (fun u => Z u * (S u)⁻¹) (i, k) q‖ ≤
        (2 * E) * (2 * R) ^ (i + k) * ((i + k).factorial : ℝ) ^ 2 := by
      intro i k
      exact shellMultiPartial_mul_gevreyTwo_bound hU hZ.contDiffOn hSinv q hqU 2 E R
        (by norm_num) hE.le hR.le
        (fun i k => (hdressingjet hz q i k).trans
          (hmono (by norm_num) hR₂.le ((le_max_left _ _).trans (le_max_right _ _))))
        (fun i k => (hsinejet j w q hqR hS i k).trans
          (hmono hE.le hR₃.le ((le_max_right _ _).trans (le_max_right _ _)))) i k
    let G (u : ℝ × ℝ) := (P u * chartRescaledBand D u) * (Z u * (S u)⁻¹)
    have hG := shellMultiPartial_mul_gevreyTwo_bound hU
      ((hP.mul hband).contDiffOn) (hZ.contDiffOn.mul hSinv) q hqU C (2 * E)
      (2 * R) hC.le (by positivity) (by positivity) hnum hden a b
    have hGdiff : ContDiff ℝ ∞ G := by
      have h : G = fun u => (D.dStar.val / 2 : ℂ)⁻¹ * F u := by
        ext u
        rw [show F u = _ from chartRescaledOldUnit_eq D hj hz w u, ← mul_assoc,
          inv_mul_cancel₀ (by exact_mod_cast (half_pos D.dStar.property).ne'), one_mul]
      rw [h]
      exact contDiff_const.mul (shellRescaledMultiplier_contDiff
        (chartOldUnitMultiplier_contDiff j (hz.trans_lt (by norm_num)) w) _)
    rw [show F = _ from funext (chartRescaledOldUnit_eq D hj hz w),
      shellMultiPartial_const_mul hGdiff, norm_mul]
    rw [show ‖(D.dStar.val / 2 : ℂ)‖ = D.dStar.val / 2 by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos D.dStar.property)]]
    exact (mul_le_mul_of_nonneg_left hG (half_pos D.dStar.property).le).trans_eq (by dsimp [A]; ring)
  · rw [shellMultiPartial_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hq) a b]
    have hz₀ : shellMultiPartial (0 : ℝ × ℝ → ℂ) (a, b) q = 0 := by
      by_cases hab : a + b = 0
      · have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst a b
        rfl
      · exact congrFun (shellMultiPartial_const a b 0 (by omega)) q
    rw [hz₀, norm_zero]
    positivity

end TiltedIsing.Impl.Reference.GMT17Native
