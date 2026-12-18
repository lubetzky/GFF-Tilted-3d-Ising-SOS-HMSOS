-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVSmoothMultiplier
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalJets
import TiltedIsing.Impl.RG.CoefficientRgScaledCompensatingJets
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVJetReserve
import Mathlib.Tactic

/-! # Factorial-square jets of the terminal shell-zero multiplier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Weak51
open scoped ContDiff

/-- The smooth terminal receiving symbol uses the same absorbed
correction as the original fast covariance. This identity extends across
zeros of the local dispersion with Lean's total division. -/
theorem physicalT3_terminalUVSmoothMultiplier_eq_absorbed
    (O : AdaptedInfraredCutoffData) (P : PhysicalDispersionSetup) (w : Fin 2)
    (q : ℝ × ℝ) (hJet : ‖physicalT3NativeUVJetCorrection O P w q‖ ≤ 1 / 2) :
    let χ := (adaptedInfraredCutoff O 0 q : ℂ)
    let a := if w = 0 then physicalDispersionJetPlus P q else physicalDispersionJetMinus P q
    χ / (1 + physicalT3NativeUVJetCorrection O P w q) =
      χ - χ * a * physicalTorusUVLocalCorrection P O 0 w q := by
  intro χ a
  let d := localDispersion O.shell w q
  let b := ((adaptedInfraredCutoff O 0 q - nativeAdaptedInfraredCutoff (movingNativeChart O) 0 q : ℝ) : ℂ)
  change χ / (1 + b / d * a) = χ - χ * a * (b / (d + b * a))
  by_cases hd : d = 0
  · simp only [hd, div_zero, zero_mul, add_zero, div_one, zero_add]
    by_cases hba : b * a = 0
    · simp [hba]
    · rcases mul_ne_zero_iff.mp hba with ⟨hb, _⟩
      exfalso
      have hmem := cutoffDifference_window O (0 : Fin 2) (q := q) (by
        intro he
        apply hb
        simp only [ite_true] at he
        simp [b, he])
      have hs : 0 < O.shell.dStar.val := O.shell.dStar.property
      have hqnorm : ‖q‖ ≤ 2 * O.shell.dStar.val * ‖O.A.symm.toContinuousLinearMap‖ := calc
        ‖q‖ = ‖O.A.symm (O.A q)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
        _ ≤ ‖O.A.symm.toContinuousLinearMap‖ * ‖O.A q‖ := O.A.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖O.A.symm.toContinuousLinearMap‖ * (2 * O.shell.dStar.val) :=
          mul_le_mul_of_nonneg_left ((momentumProductNorm_le _).trans hmem.2) (norm_nonneg _)
        _ = _ := mul_comm _ _
      have hq₀ : q ≠ 0 := by
        intro hq
        have hlo := hmem.1
        rw [hq, map_zero] at hlo
        have hs4 : 0 < O.shell.dStar.val / 4 := div_pos hs (by norm_num)
        exact hs4.not_ge (by simpa [momentumNorm] using hlo)
      have hrad := O.adapted_chart_margin.trans_le (by fin_cases w <;> simp :
        min (shellLocalRadius O.shell.toShellDispersionData 0)
          (shellLocalRadius O.shell.toShellDispersionData 1) ≤ shellLocalRadius O.shell.toShellDispersionData w)
      have hball : q ∈ Metric.ball (0 : ℝ × ℝ) (shellLocalRadius O.shell.toShellDispersionData w) := by
        simpa only [Metric.mem_ball, dist_zero_right] using hqnorm.trans_lt hrad
      obtain ⟨_, hc, hlow⟩ := shellLocalRadius_spec O.shell.toShellDispersionData w
      have hpos := (mul_pos hc ((norm_pos_iff.mpr hq₀).trans_le
        (momentumProductNorm_le q))).trans_le (hlow q hball).1
      exact (norm_pos_iff.mp hpos) hd
  · have he : 1 + b / d * a = (d + b * a) / d := by
      field_simp
    have hden : d + b * a ≠ 0 := by
      intro hz
      rw [hz, zero_div] at he
      change ‖b / d * a‖ ≤ 1 / 2 at hJet
      have hneg : b / d * a = -1 := eq_neg_of_add_eq_zero_right he
      rw [hneg, norm_neg, norm_one] at hJet
      norm_num at hJet
    rw [he]
    field_simp
    ring

/-- Uniform scale-one jets for the smooth terminal UV receiving symbol. -/
theorem physicalT3_terminalUVSmoothMultiplier_uniformJets_of_scaledHigherDerivatives
    {ι : Type*} (O : ι → AdaptedInfraredCutoffData) (P : ι → PhysicalDispersionSetup)
    (χ : ℝ × ℝ → ℝ) (hχ : IsGevreyTwo χ)
    (hprofile : ∀ i, (O i).shell.chi = χ)
    (hχsup : ∀ q, 2 ≤ momentumNorm q → χ q = 0)
    {I M E Q : ℝ} (hI : 0 < I) (hM : 0 < M) (hE : 0 < E) (hQ : 0 < Q)
    (hinv : ∀ i, ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hmap : ∀ i, ‖(O i).A.toContinuousLinearMap‖ ≤ M)
    (hP : ∀ i, (P i).s0 = (O i).shell.dStar)
    (hy : ∀ i, physicalChartParameterNorm (P i).y ≤ (O i).shell.dStar.val)
    (hsmall : ∀ i, (O i).shell.dStar.val ≤ 1 ∧
      (4*E) * (2*I)^2 * (O i).shell.dStar.val ≤ 1/8 ∧
      (1+4*I) * (O i).shell.dStar.val ≤ 1/16)
    (hD : ∀ i n q, ‖iteratedFDeriv ℝ (n+2) (O i).shell.D q‖ ≤
      E * (Q / (O i).shell.dStar.val)^n * (Nat.factorial (n+2) : ℝ)^2)
    (hJet : ∀ i w q, ‖physicalT3NativeUVJetCorrection (O i) (P i) w q‖ ≤ 1/2) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ i w q (a b : ℕ),
      ‖shellMultiPartial (fun u =>
        (adaptedInfraredCutoff (O i) 0 (infraredScale (O i).shell 0 • u) : ℂ) /
          (1 + physicalT3NativeUVJetCorrection (O i) (P i) w (infraredScale (O i).shell 0 • u)))
        (a,b) q‖ ≤ A * B ^ (a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
  obtain ⟨C,B,hC,hB,hχSmooth,hχJets⟩ :=
    uniformGevreyTwo_comp_linearMap (fun q => (χ q : ℂ)) (isGevreyTwo_ofReal hχ)
      (fun i => (O i).A.toContinuousLinearMap) M hM.le hmap
  obtain ⟨K,R,hK,hR,hKJets⟩ :=
    physicalTorusUVLocalCorrection_uniformJets_of_scaledHigherDerivatives O P χ hχ hprofile
      hχsup hI hM hE hQ hinv hmap hP hy hsmall hD 0
  let S i : ℝ := (O i).shell.dStar.val
  let v (i : ι) (w : Fin 2) : PhysicalChartParameter :=
    let y := (P i).y
    let t := ((S i : ℝ) : ℂ)⁻¹
    if w = 0 then (t*y.1,t*y.2.1,t*y.2.2)
    else (t*star y.1,-(t*star y.2.1),-(t*star y.2.2))
  have hv (i : ι) (w : Fin 2) : physicalChartParameterNorm (v i w) ≤ 1 := by
    have hs : 0 < S i := (O i).shell.dStar.property
    have hn : ((S i)⁻¹)*physicalChartParameterNorm (P i).y ≤ 1 := by
      exact (inv_mul_le_iff₀ hs).2 (by simpa only [mul_one, S] using hy i)
    have hnorm :
        physicalChartParameterNorm (v i w) = (S i)⁻¹ * physicalChartParameterNorm (P i).y := by
      unfold v physicalChartParameterNorm
      split <;>
        simp only [norm_mul, norm_neg, norm_star, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le] <;>
        rw [show (((S i)⁻¹ * ‖(P i).y.1‖)^2 + ((S i)⁻¹ * ‖(P i).y.2.1‖)^2 +
            ((S i)⁻¹ * ‖(P i).y.2.2‖)^2) = ((S i)⁻¹)^2 *
            (‖(P i).y.1‖^2 + ‖(P i).y.2.1‖^2 + ‖(P i).y.2.2‖^2) from by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hs.le)]
    exact hnorm.trans_le hn
  let J i w (q : ℝ × ℝ) := (χ ((O i).A q) : ℂ) *
    ((v i w).1 + (v i w).2.1 * (q.1 : ℂ) + (v i w).2.2 * (q.2 : ℂ))
  obtain ⟨L,U,hL,hU,hJS,hJJ⟩ := coefficientRgCompensatingJet_scaledGevrey
    (ι := ι × Fin 2) χ hχ (fun q hq => hχsup q hq.le) (fun i => (O i.1).A)
      hM hI (fun i => hmap i.1) (fun i => hinv i.1) (fun i => v i.1 i.2) (fun i => hv i.1 i.2)
  let W := max B (2 * max R U)
  refine ⟨C + L*K, W, by positivity, hB.trans_le (le_max_left ..), ?_⟩
  intro i w q m n
  let D := O i
  let s := S i
  have hs : 0 < s := D.shell.dStar.property
  have hs₁ : s ≤ 1 := (hsmall i).1
  let a (q : ℝ × ℝ) := if w = 0 then physicalDispersionJetPlus (P i) q else physicalDispersionJetMinus (P i) q
  have hAffine q : a (s • q) = (s : ℂ)^2 *
      ((v i w).1 + (v i w).2.1 * (q.1 : ℂ) + (v i w).2.2 * (q.2 : ℂ)) := by
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hscale : (P i).s0.val = s := congrArg Subtype.val (hP i)
    by_cases hw : w = 0
    · simp only [a, v, hw, ite_true, physicalDispersionJetPlus, hscale, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul]
      change _ = (s : ℂ)^2 * ((s : ℂ)⁻¹ * _ + (s : ℂ)⁻¹ * _ * _ + (s : ℂ)⁻¹ * _ * _)
      field_simp [hs0]
    · simp only [a, v, hw, ite_false, physicalDispersionJetMinus, physicalDispersionJetPlus, hscale,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
        star_add, star_mul, Complex.star_def, Complex.conj_ofReal, map_neg]
      change _ = (s : ℂ)^2 * ((s : ℂ)⁻¹ * _ + -((s : ℂ)⁻¹ * _) * _ + -((s : ℂ)⁻¹ * _) * _)
      field_simp [hs0]
  have hsEq : infraredScale D.shell 0 = s := by simp [infraredScale, D, s, S]
  let f (q : ℝ × ℝ) : ℂ := χ (D.A q)
  let g := shellRescaledMultiplier (physicalTorusUVLocalCorrection (P i) D 0 w) s
  have hχEq (q : ℝ × ℝ) : (adaptedInfraredCutoff D 0 (s • q) : ℂ) = f q := by
    simp [adaptedInfraredCutoff, hsEq, smul_smul, hs.ne', f, D, hprofile i]
  have he : (fun u =>
        (adaptedInfraredCutoff D 0 (infraredScale D.shell 0 • u) : ℂ) /
          (1 + physicalT3NativeUVJetCorrection D (P i) w (infraredScale D.shell 0 • u))) =
        fun u => f u + (-(s : ℂ)) * (J i w u * g u) := by
    funext u
    rw [hsEq, physicalT3_terminalUVSmoothMultiplier_eq_absorbed D (P i) w _
      (hJet i w _), hχEq]
    change f u - f u * a (s • u) * _ = _
    rw [hAffine]
    simp only [J, g, shellRescaledMultiplier, f, D]
    ring
  have h2 (q : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 D.shell.D q‖ ≤ 4*E := by
    have h := hD i 0 q
    norm_num at h ⊢
    linarith
  have hgs : ContDiff ℝ ∞ g := shellRescaledMultiplier_contDiff
    (physicalTorusUVLocalCorrection_control_of_chartBounds (P i) D
      (hP i) (hy i) I (4*E) hI (by positivity) (hinv i) h2 (hsmall i).2.1 (hsmall i).2.2 0 w).1 s
  have hjs : ContDiff ℝ ∞ (J i w) := hJS (i,w)
  have hfs : ContDiff ℝ ∞ f := hχSmooth i
  have hprod := shellMultiPartial_mul_gevreyTwo_bound isOpen_univ hjs.contDiffOn hgs.contDiffOn
    q (Set.mem_univ q) L K (max R U) hL.le hK.le (hR.le.trans (le_max_left ..))
    (fun a b => ((shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hjs.contDiffOn q
      (Set.mem_univ q) a b).trans (hJJ (i,w) (a+b) q)).trans (by gcongr; exact le_max_right ..))
    (fun a b => (by
      have h := hKJets i w q a b
      rw [hsEq] at h
      exact h.trans (by gcongr; exact le_max_left ..))) m n
  have hf := (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hfs.contDiffOn q
    (Set.mem_univ q) m n).trans (hχJets i (m+n) q)
  rw [show (fun u => (adaptedInfraredCutoff (O i) 0 (infraredScale (O i).shell 0 • u) : ℂ) /
    (1 + physicalT3NativeUVJetCorrection (O i) (P i) w (infraredScale (O i).shell 0 • u))) =
    _ from he, shellMultiPartial_add_const_mul hfs (hjs.mul hgs)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.le]
  calc
    _ ≤ C * W ^ (m+n) * (Nat.factorial (m+n) : ℝ)^2 +
        (L*K) * W ^ (m+n) * (Nat.factorial (m+n) : ℝ)^2 := by
      apply add_le_add (hf.trans (by gcongr; exact le_max_left ..))
      exact (mul_le_of_le_one_left (norm_nonneg _) hs₁).trans
        (hprod.trans (by gcongr; exact le_max_right ..))
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3
