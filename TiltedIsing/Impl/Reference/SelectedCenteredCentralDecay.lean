-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredRestoredLine
import all TiltedIsing.Impl.Reference.SelectedCenteredLine
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.ContinuumTorusEnvelope
import TiltedIsing.Impl.Reference.SelectedCenteredRestoredHaar
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import Mathlib.Tactic

/-! # Central-cell domination of the signed centered pencil -/

public section

open Filter
open scoped Topology ContDiff

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- At a fixed receiving shell and fixed source displacement the exact
centered covariance admits a common integrable spatial envelope in
the restored length units, uniformly for large periods. The finite
zero-mode subtraction is kept in its Fourier multiplier. -/
theorem nativeCenteredRetainedProbe_contract_central_decay
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ) :
    ∃ B a : ℝ, 0 < B ∧ 0 < a ∧ ∀ᶠ L : ℝ in atTop,
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      let s := c/2
      let T := s*L
      let amp : ℂ := (Real.sqrt (s^3 * Q.sqrtDisc) : ℂ)⁻¹
      ∀ (χ ψ : Bool) (u v : ℝ × ℝ), ‖v-u‖ ≤ T/2 →
        ‖∑ i, packet7C3RetainedPositionProbe c L T amp (χ,true) u (phiIdx i false) *
          (nativeReceivingCovariance D g L j i *
            (1 + τ * nativeCenteredCovarianceDirection D g w L j x i)) *
          packet7C3RetainedPositionProbe c L T amp (ψ,false) v (phiIdx i true)‖ ≤
          B * Real.exp (-a * √‖v-u‖) := by
  let Q := packet7C3Parameters D
  let c := packet7InitialRadius D
  let s := c/2
  let r := ((2 : ℝ)^j)⁻¹
  let z := nativeStepRatio D g j
  let X := ‖x.1‖ + ‖x.2‖
  have hc : 0 < c := packet7Radius_pos D
  have hs : 0 < s := half_pos hc
  have hr : 0 < r := by dsimp only [r]; positivity
  obtain ⟨B₀, a₀, hB₀, ha₀, H₀⟩ := absorbedTorusShell_central_decay Q hc
  obtain ⟨B₁, a₁, hB₁, ha₁, H₁⟩ := absorbedPlanarShell_centeredMark_decay Q Q.sqrtDisc_pos
  let C := B₁ * (c*r*X) * Real.exp (a₁ * √(c*r*X))
  let C₁ := C * (16 * (1 + 40320 / (a₁/2)^8)) * 17^2
  let a := min (a₀ * √(r*s⁻¹)) ((a₁/2) * √(c*r*s⁻¹))
  have hC : 0 ≤ C := by dsimp only [C, X]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  refine ⟨Q.sqrtDisc/s * (B₀*r + ‖τ‖*C₁), a, by positivity [Q.sqrtDisc_pos], ha, ?_⟩
  have hp : ∀ᶠ L : ℝ in atTop, ‖adaptedMode L (0,0)‖ ≤ c*r := by
    have ht : Tendsto (fun L : ℝ => adaptedMode L (0,0)) atTop (𝓝 0) := by
      have h : Tendsto (fun L : ℝ => 2 * Real.pi / L * (1/2 : ℝ)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := 2 * Real.pi)).div_atTop
          (tendsto_id (α := ℝ))).mul_const (1/2 : ℝ)
      change Tendsto (fun L : ℝ => adaptedMode L (0,0)) atTop (𝓝 ((0 : ℝ), (0 : ℝ)))
      simpa only [adaptedMode, Int.cast_zero, zero_add] using h.prodMk_nhds h
    exact ht.norm.eventually_le_const (by simpa using mul_pos hc hr)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 / r),
    eventually_ge_atTop (1 / (c*r)), hp] with L hL hL₀ hL₁ hp
  dsimp only
  intro χ ψ u v hv
  let k : ℤˣ := if χ then 1 else -1
  let p := adaptedMode L (0,0)
  let F := Q.shellMultiplier c j z k
  let M (q : ℝ × ℝ) := F q^2 * (sourceBilinearPhase q q x - sourceBilinearPhase p p x)
  let y := s⁻¹ • (v-u)
  have hy : ‖y‖ = s⁻¹ * ‖v-u‖ := by simp [y, norm_smul, Real.norm_eq_abs, hs.le]
  have hcell : ‖y‖ ≤ L/2 := by
    rw [hy, inv_mul_le_iff₀ hs]
    simpa only [mul_div_assoc] using hv
  have hphase : ContDiff ℝ ∞ (fun q => sourceBilinearPhase q q x - sourceBilinearPhase p p x) := by
    have h (q : ℝ × ℝ) : sourceBilinearPhase q q x =
        Complex.exp (Complex.I * (momentumPairingCLM (x.1 - x.2) q : ℂ)) := by
      rw [bilinearPhase_diagonal, momentumPairingCLM_apply]
      congr 2
      simp [momentumPairing, mul_comm]
    simp_rw [h]
    exact (Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (momentumPairingCLM (x.1 - x.2)).contDiff))).sub contDiff_const
  have hM : ContDiff ℝ ∞ M :=
    ((Q.contDiff_shellMultiplier c hc j (hz.trans_lt (by norm_num)) k).pow 2).mul hphase
  have hzero (q : ℝ × ℝ) (hq : c ≤ planeNorm q) : M q = 0 := by
    simp [M, F, Q.shellMultiplier_eq_zero_of_le c hc j z k hq]
  have ho : ‖torusProbeKernel c L F y‖ ≤ B₀*r * Real.exp (-a * √‖v-u‖) := by
    refine (H₀ j z hz k L y ?_ hcell).trans ?_
    · simpa only [mul_comm] using (div_le_iff₀ hr).mp hL₀
    rw [hy, ← mul_assoc r, Real.sqrt_mul (by positivity : 0 ≤ r*s⁻¹)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have he : a ≤ a₀ * √(r*s⁻¹) := min_le_left _ _
    nlinarith only [mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg ‖v-u‖)]
  have hm : ‖torusProbeKernel c L M y‖ ≤ C₁ * Real.exp (-a * √‖v-u‖) := by
    refine (torusProbeKernel_central_decay_of_planar hc (mul_pos hc hr) hC ha₁ M hM hzero
      (fun y => H₁ Q rfl le_rfl hc j z hz k p y x hp) ?_ hcell).trans ?_
    · simpa only [mul_comm] using (div_le_iff₀ (mul_pos hc hr)).mp hL₁
    rw [hy, ← mul_assoc (c*r), Real.sqrt_mul (by positivity : 0 ≤ c*r*s⁻¹)]
    change C₁ * _ ≤ _
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁
    have he : a ≤ (a₁/2) * √(c*r*s⁻¹) := min_le_right _ _
    nlinarith only [mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg ‖v-u‖)]
  have hline := nativeCenteredRetainedProbe_contract D g w hL j x τ χ ψ u v
  dsimp only at hline
  rw [hline]
  by_cases hχ : χ = ψ
  · rw [if_pos hχ]
    let b : ℂ := if k = w then τ else 0
    have hForm : torusProbeKernel c L (fun q => F q + τ * (if k = w then M q else 0)) y =
        torusProbeKernel c L F y + b * torusProbeKernel c L M y := by
      by_cases h : k = w
      · simp only [h, ite_true, b, torusProbeKernel, add_mul, mul_assoc, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        ring
      · simp [h, b]
    change ‖-(Q.sqrtDisc : ℂ)/(s : ℂ) *
      torusProbeKernel c L (fun q => F q + τ * (if k = w then M q else 0)) y‖ ≤ _
    rw [hForm, norm_mul, norm_div, norm_neg, Complex.norm_of_nonneg Q.sqrtDisc_pos.le,
      Complex.norm_of_nonneg hs.le]
    have hb : ‖b‖ ≤ ‖τ‖ := by dsimp only [b]; split_ifs <;> simp
    calc
      _ ≤ Q.sqrtDisc/s * (‖torusProbeKernel c L F y‖ + ‖b‖ * ‖torusProbeKernel c L M y‖) := by
        rw [← norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity [Q.sqrtDisc_pos])
      _ ≤ Q.sqrtDisc/s * (B₀*r * Real.exp (-a * √‖v-u‖) +
          ‖τ‖ * (C₁ * Real.exp (-a * √‖v-u‖))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ho ?_) (div_nonneg Q.sqrtDisc_pos.le hs.le)
        exact mul_le_mul hb hm (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  · rw [if_neg hχ, norm_zero]
    positivity [Q.sqrtDisc_pos]

/-- The same domination evaluated on every torus displacement, with
the norm taken on its central representative. This applies to the
unselected entries of the residual matrix as well as the tree lines. -/
theorem nativeCenteredRetainedProbe_contract_torus_decay
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ) :
    ∃ B a : ℝ, 0 < B ∧ 0 < a ∧ ∀ᶠ L : ℝ in atTop,
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      let s := c/2
      let T := s*L
      let amp : ℂ := (Real.sqrt (s^3 * Q.sqrtDisc) : ℂ)⁻¹
      ∀ [Fact (0 < T)] (χ ψ : Bool) (u v : ℝ × ℝ),
        ‖∑ i, packet7C3RetainedPositionProbe c L T amp (χ,true) u (phiIdx i false) *
          (nativeReceivingCovariance D g L j i *
            (1 + τ * nativeCenteredCovarianceDirection D g w L j x i)) *
          packet7C3RetainedPositionProbe c L T amp (ψ,false) v (phiIdx i true)‖ ≤
          B * Real.exp (-a * √‖referenceUV_squareCellLift T
            (referenceUV_toSquareTorus T (v-u))‖) := by
  obtain ⟨B, a, hB, ha, H⟩ := nativeCenteredRetainedProbe_contract_central_decay D g w j hz x τ
  refine ⟨B, a, hB, ha, ?_⟩
  filter_upwards [H, eventually_gt_atTop (0 : ℝ)] with L H hL
  intro Q c s T amp _ χ ψ u v
  let z := referenceUV_squareCellLift T (referenceUV_toSquareTorus T (v-u))
  have hz : ‖z‖ ≤ T/2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      referenceUV_squareCellLift_mem_closedBall T (referenceUV_toSquareTorus T (v-u))
  have h := H χ ψ 0 z (by simpa only [sub_zero] using hz)
  have h₀ := nativeCenteredRetainedProbe_contract D g w hL j x τ χ ψ 0 z
  have h₁ := nativeCenteredRetainedProbe_contract D g w hL j x τ χ ψ u v
  dsimp only at h₀ h₁ h
  rw [h₀, sub_zero] at h
  rw [h₁]
  change _ ≤ B * Real.exp (-a * √‖z‖)
  by_cases hχ : χ = ψ
  · simp only [hχ, ite_true, norm_mul] at h ⊢
    have hs : 0 < s := half_pos (packet7Radius_pos D)
    have hc : 2*s = c := by dsimp only [s]; ring
    have hq := nativeCenteredRestoredSample_norm_cellLift hs hL
      (fun p =>
        let z := nativeStepRatio D g j
        let k : ℤˣ := if ψ then 1 else -1
        let f := Q.shellMultiplier c j z k p
        let p₀ := adaptedMode L (0,0)
        f + τ * (if k = w then f^2 *
          (sourceBilinearPhase p p x - sourceBilinearPhase p₀ p₀ x) else 0)) (v-u)
    rw [hc] at hq
    rw [← hq]
    exact h
  · simp only [hχ, ite_false] at h ⊢
    exact h

end TiltedIsing.Impl.Reference.Packet7R1
