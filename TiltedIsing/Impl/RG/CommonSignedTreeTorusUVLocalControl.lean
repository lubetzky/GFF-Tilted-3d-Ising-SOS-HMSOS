-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalCorrection
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVJetReserve
import Mathlib.Tactic

/-! # Smooth supported absorption at the first two cutoffs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Weak51
open scoped ContDiff Topology

/-- The absorbed correction is smooth and supported on the outer
annulus enlarged downwards to the inner plateau. Its pointwise bound
uses the same smallness cap as the two mode determinants. -/
theorem physicalTorusUVLocalCorrection_control_of_chartBounds
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (hsP : P.s0 = O.shell.dStar)
    (hparam : physicalChartParameterNorm P.y ≤ O.shell.dStar.val)
    (I E : ℝ) (hI : 0 < I) (hE : 0 ≤ E)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E)
    (hcapD : E * (2 * I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1 + 4 * I) * O.shell.dStar.val ≤ 1/16)
    (j w : Fin 2) :
    let s := O.shell.dStar.val
    let U := {q : ℝ × ℝ | s/4 ≤ momentumNorm (O.A q) ∧ momentumNorm (O.A q) ≤ 2*s}
    let g := physicalTorusUVLocalCorrection P O j w
    ContDiff ℝ ∞ g ∧ Function.support g ⊆ U ∧ (∀ q, ‖g q‖ ≤ 16 / s) ∧
      ∀ q ∈ U,
        let b := ((adaptedInfraredCutoff O 0 q -
          nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) q : ℝ) : ℂ)
        let a := if w = 0 then physicalDispersionJetPlus P q else physicalDispersionJetMinus P q
        s/16 ≤ ‖localDispersion O.shell w q + b * a‖ := by
  intro s U g
  let χ := adaptedInfraredCutoff O 0
  let ν := nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1)
  let B (q : ℝ × ℝ) := ((χ q - ν q : ℝ) : ℂ)
  let J (q : ℝ × ℝ) := if w = 0 then physicalDispersionJetPlus P q else physicalDispersionJetMinus P q
  let D := localDispersion O.shell w
  let H (q : ℝ × ℝ) := D q + B q * J q
  have hs : 0 < s := O.shell.dStar.property
  have hformula : g = fun q => B q / H q := rfl
  have hχ : ContDiff ℝ ∞ χ :=
    O.shell.chi_gevreyTwo.1.comp (O.A.contDiff.comp (contDiff_id.const_smul _))
  have hν : ContDiff ℝ ∞ ν := (nativeAdaptedInfraredCutoff_spec _ _).1
  have hB : ContDiff ℝ ∞ B := Complex.ofRealCLM.contDiff.comp (hχ.sub hν)
  have hJ : ContDiff ℝ ∞ J := by
    have hplus : ContDiff ℝ ∞ (physicalDispersionJetPlus P) := by
      have hfst : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.1 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp contDiff_fst
      have hsnd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.2 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp contDiff_snd
      exact (contDiff_const.add (contDiff_const.mul hfst)).add (contDiff_const.mul hsnd)
    by_cases h : w = 0
    · simpa only [J, h, ite_true] using hplus
    · have hminus : ContDiff ℝ ∞ (physicalDispersionJetMinus P) := by
        unfold physicalDispersionJetMinus
        change ContDiff ℝ ∞ (Complex.conjCLE ∘ physicalDispersionJetPlus P ∘ fun q : ℝ × ℝ => -q)
        exact Complex.conjCLE.contDiff.comp (hplus.comp contDiff_neg)
      simpa only [J, h, ite_false] using hminus
  have hD : ContDiff ℝ ∞ D := O.shell.D_gevreyTwo.1.comp (contDiff_const.add contDiff_id)
  have hH : ContDiff ℝ ∞ H := hD.add (hB.mul hJ)
  have hBnorm (q : ℝ × ℝ) : ‖B q‖ ≤ 1 := by
    obtain ⟨hc₀,hc₁⟩ : 0 ≤ χ q ∧ χ q ≤ 1 := infraredCutoff_value_bounds _ _
    obtain ⟨hn₀,hn₁⟩ : 0 ≤ ν q ∧ ν q ≤ 1 := nativeCutoff_bounds _ _ _
    change ‖((χ q - ν q : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsupp : Function.support B ⊆ U := by
    intro q hq
    have hh : χ q ≠ ν q := by
      intro he
      exact hq (by simp [B, he])
    exact cutoffDifference_window O j hh
  have hlow (q : ℝ × ℝ) (hq : q ∈ U) : s/16 ≤ ‖H q‖ := by
    have hlo : s / 4 ≤ momentumNorm (O.A q) := hq.1
    have hhi : momentumNorm (O.A q) ≤ 2*s := hq.2
    have hqnorm : ‖q‖ ≤ 2 * I * s := calc
      ‖q‖ = ‖O.A.symm (O.A q)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
      _ ≤ ‖O.A.symm.toContinuousLinearMap‖ * ‖O.A q‖ :=
        O.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ I * (2 * s) :=
        mul_le_mul hmap ((momentumProductNorm_le _).trans hhi) (norm_nonneg _) hI.le
      _ = _ := by ring
    have hterm : E * ‖q‖^2 ≤ s/8 := calc
      _ ≤ E * (2*I*s)^2 := by gcongr
      _ = (E * (2*I)^2 * s) * s := by ring
      _ ≤ (1/8) * s := mul_le_mul_of_nonneg_right hcapD hs.le
      _ = _ := by ring
    have hlin : s/8 ≤ ‖D q‖ := by
      have ht := infrared_quadratic_taylor_bound O.shell.D_gevreyTwo.1 E hE hderiv (O.shell.p w) q
      rw [O.shell.zero, sub_zero, (O.shell.hasDifferential _).fderiv] at ht
      change ‖D q - linearDispersion O.shell w q‖ ≤ _ at ht
      have h := norm_sub_le (D q) (D q - linearDispersion O.shell w q)
      rw [sub_sub_cancel, adaptedLinearDispersion_norm] at h
      linarith [ht.trans hterm]
    have hj : ‖J q‖ ≤ s/16 := calc
      _ ≤ (s + 2 * ‖q‖) * s := by
        obtain ⟨hplus,hminus⟩ := compensatingJet_norm_le P q s hparam
        rw [hsP] at hplus hminus
        dsimp only [J]
        split <;> assumption
      _ ≤ (s + 2 * (2*I*s)) * s := by gcongr
      _ = ((1+4*I)*s)*s := by ring
      _ ≤ (1/16)*s := mul_le_mul_of_nonneg_right hcapJ hs.le
      _ = _ := by ring
    have hb : ‖B q * J q‖ ≤ s/16 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hBnorm q)).trans hj
    have htriangle := norm_sub_le (H q) (B q * J q)
    change ‖D q + B q * J q - B q * J q‖ ≤ _ at htriangle
    rw [add_sub_cancel_right] at htriangle
    linarith
  have hcont : Continuous (fun q : ℝ × ℝ => momentumNorm (O.A q)) := by
    fun_prop [momentumNorm]
  have hclosed : IsClosed U :=
    (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  have hvanish (q : ℝ × ℝ) (hq : q ∉ U) : g q = 0 := by
    change B q / H q = 0
    rw [Function.notMem_support.mp (fun hf => hq (hsupp hf)), zero_div]
  refine ⟨?_, fun q hg => by_contradiction (fun hq => hg (hvanish q hq)), ?_, hlow⟩
  · rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ U
    · rw [hformula]
      simp only [div_eq_mul_inv]
      exact hB.contDiffAt.mul (hH.contDiffAt.inv (norm_pos_iff.mp
        ((div_pos hs (by norm_num : (0 : ℝ) < 16)).trans_le (hlow q hq))))
    · apply contDiff_const.contDiffAt.congr_of_eventuallyEq (f := fun _ : ℝ × ℝ => (0 : ℂ))
      filter_upwards [hclosed.isOpen_compl.mem_nhds hq] with x hx
      exact hvanish x hx
  · intro q
    by_cases hq : q ∈ U
    · rw [hformula, norm_div]
      calc
        _ ≤ 1 / (s/16) := div_le_div₀ (by norm_num) (hBnorm q)
          (div_pos hs (by norm_num)) (hlow q hq)
        _ = _ := by ring
    · rw [hvanish q hq, norm_zero]
      positivity

end TiltedIsing.Impl.RG.Packet3

