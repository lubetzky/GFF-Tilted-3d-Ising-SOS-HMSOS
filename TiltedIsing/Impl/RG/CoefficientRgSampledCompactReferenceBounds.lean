-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledUniformSmallOuterShells
public import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import all TiltedIsing.Impl.RG.CoefficientRgCompactPhysicalS2
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Common sampled reference constants on the compact physical adapter -/

public section

namespace TiltedIsing.Impl.RG

open Dimers

/-- The compact support bound fixes the reference calculus, kinetic lower
bound and absolute determinant bounds before any weight or chart point.
The reference shells cover the entire scalar interval used in the
complex argument (the proof of Lemma 5.22 [`lem:reference-history-derivatives`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgSampledCompactReferenceShells_of_supportBound
    (support : ℝ) (hSupport : 0 < support) :
    ∃ (C : JetFlowConstants) (S m d Dmax : ℝ),
      0 < S ∧ 0 < m ∧ 0 < d ∧ 0 < Dmax ∧
      @JetFlowCalculusBounds coefficientRgReferenceSampler C ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart = kasteleynFamilyChart w →
        firstStepFamilyMovingSupportConstant F.source ≤ support → F.s₀.val ≤ S →
        ∀ (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData),
          S2PhysicalChart F y D →
          D.shell.chi = honeycombShellCutoff ∧
          m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ∧
          d ≤ |LinearMap.det D.A.toLinearEquiv.toLinearMap| ∧
          |LinearMap.det D.A.toLinearEquiv.toLinearMap| ≤ Dmax ∧
          ∀ (z : ℕ → ℂ) j, ‖z j‖ ≤ 1 / 96 →
            SourceRGShellBounds D j C.κ C.c₁ C.cΓ (criticalComplexShells D z true j) := by
  obtain ⟨I, M, _, S, _, _, _, hI, hM, _, hS, _, _, _, hChart⟩ :=
    coefficientRgSampledPhysicalShells_of_supportBound support hSupport
  let X := {t : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
    t.2.1.source.chart = kasteleynFamilyChart t.1 ∧
    firstStepFamilyMovingSupportConstant t.2.1.source ≤ support ∧ t.2.1.s₀.val ≤ S ∧
    S2PhysicalChart t.2.1 t.2.2.1 t.2.2.2}
  let D (t : X) := t.val.2.2.2
  have hD (t : X) : S2PhysicalChart t.val.2.1 t.val.2.2.1 (D t) := t.property.2.2.2
  have hχ (t : X) : (D t).shell.chi = honeycombShellCutoff := by
    rw [funext (hD t).2.2.2.2.2]
    change t.val.2.1.source.chart.chi = _
    rw [t.property.1]
    rfl
  have hn (t : X) := hChart t.val.1 t.val.2.1 t.property.1 t.property.2.1 t.property.2.2.1
    t.val.2.2.1 (D t) t.property.2.2.2
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, hShell⟩ :=
    coefficientRgComplexReferenceShellBounds_uniform_of_chart D honeycombShellCutoff
      honeycombShellCutoff_gevreyTwo hχ M I S hM hI hS (fun t => (hn t).2.1) (fun t => (hn t).1)
      (fun t => by rw [(hD t).1]; exact t.property.2.2.1)
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨κ₀, hκ₀, chooseC⟩ := jetFlow_choose_calculus_constants
  obtain ⟨C, hCκ, hC₁, hCΓ, hC⟩ :=
    chooseC ⟨min κ₀ κ, lt_min hκ₀ hκ⟩ (min_le_left _ _) c₁ cΓ hc₁ hcΓ
  refine ⟨C, S, I⁻¹, (2 * I ^ 2)⁻¹, 2 * M ^ 2, hS, inv_pos.mpr hI, by positivity, by positivity,
    hC, ?_⟩
  intro w F hw hF hs y D' hD
  let t : X := ⟨⟨w, F, y, D'⟩, hw, hF, hs, hD⟩
  have hlow : I⁻¹ ≤ ‖linearDispersion D'.shell 0 (jetMomentumBasis 0)‖ := by
    let q := jetMomentumBasis 0
    have hq : ‖q‖ = 1 := by simp [q, jetMomentumBasis, Prod.norm_def]
    have h := D'.A.symm.toContinuousLinearMap.le_opNorm (D'.A q)
    change ‖D'.A.symm (D'.A q)‖ ≤ ‖D'.A.symm.toContinuousLinearMap‖ * ‖D'.A q‖ at h
    rw [D'.A.symm_apply_apply, hq] at h
    rw [adaptedLinearDispersion_norm, ← one_div, div_le_iff₀ hI, mul_comm _ I]
    exact h.trans (mul_le_mul (hn t).1 (momentumProductNorm_le _) (norm_nonneg _) hI.le)
  refine ⟨hχ t, hlow, coefficientRgAdaptedChart_det_lower_of_inverseNorm D' hI (hn t).1,
    coefficientRgAdaptedChart_det_upper_of_norm D' hM.le (hn t).2.1, ?_⟩
  intro z j hz
  obtain ⟨⟨hSupp, ⟨T⟩⟩, hSmooth⟩ := hShell t z j hz
  rw [hC₁, hCΓ]
  exact ⟨⟨hSupp, coefficientRgReferenceTreeControl_of_smallerWeight T C.κ_pos.le
    (hCκ.trans_le (min_le_right _ _))⟩, hSmooth⟩

/-- Uniform flat cancellation and a uniform second-derivative bound give
the terminal-history difference with a constant independent of the
chart. The difference step uses a shell-dependent increment of size
`ε * 2 ^ (-j/4)` inside the common interval (§5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgSampledFlatDifference_of_commonDerivatives
    {X : Type*} (f : X → ℕ → ℝ → ℝ) {K M ε : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hε : 0 < ε)
    (hSize : ∀ i j t, |t| ≤ 2 * ε →
      |f i j t| ≤ K * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j))
    (hDeriv : ∀ i j t, |t| ≤ 2 * ε →
      DifferentiableAt ℝ (f i j) t ∧ DifferentiableAt ℝ (deriv (f i j)) t ∧
        |deriv (deriv (f i j)) t| ≤ M) :
    ∀ i j t t', |t| ≤ ε → |t'| ≤ ε →
      |f i j t - f i j t'| ≤ (5 * K + M) * ε * |t - t'| * (2 : ℝ) ^ (-(1 / 4 : ℝ) * j) := by
  intro i j t t' ht ht'
  let a : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ) * j)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha₁ : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg j))
  have ha₂ : a ^ 2 = (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by
    rw [pow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  let h := ε * a
  have hh : 0 < h := mul_pos hε ha
  have hle : h ≤ ε := mul_le_of_le_one_right hε.le ha₁
  have hfirst (v : ℝ) (hv : |v| ≤ ε) : |deriv (f i j) v| ≤ (5 * K + M) * ε * a := by
    have hin (x : ℝ) (hx : x ∈ Set.Icc v (v + h)) : |x| ≤ 2 * ε := by
      have hv' := abs_le.mp hv
      exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hd : DifferentiableOn ℝ (f i j) (Set.Icc v (v + h)) :=
      fun x hx => (hDeriv i j x (hin x hx)).1.differentiableWithinAt
    obtain ⟨c, hvc, hc⟩ := exists_deriv_eq_slope (f i j) (lt_add_of_pos_right v hh)
      hd.continuousOn (hd.mono Set.Ioo_subset_Icc_self)
    have hslope : |deriv (f i j) c| ≤ 5 * K * ε * a := by
      have h₀ : |f i j v| ≤ K * ε ^ 2 * a ^ 2 :=
        (hSize i j v (hv.trans (by linarith))).trans (by rw [← ha₂]; gcongr)
      have h₁ : |f i j (v + h)| ≤ K * (2 * ε) ^ 2 * a ^ 2 :=
        (hSize i j (v + h) (hin _ ⟨le_add_of_nonneg_right hh.le, le_rfl⟩)).trans
          (by rw [← ha₂]; gcongr; exact hin _ ⟨le_add_of_nonneg_right hh.le, le_rfl⟩)
      rw [hc, add_sub_cancel_left, abs_div, abs_of_pos hh, div_le_iff₀ hh]
      exact (abs_sub _ _).trans (by dsimp only [h]; nlinarith only [h₀, h₁])
    have hdc := (convex_Icc v (v + h)).norm_image_sub_le_of_norm_deriv_le
      (f := deriv (f i j)) (fun x hx => (hDeriv i j x (hin x hx)).2.1)
      (fun x hx => by simpa only [Real.norm_eq_abs] using (hDeriv i j x (hin x hx)).2.2)
      (Set.left_mem_Icc.mpr (le_add_of_nonneg_right hh.le)) ⟨hvc.1.le, hvc.2.le⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hvc.1.le)] at hdc
    have hdc' := hdc.trans (mul_le_mul_of_nonneg_left (by linarith [hvc.2] : c - v ≤ h) hM)
    calc
      |deriv (f i j) v| ≤ |deriv (f i j) c| + |deriv (f i j) c - deriv (f i j) v| := by
        rw [abs_sub_comm (deriv (f i j) c)]
        simpa only [add_sub_cancel] using abs_add_le (deriv (f i j) c)
          (deriv (f i j) v - deriv (f i j) c)
      _ ≤ _ := by dsimp only [h] at hdc'; linarith only [hslope, hdc']
  have hin (x : ℝ) (hx : x ∈ Set.Icc (-ε) ε) : |x| ≤ ε := abs_le.mpr hx
  have hb := (convex_Icc (-ε) ε).norm_image_sub_le_of_norm_deriv_le (f := f i j)
    (fun x hx => (hDeriv i j x ((hin x hx).trans (by linarith))).1)
    (fun x hx => by simpa only [Real.norm_eq_abs] using hfirst x (hin x hx))
    (abs_le.mp ht') (abs_le.mp ht)
  simp only [Real.norm_eq_abs] at hb
  exact hb.trans_eq (by dsimp only [a]; ring)

end TiltedIsing.Impl.RG
