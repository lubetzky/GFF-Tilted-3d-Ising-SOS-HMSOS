-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksShellDerivative
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksActionBetaDerivative
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineTrimDerivative

import Mathlib.Tactic

/-! # A covariance pencil through the fixed production trim and beta -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem pairing_perturb_zero {p : Fin 2 → ℝ × ℝ}
    (g dg : JetKernelOneStepPairingData p) : g.perturb dg 0 = g := by
  have hv : (g.perturb dg 0).value = g.value := by
    funext l m
    change g.value l m + 0 * dg.value l m = g.value l m
    simp
  cases g
  cases h : JetKernelOneStepPairingData.perturb _ dg 0
  rw [h] at hv
  cases hv
  rfl

/-- Vary only the covariance of the current shell. -/
@[expose] noncomputable def KernelChart.covariancePencilStep
    (D : KernelChart) {j : ℕ} (H : Hist j) (V : JetKernel D.p)
    (dg : JetKernelOneStepPairingData D.p) (θ : ℂ) : JetKernel D.p :=
  (jetKernelCanonicalIntegration (fun _ => (D.pair H).perturb dg θ)).integration 0 (D.input H V)

/-- At the origin the covariance pencil is the actual prescribed shell. -/
theorem KernelChart.covariancePencilStep_zero
    (D : KernelChart) {j : ℕ} (H : Hist j) (V : JetKernel D.p)
    (dg : JetKernelOneStepPairingData D.p) :
    D.covariancePencilStep H V dg 0 = D.step H V := by
  unfold KernelChart.covariancePencilStep KernelChart.step
  rw [pairing_perturb_zero]
  rfl

/-- Both fixed spatial trims use the same full kernel charts at a
sufficiently small spatial rate. -/
theorem KernelChart.fixedRem_exists_clm
    (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ {κ : ℝ}, 0 < κ → κ ≤ cap →
      ∀ (j : ℕ) {b : ℝ} (hb : 1 ≤ b),
        let s := infraredScale D.shell (j + 1)
        let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
        let Q : JetKernelTreeNormParameters := ⟨Real.sqrt 2 * κ, b, s, zero_lt_one.trans_le hb, hs⟩
        let P : JetKernelTreeNormParameters := ⟨κ, b, s, zero_lt_one.trans_le hb, hs⟩
        ∃ L : JetKernelTreeFullSpace D.p Q →L[ℂ] JetKernelTreeFullSpace D.p P,
          ∀ V, (L V).val = D.rem (j + 1) V.val := by
  cases ht : D.loc with
  | taylor =>
    obtain ⟨c, hc, hL⟩ := D.taylorRem_exists_clm ht A hS hSh
    refine ⟨c, hc, ?_⟩
    intro κ hκ hk j b hb
    exact hL hκ hk j (zero_lt_one.trans_le hb)
  | sine => exact D.sineRem_exists_clm ht A hS hSh

/-- The signed action derivative at the current shell transports to the fixed
remainder and the localized beta under `D.read`. The complex scalar parameter
gives the Fréchet differential by multiplying its scalar derivative.

This is the full-slope convention. A residual physical slope parallel to
`D.unitJet` changes the full-slope divisor relative to the divisor.
For physical readouts and derivatives, use `betaAtReferenceRatio` and
`item4_prescribed_hasFDerivAt`. -/
theorem KernelChart.covariancePencil_hasDerivAt_of_preparedBudget
    (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ {κ : ℝ}, 0 < κ → κ ≤ cap →
      ∀ {j : ℕ} (H : Hist j) (V : JetKernel D.p)
        (dg : JetKernelOneStepPairingData D.p) (b c₁ cΓ d m : ℝ) (hb : 1 ≤ b),
        let s := infraredScale D.shell (j + 1)
        let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
        let Q : JetKernelTreeNormParameters := ⟨Real.sqrt 2 * κ, b, s, zero_lt_one.trans_le hb, hs⟩
        let P : JetKernelTreeNormParameters := ⟨κ, b, s, zero_lt_one.trans_le hb, hs⟩
        let g := D.pair H
        JetKernelTreeShellControl g Q.κ (2 * s) c₁ cΓ →
        JetKernelTreeShellControl dg Q.κ (2 * s) (d * c₁) (d * cΓ) →
        0 < d → 0 ≤ m → 1 / Real.sqrt 2 + 4 * (Real.sqrt (2 * cΓ) / b) ≤ 1 →
        (D.input H V).normAt Q.κ b (2 * s) ≤ ENNReal.ofReal m →
        ((2 * c₁) / (2 * cΓ)) * m ≤ 1 →
        let B₀ := D.step H V
        let l := (B₀.localReadout s).quartic
        let z := (B₀.localReadout s).slope 0 0 / D.unitJet 0 0
        1 + z ≠ 0 →
        ∃ (B : ℂ → JetKernelTreeFullSpace D.p Q) (R : ℂ → JetKernelTreeFullSpace D.p P)
          (M : JetPropagatorMarkOneStepIndex → JetKernelTreeFullSpace D.p Q)
          (N : JetPropagatorMarkOneStepIndex → JetKernelTreeFullSpace D.p P)
          (dB : JetKernelTreeFullSpace D.p Q) (dR : JetKernelTreeFullSpace D.p P) (dβ : ℂ),
          (∀ θ, ‖θ‖ ≤ d⁻¹ → (B θ).val = D.covariancePencilStep H V dg θ ∧
            (R θ).val = D.rem (j + 1) (D.covariancePencilStep H V dg θ)) ∧
          (∀ a n α x, (M a).val.value n α x = signedCovarianceStepCoefficient g dg
            (2 * s) cΓ (D.input H V) n α x a) ∧
          (∀ a, (N a).val = D.rem (j + 1) (M a).val) ∧
          HasDerivAt B dB 0 ∧ HasSum M dB ∧ HasDerivAt R dR 0 ∧ HasSum N dR ∧
          HasDerivAt (fun θ => (D.read H (D.covariancePencilStep H V dg θ)).2.2) dβ 0 ∧
          HasSum (fun a =>
            ((1 + z) ^ 2)⁻¹ * (((M a).val.localReadout s).quartic) -
            ((2 * l) / (1 + z) ^ 3) * (((M a).val.localReadout s).slope 0 0 / D.unitJet 0 0)) dβ := by
  obtain ⟨cap, hcap, hL⟩ := D.fixedRem_exists_clm A hS hSh
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hk j H V dg b c₁ cΓ d m hb s hs Q P g S T hd hm hres hv hsmall B₀ l z hn
  have hθ : 0 < Real.sqrt 2 * κ := mul_pos (Real.sqrt_pos.2 (by norm_num)) hκ
  obtain ⟨B, M, dB, hB, hdB, hmB, _, hMark⟩ :=
    canonicalIntegration_hasDerivAt_signedCovariance Q hθ g dg c₁ cΓ d m
      S T hd hm hres (D.input H V) hv hsmall
  obtain ⟨L, hLval⟩ := hL hκ hk j hb
  have hB₀ : (B 0).val = B₀ :=
    (hB 0 (by simpa only [norm_zero] using (inv_pos.mpr hd).le)).trans
      (D.covariancePencilStep_zero H V dg)
  have hm' (v : ℂ) : HasSum (fun a => v • M a) (v • dB) := hmB.const_smul v
  have hn' : 1 + ((B 0).val.localReadout s).slope 0 0 / D.unitJet 0 0 ≠ 0 := by
    rw [hB₀]
    exact hn
  obtain ⟨db, hdb, hdbSum⟩ := D.read_beta_hasFDerivAt_of_actionDerivative
    (I := JetPropagatorMarkOneStepIndex) (Real.sqrt 2 * κ) b hθ hb (fun _ : ℂ => H) 0
    B _ (fun a v => v • M a) 0 hdB.hasFDerivAt hm' (hasFDerivAt_const _ _) hn'
  have hds := hdbSum 1
  simp only [one_smul, zero_apply, add_zero, hB₀] at hds
  refine ⟨B, L ∘ B, M, L ∘ M, dB, L dB, db 1, ?_, hMark, (fun a => hLval (M a)),
    hdB, hmB, L.hasFDerivAt.comp_hasDerivAt 0 hdB, L.hasSum hmB, ?_, hds⟩
  · intro θ hθ
    exact ⟨hB θ hθ, (hLval (B θ)).trans (congrArg (D.rem (j + 1)) (hB θ hθ))⟩
  · refine hdb.hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hd)] with θ hθ
    have hh : ‖θ‖ ≤ d⁻¹ := by
      exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hθ)
    rw [hB θ hh]
    rfl

end TiltedIsing.Impl.RG.Packet3
