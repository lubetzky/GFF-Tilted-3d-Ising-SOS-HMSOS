-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceScalarRestart
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceSuffixDerivative
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! # The prescribed shell-zero ratio coordinate

Lemma 5.22 [`lem:reference-history-derivatives`]; the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. The independent shell-zero scalar
coordinate enters just the first shell multiplier. The physical causal
history fixes it to zero. The estimate here is for the full prescribed
polydisc, including that coordinate.
-/

public section

namespace TiltedIsing.Impl.RG

open Filter Metric
open scoped Topology

set_option backward.isDefEq.respectTransparency false in
/-- Varying the prescribed shell-zero scalar changes the initial trimmed
seed analytically and gives a quadratic derivative in the norm. -/
theorem coefficientRgReferenceZeroRatioRestart_analytic_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (e : ℝ) (he : 0 ≤ e) (heC : e ≤ C.ε₀)
    (hl : ‖l 0‖ ≤ e) (hz : ‖z 1‖ < 1 / 96)
    (hS : ∀ u : ℂ, ‖u‖ < 1 / 96 → Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (Function.update z 0 u) true 0))
      C.κ (infraredScale D.shell 0) C.c₁ C.cΓ)) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let G (u : ℂ) := sourceRGIntegration D (criticalComplexShells D (Function.update z 0 u) true)
    let P : JetKernelPrescribedHistory := ⟨fun k => ⟨0, 0, l k⟩, fun k => 1 + z (k + 1)⟩
    let B := C.C₁ * (C.CLoc * e) ^ 2
    ∃ F : ℂ → JetKernelTreeFlowSpace D.shell.p C D.shell 1,
      AnalyticOnNhd ℂ F (ball 0 (1 / 96)) ∧
      (∀ u ∈ ball 0 (1 / 96), (F u).val = (G u).irrelevantFlow D.shell P
        (JetKernel.zero D.shell.p) 1 ∧ ‖F u‖ ≤ B) ∧
      ∀ t : ℂ, ‖t‖ ≤ 1 / 192 → ‖deriv F t‖ ≤ 384 * B := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro G P B
  let z' (u : ℂ) := Function.update z 0 u
  have hZ (u : ℂ) (hu : u ∈ ball (0 : ℂ) (1 / 96)) (k : ℕ) (hk : k ≤ 1) :
      AnalyticAt ℂ (fun v => z' v k) u ∧ ‖z' u k‖ < 1 / 96 := by
    rcases k with _ | k
    · simp only [z', Function.update_self]
      exact ⟨analyticAt_id, mem_ball_zero_iff.mp hu⟩
    · have hk' : k = 0 := by omega
      subst k
      simpa only [z', Function.update_of_ne (by decide : 1 ≠ (0 : ℕ))] using
        And.intro (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => z 1) u) hz
  have hH (u : ℂ) : (⟨fun k => ⟨0, 0, l k⟩, fun k => 1 + z' u (k + 1)⟩ :
      JetKernelPrescribedHistory) = P := by
    congr 1
  obtain ⟨F, hF, hV⟩ := coefficientRgReferencePrefix_trimmed_analytic_of_shellControl
    C bounds D (fun _ => l) z' 0 0 e he heC
    (fun _ _ k hk => by
      obtain rfl := Nat.eq_zero_of_le_zero hk
      exact ⟨analyticAt_const, hl⟩)
    hZ (fun u hu k hk => by
      obtain rfl := Nat.eq_zero_of_le_zero hk
      exact hS u (mem_ball_zero_iff.mp hu)) 1 le_rfl
  refine ⟨F, hF, fun u hu => ⟨?_, (hV u hu).2⟩, fun t ht => ?_⟩
  · change (F u).val = (jetKernelCanonicalIntegration (fun k => sourceRGShellPairing D
      (criticalComplexShells D (z' u) true k))).irrelevantFlow
        D.shell P (JetKernel.zero D.shell.p) 1
    simpa only [hH] using (hV u hu).1
  have hr : 0 < (1 / 384 : ℝ) := by norm_num
  have hsub : closedBall t (1 / 384) ⊆ ball (0 : ℂ) (1 / 96) := by
    intro u hu
    have hn := norm_add_le (u - t) t
    rw [sub_add_cancel, ← dist_eq_norm] at hn
    exact mem_ball_zero_iff.mpr (by linarith [mem_closedBall.mp hu])
  have hd := hF.differentiableOn.mono (closure_ball_subset_closedBall.trans hsub)
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd.diffContOnCl
    (fun u hu => (hV u (hsub (sphere_subset_closedBall hu))).2)).trans_eq (by ring)

set_option backward.isDefEq.respectTransparency false in
/-- A shell-zero scalar derivative of the signed contracted reference readout has the
quadratic activity factor. At shell `1 + n` it gains the full suffix decay. -/
theorem coefficientRgReferenceZeroRatioSuffix_hasDerivAt_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (n : ℕ) (e : ℝ)
    (he : 0 ≤ e) (heC : e ≤ C.ε₀) (hl : ∀ h ≤ 1 + n, ‖l h‖ ≤ e)
    (hz : ∀ h ≤ 1 + n + 1, h ≠ 0 → ‖z h‖ ≤ C.ε₀)
    (hseed : C.C₁ * (C.CLoc * e) ^ 2 ≤ 3 * C.cS * C.ε₀)
    (hS : ∀ u : ℂ, ‖u‖ < 1 / 96 → Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (Function.update z 0 u) true 0))
      C.κ (infraredScale D.shell 0) C.c₁ C.cΓ))
    (hT : ∀ h ≤ n, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z true (1 + h)))
      C.κ (infraredScale D.shell (1 + h)) C.c₁ C.cΓ))
    (t : ℂ) (ht : ‖t‖ ≤ 1 / 192) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let j := 1 + n
    let G (u : ℂ) := sourceRGIntegration D (criticalComplexShells D (Function.update z 0 u) true)
    let P : JetKernelPrescribedHistory := ⟨fun h => ⟨0, 0, l h⟩, fun h => 1 + z (h + 1)⟩
    let V (u : ℂ) := (G u).flowInput D.shell P (JetKernel.zero D.shell.p) j
    ∃ v : JetFlowLocalVector,
      HasDerivAt (fun u => jetFlowLocalEncode
        (((G u).betaKernel j (P.normalization j) (V u)).localReadout (infraredScale D.shell (j + 1))))
        v t ∧ ‖v‖ ≤ C.calculusMemoryConstant * jetFlowDecay ^ n * (384 * (C.C₁ * (C.CLoc * e) ^ 2)) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro j G P V
  let g h := sourceRGShellPairing D (criticalComplexShells D z true h)
  let g' (u : ℂ) h := sourceRGShellPairing D (criticalComplexShells D (Function.update z 0 u) true h)
  let G₀ := sourceRGIntegration D (criticalComplexShells D z true)
  let Z := JetKernel.zero D.shell.p
  have hrad := @JetFlowCalculusBounds.radius_le coefficientRgReferenceSampler C bounds
  obtain ⟨F, hF, heF, hdF⟩ := coefficientRgReferenceZeroRatioRestart_analytic_of_shellControl C bounds
    D l z e he heC (hl 0 (by omega)) (((hz 1 (by omega) (by omega)).trans hrad).trans_lt (by norm_num)) hS
  have ht' : t ∈ ball (0 : ℂ) (1 / 96) := mem_ball_zero_iff.mpr (ht.trans_lt (by norm_num))
  obtain ⟨v, hv, hb⟩ := coefficientRgReferenceSuffix_hasDerivAt_of_shellControl C bounds D g P 1 n
    F (deriv F t) t (hF t ht').differentiableAt.hasDerivAt ((heF t ht').2.trans hseed)
    (fun h hh => by
      simpa [P, JetLocalCoefficients.magnitude, Pi.zero_def, Real.norm_eq_abs] using
        (hl (1 + h) (by omega)).trans heC)
    (fun h hh => by simpa only [P, add_sub_cancel_left] using hz (1 + h + 1) (by omega) (by omega))
    hT
  have hg (u : ℂ) (h : ℕ) (hh : 1 ≤ h) : g h = g' u h := by
    apply congrArg (sourceRGShellPairing D)
    funext w q
    rw [criticalComplexShells_reference_eq, criticalComplexShells_reference_eq,
      Function.update_of_ne (by omega : h ≠ 0)]
  have hflow (u : ℂ) (hu : u ∈ ball 0 (1 / 96)) (i : ℕ) :
      (G u).irrelevantFlow D.shell P Z (1 + i) =
        jetFlowSampledSuffix G₀ D.shell P 1 (F u).val i := by
    induction i with
    | zero => exact (heF u hu).1.symm
    | succ i ih =>
      simp only [Nat.add_succ, JetKernelIntegration.irrelevantFlow_succ,
        JetKernelIntegration.flowOutput, JetKernelIntegration.flowInput, jetFlowSampledSuffix, ih]
      let W := (JetKernel.localize D.shell.p (infraredScale D.shell (1 + i))
        (P.localCoefficients (1 + i))).add (jetFlowSampledSuffix G₀ D.shell P 1 (F u).val i)
      have hI : (G u).integration (1 + i) W = G₀.integration (1 + i) W :=
        jetKernelTree_integration_eq_of_shell_eq g (g' u) (1 + i) (hg u _ (by omega)).symm W
      change (((G u).integration (1 + i) W).normalize (P.normalization (1 + i))).trim D.shell
          (1 + i + 1) = ((G₀.integration (1 + i) W).normalize (P.normalization (1 + i))).trim
          D.shell (1 + i + 1)
      rw [hI]
  refine ⟨v, hv.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds ht'] with u hu
    have hV : V u = (JetKernel.localize D.shell.p (infraredScale D.shell j)
        (P.localCoefficients j)).add (jetFlowSampledSuffix G₀ D.shell P 1 (F u).val n) := by
      unfold V JetKernelIntegration.flowInput
      rw [hflow u hu n]
    let W := (JetKernel.localize D.shell.p (infraredScale D.shell j)
      (P.localCoefficients j)).add (jetFlowSampledSuffix G₀ D.shell P 1 (F u).val n)
    change jetFlowLocalEncode (((G u).betaKernel j (P.normalization j) (V u)).localReadout
      (infraredScale D.shell (j + 1))) =
      jetFlowLocalEncode ((G₀.betaKernel j (P.normalization j) W).localReadout
        (infraredScale D.shell (j + 1)))
    have hI : (G u).integration j W = G₀.integration j W :=
      jetKernelTree_integration_eq_of_shell_eq g (g' u) j (hg u _ (by dsimp [j]; omega)).symm W
    rw [show V u = W from hV, ← (G u).integration_sub_input, ← G₀.integration_sub_input, hI]
  · have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    obtain ⟨hM, _, _, _, _⟩ := jetFlowConstants_calculusMemoryConstant_bounds C
    exact hb.trans (mul_le_mul_of_nonneg_left (hdF t ht) (mul_nonneg hM.le (pow_nonneg hq n)))

end TiltedIsing.Impl.RG
