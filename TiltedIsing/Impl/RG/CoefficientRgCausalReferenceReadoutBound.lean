-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceCrossingChart
public import TiltedIsing.Impl.RG.CriticalFlowReferenceMarkDerivatives
import TiltedIsing.Impl.RG.CriticalFlowReferenceFirstStep
import TiltedIsing.Impl.RG.JetKernelHistoryPolydiscBounds
import Mathlib.Tactic

/-! # Quadratic readout estimates on prescribed complex reference histories

See the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. The outgoing scalar and the quartic
readout minus its carry are both quadratic on the independent scalar disc.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The actual prescribed reference readouts have quadratic bounds at
every terminal shell. The constants precede the chart and histories.
The scalar bound is in the coordinates of the plus-flavor linear jet. -/
theorem coefficientRgPrescribedReferenceReadouts_le_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ)
      (e : ℝ), 0 ≤ e → e ≤ C.ε₀ →
      (∀ h ≤ j, ‖l h‖ ≤ e) → (∀ h ≤ j, ‖z h‖ ≤ 1 / 96) →
      (∀ h, h ≤ j → Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing D (criticalComplexShells D z true h))
        C.κ (infraredScale D.shell h) C.c₁ C.cΓ)) →
      ‖criticalComplexPrescribedScalar D l z j‖ ≤
        K * e ^ 2 / ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ∧
      ‖criticalComplexPrescribedQuartic D l z j - l j‖ ≤ K * e ^ 2 := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨CLs, hCLs, hscalar⟩ :=
    criticalReferenceComplexScalarReadout_le_of_oneStepEstimate C.κ C.κ_pos
  obtain ⟨CLq, hCLq, hquartic⟩ :=
    criticalReferenceQuarticReadout_sub_le_of_oneStepEstimate C.κ C.κ_pos
  let Cs := jetKernelOneStepSelfConstant
  let T := C.C₁ * C.CLoc ^ 2
  let A := 4 * Cs * (Real.sqrt C.cΓ / C.ρ) ^ 2
  let B := 2 * (C.c₁ / C.cΓ)
  have hCs : 0 ≤ Cs := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact zero_le_one.trans h
  have hT : 0 ≤ T := by
    have hq : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hcR : 0 ≤ C.cR := zero_le_one.trans bounds.cR_ge_one
    unfold T JetFlowConstants.C₁
    positivity [C.c₁_pos, C.cΓ_pos]
  have hL : 0 < C.CLoc := by
    unfold JetFlowConstants.CLoc
    positivity [zero_lt_one.trans_le C.rho_ge_one]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity [C.c₁_pos, C.cΓ_pos]
  let M := C.ρ⁻¹ ^ 2 * (A * T + B * (C.CLoc + T) ^ 2)
  have hM : 0 < M := by
    unfold M
    exact mul_pos (by positivity [zero_lt_one.trans_le C.rho_ge_one])
      (add_pos_of_nonneg_of_pos (mul_nonneg hA hT) (by positivity))
  refine ⟨max CLs CLq * M, mul_pos (hCLs.trans_le (le_max_left _ _)) hM, ?_⟩
  intro D l z j e he heC hl hz S
  let g h := sourceRGShellPairing D (criticalComplexShells D z true h)
  let G := jetKernelCanonicalIntegration g
  let H : JetKernelPrescribedHistory :=
    ⟨fun h => ⟨0, 0, l h⟩, fun h => if h < j then 1 + z (h + 1) else 1⟩
  let V₀ := JetKernel.zero D.shell.p
  let I := G.irrelevantFlow D.shell H V₀ j
  let s := infraredScale D.shell j
  let V := G.flowInput D.shell H V₀ j
  have hζ (h : ℕ) (_hh : h ≤ j) : ‖H.normalization h - 1‖ ≤ 1 / 96 := by
    by_cases ht : h < j
    · simpa [H, ht] using hz (h + 1) (Nat.succ_le_of_lt ht)
    · simp [H, ht]
  have hlocal (h : ℕ) (hh : h ≤ j) : ((H.localCoefficients h).magnitude : ℝ) ≤ e := by
    simpa [H, JetLocalCoefficients.magnitude, Pi.zero_def, Real.norm_eq_abs] using hl h hh
  let y := C.C₁ * (C.CLoc * e) ^ 2
  let x := C.CLoc * e + y
  have hy_eq : y = T * e ^ 2 := by dsimp [y, T]; ring
  have hy : 0 ≤ y := by rw [hy_eq]; positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hI : I.normAt C.κ C.ρ s ≤ ENNReal.ofReal y :=
    coefficientRgZeroInitialFlow_normAt_le_of_shellControl C bounds g D.shell H j e he heC
      (fun h hh => (S h hh).some) (fun h _ => coefficientRgReferenceSampler_valid D (h + 1))
      hζ hlocal j (Nat.le_succ _)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hV : V.normAt C.κ C.ρ s ≤ ENNReal.ofReal x := by
    change ((JetKernel.localize D.shell.p s (H.localCoefficients j)).add I).normAt
      C.κ C.ρ s ≤ _
    refine (JetKernel.add_normAt_le _ _ _ _ _ hs.le).trans ?_
    rw [show x = C.CLoc * e + y from rfl, ENNReal.ofReal_add (by positivity) hy]
    exact add_le_add ((JetKernel.localize_normAt_le D.shell.p C.κ C.ρ s hs _).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hlocal j le_rfl) hL.le))) hI
  have hratio : 0 ≤ C.c₁ / C.cΓ := (div_pos C.c₁_pos C.cΓ_pos).le
  have hxR : x ≤ C.inputRadius := by
    simpa only [x, y, zero_mul, mul_zero, add_zero] using
      jetFlowConstants_input_norm_radius C e 0 he heC le_rfl (by positivity [C.cS_pos]) 0
  have hsmall : C.c₁ / C.cΓ * x ≤ 1 :=
    (mul_le_mul_of_nonneg_left hxR hratio).trans
      (jetFlowConstants_inputRadius_small C bounds.cR_ge_one).le
  have hres : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    linarith [jetSharp_normalization_reserve 1 (by norm_num), C.gram_reserve]
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hstep := (S j le_rfl).some.oneStepEstimate C.ρ (1 / 96) 1 hρ le_rfl
  have hir := G.irrelevantFlow_isIrrelevant D.shell H V₀ j
  have hS := hscalar D g j I (l j) C.ρ C.c₁ C.cΓ Cs (1 / 96) x y hstep
    (by norm_num) hres C.rho_ge_one hCs hx hy hV hI hir hratio hsmall
  have hQ := hquartic D g j I (l j) C.ρ C.c₁ C.cΓ Cs (1 / 96) x y hstep
    (by norm_num) hres C.rho_ge_one hCs hx hy hV hI hir hratio hsmall
  have hU : criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l) V₀ z true j =
      G.integration j V := by
    have hb := coefficientRgReferenceSampler_flow D G H V₀ j
    have hhist : (fun h => (⟨fun w => ((criticalComplexPureHistory l).q h).1 w / 2,
          ((criticalComplexPureHistory l).q h).2, ((criticalComplexPureHistory l).lambda h)⟩ :
        JetLocalCoefficients)) = H.localCoefficients := by
      funext h
      simp [H, criticalComplexPureHistory, Pi.zero_def]
    unfold criticalComplexCanonicalUnrescaled V JetKernelIntegration.flowInput
    rw [hhist]
    exact congrArg (fun K => G.integration j
      ((JetKernel.localize D.shell.p s (H.localCoefficients j)).add K)) hb.symm
  change ‖((criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l) V₀ z true j).localReadout
      (infraredScale D.shell (j + 1))).slope 0 0 /
      linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ≤ _ ∧
    ‖((criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l) V₀ z true j).localReadout
      (infraredScale D.shell (j + 1))).quartic - l j‖ ≤ _
  rw [hU]
  have he₁ : e ≤ 1 := heC.trans (bounds.radius_le.trans (by norm_num))
  have hxe : x ≤ (C.CLoc + T) * e := by
    dsimp only [x]
    rw [hy_eq]
    nlinarith [mul_nonneg (mul_nonneg hT he) (sub_nonneg.mpr he₁)]
  have hcost : C.ρ⁻¹ ^ 2 * (A * y + B * x ^ 2) ≤ M * e ^ 2 := by
    calc
      _ ≤ C.ρ⁻¹ ^ 2 * (A * (T * e ^ 2) + B * ((C.CLoc + T) * e) ^ 2) := by
        rw [← hy_eq]
        gcongr
      _ = _ := by dsimp [M]; ring
  constructor
  · rw [neg_div, norm_neg] at hS
    exact hS.trans (div_le_div_of_nonneg_right
      (by
        change CLs * C.ρ⁻¹ ^ 2 * (A * y + B * x ^ 2) ≤ _
        rw [mul_assoc, mul_assoc (max CLs CLq)]
        exact (mul_le_mul_of_nonneg_left hcost hCLs.le).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (norm_nonneg _))
  · exact hQ.trans (by
      change CLq * C.ρ⁻¹ ^ 2 * (A * y + B * x ^ 2) ≤ _
      rw [mul_assoc, mul_assoc (max CLs CLq)]
      exact (mul_le_mul_of_nonneg_left hcost hCLq.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end TiltedIsing.Impl.RG
