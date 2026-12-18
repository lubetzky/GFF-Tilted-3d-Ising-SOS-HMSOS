-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorRestart
public import TiltedIsing.Impl.RG.JetKernelMemoryConstant
import all TiltedIsing.Impl.RG.CoefficientRgComplexInitialEndpoint
import all TiltedIsing.Impl.RG.CoefficientRgCurvatureRestartedReadout
import TiltedIsing.Impl.RG.JetKernelHistoryBetaDifferences
import all TiltedIsing.Impl.RG.CriticalFlowReferenceFirstStep
import Mathlib.Tactic

/-! # Short memory of the physical radial matching seed in units -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG Filter
open scoped ENNReal

/-- The positive-shell Taylor recursion with its matching-shell
seed set to zero. The original positive-shell pairing and prescribed
local history are used at every step. -/
noncomputable def printedFixedRatioTaylorZeroSeedV2
    (D : AdaptedInfraredCutoffData) (u z : ℕ → ℝ) (j : ℕ) : JetKernel D.shell.p :=
  let t : ℕ → ℝ := fun k => |D.A.toLinearEquiv.toLinearMap.det| * u k
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let G := jetKernelCanonicalIntegration (fun i => criticalCanonicalReferencePairing D z (1 + i))
  let E := jetPropagatorMarkShiftShell D.shell 1
  let H := jetPropagatorMarkShiftHistory (criticalCanonicalReadoutHistory t z (1 + j)) 1
  G.integration j ((JetKernel.localize D.shell.p (infraredScale E j) (H.localCoefficients j)).add
    (jetFlowFromWithSampling G E H (JetKernel.zero D.shell.p) j))

/-- The initial-endpoint estimate on the shifted physical Taylor prefix.
The terminal normalization in that prefix is one, so the signed beta
difference is the raw local-readout difference once the common local
carry cancels (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedFixedRatioTaylorRestartReadoutV2_le_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (u z : ℕ → ℝ) (j : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδC : δ ≤ C.ε₀) :
    let t : ℕ → ℝ := fun i => |D.A.toLinearEquiv.toLinearMap.det| * u i
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let K := ((criticalCanonicalReferenceUnrescaled D t z 0).normalize (1 + (z 1 : ℂ))).trim D.shell 1
    K.normAt C.κ C.ρ (infraredScale D.shell 1) ≤ ENNReal.ofReal (3 * C.cS * δ) →
    (∀ i ≤ 1 + j, |t i| ≤ C.ε₀) → (∀ i ≤ 1 + j, |z i| ≤ C.ε₀) →
    (∀ i ≤ 1 + j, JetKernelTreeShellControl (criticalCanonicalReferencePairing D z i)
      C.κ (infraredScale D.shell i) C.c₁ C.cΓ) →
    let s := infraredScale D.shell (1 + j + 1)
    ‖jetFlowLocalEncode ((criticalCanonicalReferenceUnrescaled D t z (1 + j)).localReadout s) -
      jetFlowLocalEncode ((printedFixedRatioTaylorZeroSeedV2 D u z j).localReadout s)‖ ≤
        C.calculusMemoryConstant * δ * jetFlowDecay ^ j := by
  intro t
  letI : JetSamplingKernel := coefficientRgReferenceSampler
  intro K hK ht hz hShell s
  let E := jetPropagatorMarkShiftShell D.shell 1
  let H := jetPropagatorMarkShiftHistory (criticalCanonicalReadoutHistory t z (1 + j)) 1
  let g (i : ℕ) := criticalCanonicalReferencePairing D z (1 + i)
  let G := jetKernelCanonicalIntegration g
  let Z := JetKernel.zero D.shell.p
  have hKIr : K.IsIrrelevant := @JetKernel.trim_isIrrelevant (jetF54SamplingKernel D) _ _ _ _
  have hs0 : infraredScale E 0 = infraredScale D.shell 1 := jetPropagatorMarkShiftShell_scale D.shell 1 0
  let I : JetKernelTreeFlowSpace D.shell.p C E 0 :=
    ⟨K, hKIr, by change K.FiniteAt C.κ C.ρ (infraredScale E 0); rw [hs0]
                 exact hK.trans_lt ENNReal.ofReal_lt_top⟩
  have hIδ : ‖I‖ ≤ 3 * C.cS * δ := by
    change (K.normAt C.κ C.ρ (infraredScale E 0)).toReal ≤ _
    rw [hs0]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity [C.cS_pos]) hK
  have hI : ‖I‖ ≤ 3 * C.cS * C.ε₀ :=
    hIδ.trans (mul_le_mul_of_nonneg_left hδC (by positivity [C.cS_pos]))
  have h0 : ‖(0 : JetKernelTreeFlowSpace D.shell.p C E 0)‖ ≤ 3 * C.cS * C.ε₀ := by
    rw [norm_zero]
    positivity [C.cS_pos, C.epsilon_pos]
  have hl (i : ℕ) (hi : i ≤ j) : (((H.localCoefficients i).magnitude : ℝ)) ≤ C.ε₀ := by
    simpa [H, jetPropagatorMarkShiftHistory, criticalCanonicalReadoutHistory,
      criticalPureReferenceHistory, JetLocalCoefficients.magnitude, Complex.norm_real, Real.norm_eq_abs]
      using ht (1 + i) (Nat.add_le_add_left hi 1)
  have hζ (i : ℕ) (hi : i ≤ j) : ‖H.normalization i - 1‖ ≤ C.ε₀ := by
    change ‖(if 1 + i < 1 + j then 1 + (z (1 + i + 1) : ℂ) else 1) - 1‖ ≤ _
    split_ifs with h
    · simpa only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz (1 + i + 1) (by omega)
    · simp [C.epsilon_pos.le]
  have hζj : H.normalization j = 1 := ite_eq_right (lt_irrefl _)
  have hS (i : ℕ) (hi : i ≤ j) :
      JetKernelTreeShellControl (g i) C.κ (infraredScale E i) C.c₁ C.cΓ := by
    rw [show infraredScale E i = infraredScale D.shell (1 + i) from jetPropagatorMarkShiftShell_scale _ _ _]
    exact hShell (1 + i) (Nat.add_le_add_left hi 1)
  have hd (i : ℕ) (_ : i ≤ j) : JetSamplingKernel.Valid E (i + 1) :=
    curvature_valid_shift D 1 (i + 1)
  have htrim (i : ℕ) (hi : i ≤ j) := bounds.trim_bound E i (hd i hi) D.shell.p
  have hread (R : JetKernel D.shell.p) (hR : R.FiniteAt C.κ C.ρ (infraredScale E j / 2)) :=
    bounds.readout_bound D.shell.p R _ (half_pos (div_pos E.dStar.property (by positivity))) hR
  let B := jetKernelFiniteHistoryBetaMap C g E H j hS hd htrim hread
  let L := JetKernel.localize D.shell.p (infraredScale E j) (H.localCoefficients j)
  have hform (X : JetKernelTreeFlowSpace D.shell.p C E 0)
      (hX : ‖X‖ ≤ 3 * C.cS * C.ε₀) :
      let J := jetFlowFromWithSampling G E H X.val j
      jetFlowLocalEncode ((G.integration j (L.add J)).localReadout (infraredScale E (j + 1))) =
        jetFlowLocalEncode (L.localReadout (infraredScale E (j + 1))) + B (X, 0) := by
    intro J
    have hdom := (jetKernelFiniteHistoryDomain_eventually C bounds g E H j hS hd htrim X hX hl hζ).self_of_nhds
    have hB : B (X, 0) = jetFlowLocalEncode (jetFlowBetaFromWithSampling G E H X.val j) := by
      simpa only [B, G, jetFlowHistoryAdd_zero] using
        jetKernelFiniteHistoryBetaMap_eq_of_domain C g E H j hS hd htrim hread (X, 0) hdom
    obtain ⟨hJ, hβ⟩ := coefficientRgSampledSuffix_finite_of_calculusBounds C bounds g E H j
      hS hd htrim hl hζ X hX
    have hIr : J.IsIrrelevant := by
      rw [show J = jetFlowFromWithSampling G E H (X.val.trim E 0) j from
        congrArg (fun U => jetFlowFromWithSampling G E H U j) (X.property.1.trim_eq E 0).symm,
        jetFlowFrom_eq_irrelevantFlowWithSampling]
      exact G.irrelevantFlow_isIrrelevant E H X.val j
    have he := complexEndpoint_fullReadout C G E H X.val j
      ((hζ j le_rfl).trans (C.epsilon_le.trans (min_le_left _ _))) hIr hJ hβ
    rw [← hB] at he
    simpa only [hζj, firstStep_normalize_one] using he
  have hsampler (X : JetKernel D.shell.p) :
      @jetFlowFromWithSampling coefficientRgReferenceSampler _ G E H X j =
        @jetFlowFromWithSampling (jetF54SamplingKernel D) _ G E H X j :=
    curvature_shiftedFlow D 1 G H X j
  have hscale : infraredScale E (j + 1) = s := jetPropagatorMarkShiftShell_scale D.shell 1 (j + 1)
  have hpos := hform I hI
  have hzero := hform 0 h0
  dsimp only at hpos hzero
  rw [hsampler, hscale] at hpos hzero
  have hval : (0 : JetKernelTreeFlowSpace D.shell.p C E 0).val = Z := rfl
  rw [hval] at hzero
  have hRestart := printedFixedRatioTaylorRestartV2_raw D u z j
  dsimp only at hRestart
  rw [hRestart]
  change ‖jetFlowLocalEncode ((G.integration j (L.add
    (@jetFlowFromWithSampling (jetF54SamplingKernel D) _ G E H I.val j))).localReadout s) -
    jetFlowLocalEncode ((G.integration j (L.add
      (@jetFlowFromWithSampling (jetF54SamplingKernel D) _ G E H Z j))).localReadout s)‖ ≤ _
  rw [hpos, hzero, add_sub_add_left_eq_sub]
  have hcompare := jetKernelFiniteHistoryBetaMap_initial_difference_closed C bounds g E H j hS hd htrim
    hread I 0 hI h0 hl hζ
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  obtain ⟨_, _, hC, _, _⟩ := jetFlowConstants_calculusMemoryConstant_bounds C
  refine hcompare.trans ?_
  rw [sub_zero]
  calc
    _ ≤ (C.calculusBetaConstant * jetFlowDecay ^ j) * (3 * C.cS * δ) :=
      mul_le_mul_of_nonneg_left hIδ (mul_nonneg (jetFlowConstants_calculusBetaConstant_nonneg C)
        (pow_nonneg hq _))
    _ = (3 * C.cS * C.calculusBetaConstant) * δ * jetFlowDecay ^ j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hδ) (pow_nonneg hq _)

end TiltedIsing.Impl.Reference.GMT17Printed
