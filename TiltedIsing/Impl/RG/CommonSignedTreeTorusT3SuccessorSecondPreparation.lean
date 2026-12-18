-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorCompensationPreparation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorCompensationCorrection
import Mathlib.Tactic

/-! # Two-weight propagation of native and sampled preparations -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- A bound with a fixed spatial weight for the compensating part
and an independently selected working weight for the cold part. -/
@[expose] def TwoWeightKernelBound {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κF κ ρ s b x : ℝ) : Prop :=
  ∃ J B : JetKernel p, K = J.add B ∧
    J.normAt κF ρ s ≤ ENNReal.ofReal b ∧
    B.normAt κ ρ s ≤ ENNReal.ofReal x

/-- Read the combined bound at the working weight. -/
theorem TwoWeightKernelBound.normAt_le {p : Fin 2 → ℝ × ℝ} {K : JetKernel p}
    {κF κ ρ s b x : ℝ} (h : TwoWeightKernelBound K κF κ ρ s b x)
    (hκ : κ ≤ κF) (hs : 0 ≤ s) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    K.normAt κ ρ s ≤ ENNReal.ofReal (b+x) := by
  obtain ⟨J,B,rfl,hJ,hB⟩ := h
  rw [ENNReal.ofReal_add hb hx]
  exact (J.add_normAt_le B κ ρ s hs).trans
    (add_le_add ((J.normAt_le_of_spatialWeight_le hs hκ).trans hJ) hB)

/-- A raw shell preserves the two weights before normalization, in
particular at the second raw shell of the common history. -/
theorem physicalT3_raw_split_of_twoWeights
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (j : ℕ)
    {κF κ ρ c₁ cΓ b x : ℝ} (hκ : 0 ≤ κ) (hle : κ ≤ κF) (hρ : 0 < ρ)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hSmall : (c₁/cΓ)*(b+x) ≤ 1)
    (hReserve : (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1) :
    let D := physicalNativeShellChart A
    let g := fun i => sourceRGShellPairing D (PhysicalT2BulkHistory.shells A V i)
    let s := infraredScale D.shell
    let C := 4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/ρ)^2
    JetKernelTreeShellControl (g j) κF (s j) c₁ cΓ →
    TwoWeightKernelBound (PhysicalT2BulkHistory.input A V j) κF κ ρ (s j) b x →
    TwoWeightKernelBound (PhysicalT2BulkHistory.raw A V j) κF κ ρ (s (j+1))
      ((6+C)*b) ((8+C)*x) := by
  intro D g s C hPair hIn
  obtain ⟨J,B,hIn,hJ,hB⟩ := hIn
  have hRaw : PhysicalT2BulkHistory.raw A V j =
      (jetKernelCanonicalIntegration g).integration j (J.add B) :=
    (PhysicalT2BulkHistory.raw_eq A V j).trans
      (congrArg ((jetKernelCanonicalIntegration g).integration j) hIn)
  obtain ⟨J',B',hEq,hJ',hB'⟩ := shellIntegration_split_of_twoWeights g j J B
    hle hPair hκ hρ 1 (by norm_num) (by simpa using hReserve) hb hx hJ hB hSmall
  have hOne (K : JetKernel A.shell.p) : K.normalize 1 = K := by
    apply JetKernel.ext_value
    funext n a y
    simp [JetKernel.normalize]
  rw [show s (j+1) = s j / 2 from infraredScale_succ D.shell j]
  exact ⟨J',B',hRaw.trans ((hOne _).symm.trans hEq),hJ',hB'⟩

/-- The two integrated outputs and both outgoing preparations of a
regular shell retain separate fixed and cold budgets. The kinetic
subtraction uses the raw native local readout and the reference ratio
from the same history. -/
theorem physicalT3_nextPreparations_of_twoWeights {cΓ U : ℝ} (hU : 0 ≤ U) :
    ∃ cap > (0 : ℝ), ∀ κF : ℝ, 0 < κF → κF ≤ cap →
    ∀ ρ : ℝ, 1 ≤ ρ → ∃ CF DF : ℝ, 0 < CF ∧ 0 ≤ DF ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κF → ∃ CW DW : ℝ, 0 < CW ∧ 0 ≤ DW ∧
    ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (j : ℕ)
      {c₁ b x zF zW : ℝ},
    0 ≤ b → 0 ≤ x → 0 ≤ zF → 0 ≤ zW → (c₁/cΓ)*(b+x) ≤ 1 →
    let D := physicalNativeShellChart A
    let g := PhysicalT2BulkHistory.shells A V
    let H := PhysicalT2BulkHistory.prescription A V
    let s := infraredScale D.shell
    let ζ := PhysicalT2BulkHistory.divisor A V j
    let θF := Real.sqrt 2*κF
    let θ := Real.sqrt 2*κ
    let C := 4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/ρ)^2
    (∀ w a, ‖(physicalKernelChart A false).unitJet w a‖ ≤ U) →
    JetKernelTreeShellControl (sourceRGShellPairing D (g j)) θF (s j) c₁ cΓ →
    (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1 →
    (2*‖ζ‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1 →
    ‖ζ-1‖ ≤ 1/96 → ‖ζ-1‖ ≤ zF+zW →
    TwoWeightKernelBound (PhysicalT2BulkHistory.input A V j) θF θ ρ (s j) b x →
    TwoWeightKernelBound (sourceRGSampledSourceFreeInput D g H V j) θF θ ρ (s j) b x →
    TwoWeightKernelBound (PhysicalT2BulkHistory.normalized A V (j+1)) θF θ ρ
      (s (j+1)) ((6+C)*b) ((8+C)*x) ∧
    TwoWeightKernelBound (coefficientRgSampledIntegratedKernel D g H V (j+1)) θF θ ρ
      (s (j+1)) ((6+C)*b) ((8+C)*x) ∧
    TwoWeightKernelBound (PhysicalT2BulkHistory.input A V (j+1)) κF κ ρ
      (s (j+1)) (CF*b+DF*zF) (CW*x+DW*zW) ∧
    TwoWeightKernelBound (sourceRGSampledSourceFreeInput D g H V (j+1)) κF κ ρ
      (s (j+1)) (CF*b+DF*zF) (CW*x+DW*zW) ∧
    (H.localCoefficients (j+1)).magnitude ≤ (CF*b+DF*zF)+(CW*x+DW*zW) := by
  obtain ⟨cap,hcap,hPrep⟩ := physicalT3_positivePreparation_split_of_twoWeights
  refine ⟨cap,hcap,?_⟩
  intro κF hκF hCap ρ hρ
  have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
  have hRoot : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  let θF := Real.sqrt 2*κF
  obtain ⟨MF,hMF,hPrep⟩ := hPrep κF hκF hCap
  obtain ⟨PF,hPF,hLocal⟩ := physicalT3_generatedLocalBudget_of_twoWeights θF (mul_pos hRoot hκF)
  let C := 4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/ρ)^2
  have hC : 0 ≤ C := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    have hSelf : 0 ≤ jetKernelOneStepSelfConstant := by linarith
    dsimp [C]
    positivity
  let L := 6*ρ^2+ρ^4
  let D₀ := L*(4*U)
  let CF := (L*(4*(PF*ρ⁻¹^2))+MF)*(6+C)
  refine ⟨CF,D₀,by dsimp [CF,L]; positivity,by dsimp [D₀,L]; positivity,?_⟩
  intro κ hκ hle
  let θ := Real.sqrt 2*κ
  have hθ : 0 < θ := mul_pos hRoot hκ
  have hθle : θ ≤ θF := mul_le_mul_of_nonneg_left hle hRoot.le
  obtain ⟨MW,hMW,hPrep⟩ := hPrep κ hκ hle
  obtain ⟨PW,hPW,hLocal⟩ := hLocal θ hθ hθle
  let CW := (L*(4*(PW*ρ⁻¹^2))+MW)*(8+C)
  refine ⟨CW,D₀,by dsimp [CW,L]; positivity,by dsimp [D₀,L]; positivity,?_⟩
  intro A V j c₁ b x zF zW hb hx hzF hzW hSmall D g H s ζ _ _ _
    hUnit hPair hOne hRes hζ hz hN hS
  have hRatio : ‖KernelChart.z (PhysicalT2BulkHistory.state A V (j+1)).1‖ ≤ zF+zW := by
    change ‖1+KernelChart.z (PhysicalT2BulkHistory.state A V (j+1)).1-1‖ ≤ _ at hz
    rwa [add_sub_cancel_left] at hz
  have hDen : 1/2 ≤ ‖ζ‖ := by
    have h := norm_one_add_ge (x := ζ-1)
    rw [add_comm 1, sub_add_cancel] at h
    linarith only [h,hζ]
  obtain ⟨JR,BR,hRaw,hJR,hBR⟩ :=
    physicalT3_raw_split_of_twoWeights A V j hθ.le hθle hρ' hb hx hSmall hOne hPair hN
  let bL := 4*(PF*((6+C)*b)*ρ⁻¹^2+zF*U)
  let xL := 4*(PW*((8+C)*x)*ρ⁻¹^2+zW*U)
  have hbL : 0 ≤ bL := by dsimp [bL]; positivity
  have hxL : 0 ≤ xL := by dsimp [xL]; positivity
  have hLoc : (H.localCoefficients (j+1)).magnitude ≤ bL+xL :=
    hLocal A V JR BR j ρ _ _ zF zW U hρ (by positivity) (by positivity)
      hzF hzW hU hRaw hJR hBR hUnit hRatio hDen
  have hNormalized :
      TwoWeightKernelBound (PhysicalT2BulkHistory.normalized A V (j+1)) θF θ ρ
        (s (j+1)) ((6+C)*b) ((8+C)*x) := by
    obtain ⟨J,B,hIn,hJ,hB⟩ := hN
    have hRaw' : PhysicalT2BulkHistory.raw A V j =
        (jetKernelCanonicalIntegration (fun i => sourceRGShellPairing D (g i))).integration j (J.add B) :=
      (PhysicalT2BulkHistory.raw_eq A V j).trans
        (congrArg (sourceRGGaussianStep D g j) hIn)
    change TwoWeightKernelBound ((PhysicalT2BulkHistory.raw A V j).normalize ζ) θF θ ρ _ _ _
    rw [hRaw', show s (j+1) = s j / 2 from infraredScale_succ D.shell j]
    exact shellIntegration_split_of_twoWeights (fun i => sourceRGShellPairing D (g i))
      j J B hθle hPair hθ.le hρ' ζ hζ hRes hb hx hJ hB hSmall
  have hSampled :
      TwoWeightKernelBound (coefficientRgSampledIntegratedKernel D g H V (j+1)) θF θ ρ
        (s (j+1)) ((6+C)*b) ((8+C)*x) := by
    obtain ⟨J,B,hIn,hJ,hB⟩ := hS
    exact physicalT3_sampledOutput_split_of_twoWeights D g H V J B j hθle hθ.le hρ'
      hζ hRes hb hx hSmall hIn hPair hJ hB
  have hNext (K N : JetKernel D.shell.p)
      (hK : K = (JetKernel.localize D.shell.p (s (j+1)) (H.localCoefficients (j+1))).add
        (@JetKernel.trim (jetF54SamplingKernel D) _ N D.shell (j+1)))
      (hN : TwoWeightKernelBound N θF θ ρ (s (j+1)) ((6+C)*b) ((8+C)*x)) :
      TwoWeightKernelBound K κF κ ρ (s (j+1)) (CF*b+D₀*zF) (CW*x+D₀*zW) := by
    obtain ⟨J,B,hN,hJ,hB⟩ := hN
    obtain ⟨J',B',hEq,hJ',hB'⟩ := hPrep D j ρ _ _ bL xL hρ' (by positivity)
      (by positivity) hbL hxL J B _ hJ hB hLoc
    refine ⟨J',B',by rwa [hK,hN],hJ'.trans_eq ?_,hB'.trans_eq ?_⟩
    · congr 1
      dsimp [CF,D₀,bL,L]
      ring
    · congr 1
      dsimp [CW,D₀,xL,L]
      ring
  have hL : 1 ≤ L := by
    have h := pow_le_pow_left₀ zero_le_one hρ 2
    dsimp [L]
    nlinarith only [h, pow_nonneg hρ'.le 4]
  have hPayF : bL ≤ CF*b+D₀*zF := by
    calc
      _ ≤ L*bL := le_mul_of_one_le_left hbL hL
      _ ≤ L*bL+MF*((6+C)*b) := le_add_of_nonneg_right (by positivity)
      _ = _ := by dsimp [CF,D₀,bL]; ring
  have hPayW : xL ≤ CW*x+D₀*zW := by
    calc
      _ ≤ L*xL := le_mul_of_one_le_left hxL hL
      _ ≤ L*xL+MW*((8+C)*x) := le_add_of_nonneg_right (by positivity)
      _ = _ := by dsimp [CW,D₀,xL]; ring
  exact ⟨hNormalized,hSampled,hNext _ _ (PhysicalT2BulkHistory.input_succ A V j) hNormalized,
    hNext _ _ (sourceRGSampledSourceFreeInput_eq_add_trim D g H V (j+1)) hSampled,
    hLoc.trans (add_le_add hPayF hPayW)⟩

end TiltedIsing.Impl.RG.Packet3

