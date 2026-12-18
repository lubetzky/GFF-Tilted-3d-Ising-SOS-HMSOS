-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedLocals
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
public import TiltedIsing.Impl.Transfer.LastModeMovingCommonSampler
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedMultiplier
import TiltedIsing.Impl.RG.CriticalFlowOriginalTrim
import TiltedIsing.Impl.Transfer.LastModeMovingCommonTrim
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
import Mathlib.Tactic

/-! # The original ordinary input through the physical stopping shell -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Transfer Weak51
open scoped ENNReal

/-- On the supplied matched history, the trim recurrence only uses the
previous physical input, the actual divisor and the supplied shell bounds.
The first physical trim is paid at a stronger spatial weight. -/
theorem nativePrepared_stoppedOriginalCap_of_localBounds
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched)
    (C : JetFlowConstants) (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (J : ℕ) {e i a : ℝ} (he : 0 ≤ e) (hi : 0 ≤ i) (ha : 0 ≤ a) (he₉₆ : e ≤ 1/96) :
    let D := T.native
    let A := movingNativeChart T.outer
    let V := T.compensated
    let s := infraredScale D.shell
    let θ := Real.sqrt 2 * C.κ
    let b := C.CLoc * e + i
    let L := C.c₁ / C.cΓ
    L * a ≤ 1 → L * b ≤ 1 →
    C.cR * ((6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ)^2) * a) ≤ i →
    ((2 : ℝ)^(-(15/16 : ℝ)) + 4*C.cR*jetKernelOneStepSelfConstant*(Real.sqrt C.cΓ/C.ρ)^2) *
      i + 2*C.cR*L*b^2 ≤ i →
    V.normAt θ C.ρ (s 0) ≤ ENNReal.ofReal a →
    (0 < J → SourceRGShellBounds D 0 θ C.c₁ C.cΓ (T.shells 0)) →
    (∀ j < J, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (T.shells j)) →
    (∀ j < J, ‖T.prescription.normalization j - 1‖ ≤ e) →
    (∀ j ≤ J, (T.prescription.localCoefficients j).magnitude ≤ e) →
    ∀ j ≤ J, (PhysicalT2BulkHistory.input A V j).normAt C.κ C.ρ (s j) ≤
      ENNReal.ofReal (max a b) := by
  intro D A V s θ b L haSmall hbSmall hFirst hRec hSeed hWide hShell hNorm hLocal
  let sampler : JetSamplingKernel := jetF54SamplingKernel D
  let u := PhysicalT2BulkHistory.input A V
  let g := PhysicalT2BulkHistory.shells A V
  let N := PhysicalT2BulkHistory.normalized A V
  let H := PhysicalT2BulkHistory.prescription A V
  let Q k := (N k).trim D.shell k
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hR : 0 ≤ C.cR := by unfold JetFlowConstants.cR; positivity [C.cS_pos,C.mom₁_pos,C.mom₂_pos]
  have hCLoc : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hb : 0 ≤ b := add_nonneg (mul_nonneg hCLoc he) hi
  have hs (k : ℕ) : 0 < s k := div_pos D.shell.dStar.property (by positivity)
  have hθ : C.κ ≤ θ := le_mul_of_one_le_left C.κ_pos.le (Real.one_le_sqrt.mpr (by norm_num))
  have hg (k : ℕ) : g k = T.shells k := by
    have h := T.nativeChartHybridMultiplier_eq_shells hM k
    cases k <;> exact h
  have h0 : u 0 = V := physicalT2_firstInput A V _
  have hζ (k : ℕ) (hk : k < J) : ‖H.normalization k - 1‖ ≤ e := by
    change ‖PhysicalT2BulkHistory.divisor A V k - 1‖ ≤ e
    rw [T.nativeState_divisor_eq_prescription hM]
    exact hNorm k hk
  have hGram (k : ℕ) (hk : k < J) :
      (2 * ‖H.normalization k‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt C.cΓ/C.ρ) ≤ 1 := by
    linarith [jetSharp_normalization_reserve _ ((hζ k hk).trans he₉₆), C.gram_reserve]
  have hN (k : ℕ) : N (k+1) = (sourceRGGaussianStep D g k (u k)).normalize (H.normalization k) :=
    congrArg (fun B : JetKernel D.shell.p => B.normalize (H.normalization k))
      (PhysicalT2BulkHistory.raw_eq A V k)
  have hTrim (k : ℕ) (B : JetKernel D.shell.p) :
      (B.trim D.shell (k+1)).normAt C.κ C.ρ (s k / 2) ≤
        ENNReal.ofReal C.cR * B.pretrimNorm C.κ C.ρ (s k) := by
    rw [← infraredScale_succ, ← lastMode_commonF54Trim_eq_on_chart]
    exact @JetFlowCalculusBounds.trim_bound lastMode_commonF54SamplingKernel C hC D.shell k
      ((lastMode_commonF54SamplingKernel_eq_on_chart D (k+1)).2.2.mpr
        (jetF54SamplingKernel_valid D (k+1))) D.shell.p B
  have hScale (k : ℕ) : s (k+1) = s k / 2 := infraredScale_succ D.shell k
  have hInputEq (k : ℕ) : u (k+1) =
      (JetKernel.localize D.shell.p (s (k+1)) (H.localCoefficients (k+1))).add (Q (k+1)) :=
    PhysicalT2BulkHistory.input_succ A V k
  have hInput (k : ℕ) (hk : k+1 ≤ J)
      (hQ : (Q (k+1)).normAt C.κ C.ρ (s (k+1)) ≤ ENNReal.ofReal i) :
      (u (k+1)).normAt C.κ C.ρ (s (k+1)) ≤ ENNReal.ofReal b := by
    rw [hInputEq k,
      ENNReal.ofReal_add (mul_nonneg hCLoc he) hi]
    have hl : (H.localCoefficients (k+1)).magnitude ≤ e :=
      (T.nativeState_localCoefficients_eq_prescription hM (k+1)).symm ▸ hLocal (k+1) hk
    exact (JetKernel.add_normAt_le _ _ _ _ _ (hs (k+1)).le).trans
      (add_le_add ((JetKernel.localize_normAt_le _ _ _ _ (hs (k+1)) _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hl hCLoc))) hQ)
  have hQ (k : ℕ) (hk : k+1 ≤ J) :
      (Q (k+1)).normAt C.κ C.ρ (s (k+1)) ≤ ENNReal.ofReal i := by
    induction k with
    | zero =>
      have hUntrim : (N 1).normAt θ C.ρ (s 1) ≤
          ENNReal.ofReal ((6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ)^2) * a) := by
        rw [hN 0, h0]
        exact physicalT2_normalizedStep_norm_le D g 0 _ _ hρ
          (hg 0 ▸ hWide hk) ((hζ 0 hk).trans he₉₆) (hGram 0 hk) ha haSmall hSeed
      have hPretrim : (N 1).pretrimNorm C.κ C.ρ (s 0) = (N 1).normAt θ C.ρ (s 1) :=
        (JetKernel.pretrimNorm_eq_normAt_sqrt_two (N 1) C.κ C.ρ (s 0)).trans
          (congrArg ((N 1).normAt θ C.ρ) (infraredScale_succ D.shell 0).symm)
      have hT := hTrim 0 (N 1)
      change ((N 1).trim D.shell 1).normAt C.κ C.ρ (s 0 / 2) ≤ _ at hT
      rw [← hScale 0] at hT
      have hT' := hT.trans_eq (congrArg (fun u => ENNReal.ofReal C.cR * u) hPretrim)
      exact hT'.trans ((mul_le_mul_right hUntrim _).trans
        (by rw [← ENNReal.ofReal_mul hR]; exact ENNReal.ofReal_le_ofReal hFirst))
    | succ k ih =>
      have hPrev := ih (Nat.le_of_succ_le hk)
      have hBound := hInput k (Nat.le_of_succ_le hk) hPrev
      have hk' : k+1 < J := hk
      have hStep := physicalPacketFour_trimStep_of_shellControl D g (k+1) (Q (k+1))
        ((N (k+1)).trim_isIrrelevant D.shell (k+1)) (H.localCoefficients (k+1))
        (H.normalization (k+1)) C.κ_pos hρ hR hi hb (hg (k+1) ▸ hShell (k+1) hk')
        he₉₆ (hζ (k+1) hk') (hGram (k+1) hk')
        (hTrim (k+1)) hPrev
        (by rw [← hInputEq k]; exact hBound) hbSmall
      have hNext := hN (k+1)
      rw [hInputEq k] at hNext
      change (((sourceRGGaussianStep D g (k+1) _).normalize _).trim D.shell (k+1+1)).normAt
        C.κ C.ρ (s (k+1)/2) ≤ _ at hStep
      rw [← hNext, ← hScale (k+1)] at hStep
      exact hStep.trans (ENNReal.ofReal_le_ofReal hRec)
  intro j hj
  cases j with
  | zero =>
    rw [show PhysicalT2BulkHistory.input A V 0 = V from h0]
    exact ((V.normAt_le_of_spatialWeight_le (hs 0).le hθ).trans hSeed).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  | succ k =>
    exact (hInput k hj (hQ k hj)).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
