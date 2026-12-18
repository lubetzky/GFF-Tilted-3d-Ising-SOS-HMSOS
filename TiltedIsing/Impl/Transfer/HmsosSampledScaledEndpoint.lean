-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledScaledAnchor
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
public import TiltedIsing.Impl.Transfer.LastModeMovingF54MatchedFlow
import Mathlib.Tactic

/-! # Spatial weights for the matched endpoint and the ordinary initial trim -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Filter Lozenge
open scoped ENNReal

/-- Scaled row and exterior bounds allow the dimensionless matched endpoint
weight to precede the cutoff. An anchored exponent proportional to the
square root of the outer scale leaves room both for the endpoint conversion
and for the factor `√2` in the outer-to-half-chart comparison
(§5.4.1 [`sec:infrared-scales`]; Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem hmsosI103SampledEndpointWeights_of_scaledRows
    {row exterior pressure : ℝ} (hrow : 0 < row) (hext : 0 < exterior) (hp : 0 < pressure) :
    ∃ (aBase : ℝ) (κ : {x : ℝ // 0 < x}), 0 < aBase ∧
      (∀ κFlow : ℝ, κFlow ≤ aBase / 8 → Real.sqrt 2 * κFlow ≤ κ.val) ∧
      ∀ s : {x : ℝ // 0 < x}, s.val ≤ 1 →
        ∃ (a : {x : ℝ // 0 < x}) (η : ℝ),
          a.val = aBase * Real.sqrt s.val ∧ 0 < η ∧
          2 * a.val ≤ min row exterior * Real.sqrt s.val ∧
          2 * a.val ≤ 1 ∧ 12 * a.val ≤ pressure / 4 ∧
          2 * κ.val * Real.sqrt s.val + η ≤ a.val := by
  let aBase := min (min row exterior / 2) (min (1 / 2) (pressure / 48))
  have hBase : 0 < aBase := lt_min (by positivity [lt_min hrow hext]) (lt_min (by norm_num) (by positivity))
  let κ : {x : ℝ // 0 < x} := ⟨aBase / 4, by positivity⟩
  refine ⟨aBase, κ, hBase, ?_, ?_⟩
  · intro κFlow hκ
    have hroot : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    calc
      Real.sqrt 2 * κFlow ≤ Real.sqrt 2 * (aBase / 8) :=
        mul_le_mul_of_nonneg_left hκ (Real.sqrt_nonneg _)
      _ ≤ 2 * (aBase / 8) := mul_le_mul_of_nonneg_right hroot (by positivity)
      _ = κ.val := by dsimp [κ]; ring
  · intro s hs
    let a : {x : ℝ // 0 < x} := ⟨aBase * Real.sqrt s.val, mul_pos hBase (Real.sqrt_pos.2 s.property)⟩
    have hle : a.val ≤ aBase := mul_le_of_le_one_right hBase.le ((Real.sqrt_le_one).2 hs)
    have hEdges : aBase ≤ min row exterior / 2 := min_le_left _ _
    have hOne : aBase ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hPressure : aBase ≤ pressure / 48 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨a, a.val / 2, rfl, by positivity [a.property], ?_, by linarith, by linarith, ?_⟩
    · have h : 2 * aBase ≤ min row exterior := by linarith
      simpa only [a, mul_assoc] using mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg s.val)
    · dsimp [κ, a]
      ring_nf
      exact le_rfl

/-- At the receiving first step, the anchored bound gives both ordinary
endpoint estimates needed by the signed comparison. Local compensation
preserves finiteness and cancels under the initial trim
(the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem hmsosI103SampledReceivingTrim_of_anchored
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {ι : Type} {Cf : FirstStepFamilyConstants} (K : FirstStepFamilyData ι Cf) (y : ι)
    (Y : PhysicalChartParameter) (D : AdaptedInfraredCutoffData)
    (a c r : {x : ℝ // 0 < x})
    (hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'))
    (ε : ConditionalRGDegreeParameter) (C : JetFlowConstants)
    (hCalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hρ : C.ρ ≤ ε.val⁻¹) (hc : 4 / ε.val ≤ c.val)
    (hs : D.shell.dStar.val ≤ 1) {η δ : ℝ} (hη : 0 < η)
    (hm : 2 * C.κ * Real.sqrt D.shell.dStar.val + η ≤ a.val)
    (hBound : ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (D.shell.dStar.val ^ 2)⁻¹) *
      anchoredKernelNorm (movingFirstStepSignedKernel Q K L packing 1 sites y) a c ≤ ENNReal.ofReal δ)
    (hAnchor : anchoredKernelNorm (movingFirstStepSignedKernel Q K L packing 1 sites y) a c ≠ ⊤) :
    let s := infraredScale D.shell 0
    let U := movingFirstStepPhysicalInteraction Q L packing K y sites a c r D.shell.p hp hAnchor
    let V := coefficientRgCompensatedInitialInteraction U.toJetKernel s Y
    V.FiniteAt C.κ C.ρ s ∧
      (@JetKernel.trim lastMode_commonF54SamplingKernel _ V D.shell 0).normAt C.κ C.ρ s ≤
        ENNReal.ofReal (3 * C.cS * δ) := by
  intro s U V
  have hsEq : s = D.shell.dStar.val := by simp [s, infraredScale]
  have hsPos : 0 < s := hsEq.symm ▸ D.shell.dStar.property
  have hρpos : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  let κ : {x : ℝ // 0 < x} := ⟨C.κ, C.κ_pos⟩
  obtain ⟨hEndpoint, _, hU⟩ := coefficientRgMovingFirstStep_endpoint_of_anchored Q L packing sites
    K y a c r D.shell.p hp ε D.shell.dStar κ η C.ρ hs hη hm hc hρpos.le hρ hAnchor
  have hU' : U.toJetKernel.FiniteAt C.κ C.ρ s := hsEq.symm ▸ hU
  let J := JetKernel.localize D.shell.p s (coefficientRgCompensatingJet Y)
  have hJ : J.FiniteAt C.κ C.ρ s := JetKernel.localize_finiteAt _ _ _ _ _
  have hScale : (⟨infraredScale D.shell 0, div_pos D.shell.dStar.property (by positivity)⟩ :
      {x : ℝ // 0 < x}) = D.shell.dStar := Subtype.ext hsEq
  refine ⟨hU'.add hJ hsPos.le, ?_⟩
  exact lastMode_compensatedInitialTrim_le_of_endpoint C hCalc D U
    (coefficientRgCompensatingJet Y) ε δ hρ hU'
    (hScale.symm ▸ (hEndpoint.trans hBound))

end TiltedIsing.Impl.Transfer
