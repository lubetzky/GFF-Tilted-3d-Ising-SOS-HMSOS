-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityPhysicalTrimExterior
public import TiltedIsing.Impl.RG.DensityPositiveLagRemainder
public import TiltedIsing.Impl.RG.DensityUnitStepTransport
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysical
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedDivisor
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceEnvelopeCarry
import all TiltedIsing.Impl.RG.DensityPositiveLagRemainder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeTrajectory
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCarrySymmetry

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Packet3

variable {F : Family} {β x y d : ℝ}
variable {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
variable {w : LiquidHoneycombWeights}

/-- The selected physical prefix uses the physical ordinary input and
the same divisor in the current outgoing and next incoming slots. -/
theorem p8YPhysical_preparedOrdinary_and_divisor_of_isMatched
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched) (j : ℕ) :
    let P := (packet8NativeRunYPhysical T).toPrimitive
    P.sourcePrepared j [] = (PhysicalT2BulkHistory.input (movingNativeChart T.outer)
      T.compensated j).value ∧
    1 + P.outgoing j = T.prescription.normalization j ∧
    (P.history (j + 1)).2 = P.outgoing j := by
  intro P
  have hOut : P.outgoing j = T.prescription.normalization j - 1 :=
    packet8NativeRunY_outgoing T j
  have hNext : 1 + (P.history (j + 1)).2 = T.prescription.normalization j :=
    T.nativeState_divisor_eq_prescription hT j
  refine ⟨?_, by rw [hOut]; ring, ?_⟩
  · change ((physicalKernelChart (movingNativeChart T.outer) false).input
      (P.state j).1 (P.state j).2).value = _
    rw [(p8YPhysical_state_of_isMatched T hT j).1]
    rfl
  · rw [hOut, ← hNext]
    ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

namespace TiltedIsing.Impl.RG.Packet3

set_option backward.isDefEq.respectTransparency false in
/-- One physical-chart Taylor trim preserves sampled disc mass for an
actual Item 5 unit. The incoming ordinary kernel and outgoing divisor
are read from the same prefix as the marked column. -/
theorem Item5PrimitivePrefix.unitDiscMass_succ_of_bilinearMass_uniform :
    ∃ κ₀ > (0 : ℝ),
    ∀ (A : AdaptedInfraredCutoffData),
    let D := physicalNativeShellChart A
    ∀ (B : Item5PrimitivePrefix (physicalKernelChart A false)),
      (B.history 0).2 = 0 →
      ∀ {κ ρ c₁ cΓ : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < ρ →
      ∀ {j k : ℕ}, k ≤ j → ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2),
      ∀ (J : JetKernel D.shell.p),
      let s := infraredScale D.shell j
      let ζ := 1 + B.outgoing j
      let U := (B.withUnitSource k e a b).sourcePrepared j [e]
      let g := B.paired j
      let C := sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g J.value U)
      let Z := if k = j then C else sourceRGRawAdd (sourceRGRawNormalize ζ U) C
      JetKernelTreeShellControl g κ s c₁ cΓ →
      B.sourcePrepared j [] = J.value → (B.history (j + 1)).2 = B.outgoing j →
      Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 →
      Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      ‖ζ⁻¹‖ ≤ 2 →
      J.FiniteAt κ ρ s → (c₁ / cΓ) * (J.normAt κ ρ s).toReal ≤ 1 / 2 →
      SourceRGRawExteriorField U →
      (Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) →
      sourceBilinearMass κ s (bilinear e Z) < ⊤ →
      SourceRGRawExteriorField ((B.withUnitSource k e a b).sourcePrepared (j + 1) [e]) ∧
      Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell (j + 1)) 0 z *
          ‖(B.withUnitSource k e a b).sourcePrepared (j + 1) [e] z.1 z.2.1 z.2.2‖ := by
  obtain ⟨κ₀, hκ₀, hTrim⟩ := physicalSourceR_discMass_of_bilinearMass_uniform
  refine ⟨κ₀, hκ₀, ?_⟩
  intro A D B hz κ ρ c₁ cΓ hκ hCap hρ j k hkj e he a b J s ζ U g C Z
    G hOrd hHist hSelf hBranch hζ hJ hSmall hExt hU hBil
  have hC : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 z * ‖C z.1 z.2.1 z.2.2‖ :=
    sourceRGRawNormalizedMarkedContraction_halfDiscMass_of_discMass
      G hκ hρ ζ hSelf hBranch J hJ hSmall U hU
  have hCext : SourceRGRawExteriorField C := normalizedMarkedContraction_exterior g ζ J hExt
  let t := s / 2
  have ht : 0 < t := half_pos G.scale_pos
  have hw (z : HmsosSampledSourceCoefficient) : 0 ≤ hmsosSampledSourceDiscWeight κ ρ t 0 z := by
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have hCarry : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ t 0 z *
        ‖sourceRGRawNormalize ζ U z.1 z.2.1 z.2.2‖ := by
    refine (hU.mul_left 4).of_nonneg_of_le (fun z => mul_nonneg (hw z) (norm_nonneg _)) ?_
    intro z
    simp only [sourceRGRawNormalize, norm_mul, norm_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hmsosSampledSourceDiscWeight_normalized_half_le hκ.le hρ.le G.scale_pos 0 ζ hζ z)
      (norm_nonneg _)
  have hZ : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ t 0 z * ‖Z z.1 z.2.1 z.2.2‖ := by
    by_cases hk : k = j
    · simpa only [Z, ite_eq_left hk] using hC
    · simp only [Z, ite_eq_right hk]
      refine (hCarry.add hC).of_nonneg_of_le (fun z => mul_nonneg (hw z) (norm_nonneg _)) ?_
      intro z
      change hmsosSampledSourceDiscWeight κ ρ t 0 z *
        ‖sourceRGRawNormalize ζ U z.1 z.2.1 z.2.2 + C z.1 z.2.1 z.2.2‖ ≤
        hmsosSampledSourceDiscWeight κ ρ t 0 z * ‖sourceRGRawNormalize ζ U z.1 z.2.1 z.2.2‖ +
        hmsosSampledSourceDiscWeight κ ρ t 0 z * ‖C z.1 z.2.1 z.2.2‖
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw z)
  have hZext : SourceRGRawExteriorField Z := by
    by_cases hk : k = j
    · simpa only [Z, ite_eq_left hk] using hCext
    · simpa only [Z, ite_eq_right hk] using sourceRGRawExteriorField.normalize_add hExt hCext ζ
  have hNext : (B.withUnitSource k e a b).sourcePrepared (j + 1) [e] =
      (physicalKernelChart A false).sourceR (j + 1) e Z := by
    by_cases hk : k = j
    · subst k
      rw [B.withUnitSource_sourcePrepared_succ_birth_eq_normalizedTrim
        hz j e a b hHist, hOrd]
      simp only [Z, C, U, g, ζ, ite_eq_left rfl]
    · rw [B.withUnitSource_sourcePrepared_succ_eq_normalizedCarry (lt_of_le_of_ne hkj hk)
        e a b hHist, hOrd]
      congr 1
      funext n α x
      simp only [Z, C, U, g, ζ, ite_eq_right hk, sourceRGRawAdd, sourceRGRawNormalize]
      exact mul_add _ _ _
  rw [hNext]
  refine ⟨KernelChart.sourceR_exteriorField _ _ _ _ hZext, ?_⟩
  have hMass := hTrim A hκ hCap hρ j e Z hZext hBil
    (by simpa only [he, add_zero, infraredScale_succ, t, s] using hZ)
  simpa only [he, add_zero] using hMass

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3

variable {F : Family} {β x y d : ℝ}
variable {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
variable {w : LiquidHoneycombWeights}

set_option backward.isDefEq.respectTransparency false in
/-- Absolute disc mass propagates through the trim on the selected
unit prefix once the incoming bilinear slice of the untrimmed step is
summable. At birth the unit has no carried remainder. -/
theorem p8YPhysical_unitDiscMass_succ_of_bilinearMass_uniform :
    ∃ κ₀ > (0 : ℝ),
    ∀ {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched),
    let A := movingNativeChart T.outer
    let D := T.native
    let B := (packet8NativeRunYPhysical T).toPrimitive
    ∀ {κ ρ c₁ cΓ : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < ρ →
      ∀ {j k : ℕ}, k ≤ j → ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2),
      let s := infraredScale D.shell j
      let ζ := T.prescription.normalization j
      let J := PhysicalT2BulkHistory.input A T.compensated j
      let U := (B.withUnitSource k e a b).sourcePrepared j [e]
      let g := sourceRGPairing D T.shells j
      let C := sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g J.value U)
      let Z := if k = j then C else sourceRGRawAdd (sourceRGRawNormalize ζ U) C
      SourceRGShellBounds D j κ c₁ cΓ (T.shells j) →
      Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 →
      Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      ‖ζ⁻¹‖ ≤ 2 →
      J.FiniteAt κ ρ s → (c₁ / cΓ) * (J.normAt κ ρ s).toReal ≤ 1 / 2 →
      SourceRGRawExteriorField U →
      (Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) →
      sourceBilinearMass κ s (bilinear e Z) < ⊤ →
      SourceRGRawExteriorField ((B.withUnitSource k e a b).sourcePrepared (j + 1) [e]) ∧
      Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell (j + 1)) 0 z *
          ‖(B.withUnitSource k e a b).sourcePrepared (j + 1) [e] z.1 z.2.1 z.2.2‖ := by
  obtain ⟨κ₀, hκ₀, hStep⟩ := Item5PrimitivePrefix.unitDiscMass_succ_of_bilinearMass_uniform
  refine ⟨κ₀, hκ₀, ?_⟩
  intro F β x y d hb hx w T hT A D B κ ρ c₁ cΓ hκ hCap hρ j k hkj e he a b s ζ J U g C Z
    hShell hSelf hBranch hζ hJ hSmall hExt hU hBil
  obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := hShell.1.2
  obtain ⟨hOrd, hOut, hHist⟩ := p8YPhysical_preparedOrdinary_and_divisor_of_isMatched T hT j
  have hPair := (p8YPhysical_state_of_isMatched T hT j).2
  have hG : JetKernelTreeShellControl (B.paired j) κ s c₁ cΓ := by
    rw [show B.paired j = g from hPair]
    exact G
  apply hStep A B (packet8NativeRunYPhysical_initialRatio T) hκ hCap hρ hkj e he a b J
    hG hOrd hHist
  · rwa [hOut]
  · rwa [hOut]
  · rwa [hOut]
  · exact hJ
  · exact hSmall
  · exact hExt
  · exact hU
  · rw [hOut, hPair]
    exact hBil

/-- The uniform disc-mass bound specialized to the matched member. -/
theorem p8YPhysical_unitDiscMass_succ_of_bilinearMass
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched) :
    let A := movingNativeChart T.outer
    let D := T.native
    let B := (packet8NativeRunYPhysical T).toPrimitive
    ∃ κ₀ > (0 : ℝ), ∀ {κ ρ c₁ cΓ : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < ρ →
      ∀ {j k : ℕ}, k ≤ j → ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2),
      let s := infraredScale D.shell j
      let ζ := T.prescription.normalization j
      let J := PhysicalT2BulkHistory.input A T.compensated j
      let U := (B.withUnitSource k e a b).sourcePrepared j [e]
      let g := sourceRGPairing D T.shells j
      let C := sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g J.value U)
      let Z := if k = j then C else sourceRGRawAdd (sourceRGRawNormalize ζ U) C
      SourceRGShellBounds D j κ c₁ cΓ (T.shells j) →
      Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 →
      Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      ‖ζ⁻¹‖ ≤ 2 →
      J.FiniteAt κ ρ s → (c₁ / cΓ) * (J.normAt κ ρ s).toReal ≤ 1 / 2 →
      SourceRGRawExteriorField U →
      (Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) →
      sourceBilinearMass κ s (bilinear e Z) < ⊤ →
      SourceRGRawExteriorField ((B.withUnitSource k e a b).sourcePrepared (j + 1) [e]) ∧
      Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell (j + 1)) 0 z *
          ‖(B.withUnitSource k e a b).sourcePrepared (j + 1) [e] z.1 z.2.1 z.2.2‖ := by
  obtain ⟨cap, hcap, h⟩ := p8YPhysical_unitDiscMass_succ_of_bilinearMass_uniform
  exact ⟨cap, hcap, h T hT⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
