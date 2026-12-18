-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningAllocations
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWordMajorants
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkOrdinary
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkAllScales
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeTrajectory
import Mathlib.Tactic

/-! # Transport of order-zero Wick bounds between source endpoints -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped NNReal ENNReal

/-- The ordinary Wick word budget depends on the source field only
through the input at zero. Its summability also holds on every source
radius, since no positive Taylor coefficient enters the budget. -/
theorem SourceRGOrdinaryWickWordBudget.of_input_zero_eq
    {p : Fin 2 → ℝ × ℝ} {G : JetKernelOneStepPairingData p}
    {E : Finset CoefficientRgEdge} {input input' : CoefficientRgFiniteSource E → SourceRGRawKernel}
    {ρ s : ℝ} {ζ : ℂ} {R R' : NNReal}
    (h : SourceRGOrdinaryWickWordBudget G input ρ s ζ R)
    (hzero : input' 0 = input 0) :
    SourceRGOrdinaryWickWordBudget G input' ρ s ζ R' := by
  unfold SourceRGOrdinaryWickWordBudget at h ⊢
  refine ⟨?_, fun n α x => ?_⟩
  · intro r d a x
    simpa only [hzero] using h.1 (r := r) d a x
  · simpa only [sourceRGOutgoingWickBasisMass, coefficientRgSourceTaylorReadout_zero_order,
      pow_zero, mul_one, hzero] using h.2 n α x

namespace Packet8NativeTrajectoryAt

local instance nativeOrdinaryFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The ordinary branch of the compensated native Wick estimate can be
supplied by the sampled fixed-source bounds on the same ordinary
history. The auxiliary seed used in those bounds contributes only its
zero value to this transport. -/
theorem runningSourceOrdinaryWickWordBudget_of_sampledAuxiliary
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order))) :
    let s := infraredScale T.native.shell j
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let ζ := T.prescription.normalization j
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt Cgram / ρ
    let seed (E : Finset CoefficientRgEdge) :=
      coefficientRgFirstStepSourceField T.bulk T.native.shell.p (F := E)
    U.FiniteAt κ ρ s → (Cint / Cgram) * (U.normAt κ ρ s).toReal ≤ 1 / 4 →
    ζ ≠ 0 → a + τ ≤ 4 / 5 → a + 4 * τ ≤ 1 →
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated (seed E) j t n α x) 0) →
    ∀ E (R : NNReal), SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
      (T.runningSourceInput j E) ρ s ζ R := by
  intro s U ζ a τ seed hU hSmall hζ hSelf hBranch hAnal E R
  have h := sourceRGOrdinaryWickWordBudget_of_sampledBudgets T.split (T.packetOne.K T.weight)
    T.packetOne.packingSize (T.packetOne.packing T.weight) T.sites T.parameter T.native T.shells
    T.prescription T.compensated j hρ G hpoint (E := E) R hU hSmall hζ hSelf hBranch hAnal
  apply h.of_input_zero_eq
  rw [T.runningSourceInput_zero]
  change U.value = sourceRGRawAdd U.value
    (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated (seed E) j 0)
  have hseed : seed E 0 = fun _ _ _ => 0 :=
    coefficientRgFirstStepSourceField_zero T.bulk T.native.shell.p E
  rw [sourceRGSourceFieldDifference_zero _ _ _ _ _ hseed j]
  funext n a x
  exact (add_zero _).symm

/-- Uniform sampled shell and initial marked caps produce the
ordinary Wick budget for the compensated recursion. The auxiliary
uncorrected source recursion is constructed on the same ordinary
history and is used only to evaluate its source-free Wick terms. -/
theorem runningSourceOrdinaryWickWordBudget_allScales_of_sampledCaps
    (T : Packet8NativeTrajectoryAt hb hx w d) (σ : NNReal) (hσ : 0 < σ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 < Cpoint)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ j l b,
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    {R : ℝ} (hR : 0 < R) (hRσ : R < σ)
    {U₀ B₀ lin growth η : ℝ} (hB₀ : 0 ≤ B₀) (hlin : 0 ≤ lin)
    (hg : 0 ≤ growth) (hg₂ : growth ≤ 2) (hη : η ≤ 1 / 2)
    (hReserve : lin + 2 * η ≤ growth) :
    let s := infraredScale T.native.shell
    let W := firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ
    let τ := Real.sqrt Cgram / ρ
    let θ₀ := (Cpoint / Cint) * s 0
    let ratio := Cint / Cgram
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated
    let u (j : ℕ) := ((U j).normAt κ ρ (s j)).toReal
    let reserve := 2 * ρ * Real.sqrt (s 0) / min 1 T.fieldWeight.val
    let t := R / (σ : ℝ)
    W < ⊤ → κ * Real.sqrt (s 0) ≤ T.spatialWeight.val → s 0 ≤ 1 → reserve < 1 →
    (4 * W.toReal / s 0) * (reserve ^ 2 / (1 - reserve)) * (t / (1 - t)) ≤ B₀ →
    ratio / 2 * (U₀ + θ₀ * B₀) ≤ η →
    (∀ j, (U j).FiniteAt κ ρ (s j) ∧ u j ≤ U₀ ∧ ratio * u j ≤ 1 / 4) →
    (∀ j, let ζ := T.prescription.normalization j
      let a := 1 / Real.sqrt (2 * ‖ζ‖)
      (1 / 2 : ℝ) ≤ ‖ζ‖ ∧ a + τ ≤ 4 / 5 ∧ a + 4 * τ ≤ 1 ∧
        ‖ζ‖⁻¹ + 2 * jetKernelOneStepSelfConstant * τ ^ 2 ≤ lin) →
    ∀ j E (r : NNReal), SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
      (T.runningSourceInput j E) ρ (s j) (T.prescription.normalization j) r := by
  intro s W τ θ₀ ratio U u reserve t hW hSpace hs₁ hFermion hSeed hSmall hU hζ
  let radius (E : Finset CoefficientRgEdge) : NNReal :=
    ⟨R / ((E.card : ℝ) + 1), div_nonneg hR.le (by positivity)⟩
  have hr (E : Finset CoefficientRgEdge) : 0 < radius E := by
    change 0 < R / ((E.card : ℝ) + 1)
    positivity
  have hPack (E : Finset CoefficientRgEdge) : (E.card : ℝ) * (radius E : ℝ) ≤ R := by
    change (E.card : ℝ) * (R / ((E.card : ℝ) + 1)) ≤ R
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hR.le]
  have hrσ (E : Finset CoefficientRgEdge) : radius E ≤ σ := by
    change R / ((E.card : ℝ) + 1) ≤ (σ : ℝ)
    exact (div_le_self hR.le (by linarith [Nat.cast_nonneg (α := ℝ) E.card])).trans hRσ.le
  have hStock := sourceRGSourceFieldDifference_allScales_of_markedNorm_and_countedBudgets
    T.split (T.packetOne.K T.weight) T.packetOne.packingSize (T.packetOne.packing T.weight)
    T.sites T.parameter T.native T.shells T.prescription T.compensated hρ hCpoint G hpoint
    T.spatialWeight T.fieldWeight σ hσ hR hRσ radius hr hPack hrσ
    hB₀ hlin hg hg₂ hη hReserve hW hSpace hs₁ hFermion hSeed hSmall hU hζ
  intro j E r
  obtain ⟨hζ₁, hSelf, hBranch, _⟩ := hζ j
  have hζ₀ : T.prescription.normalization j ≠ 0 := by
    apply norm_ne_zero_iff.mp
    linarith
  refine T.runningSourceOrdinaryWickWordBudget_of_sampledAuxiliary j hρ (G j) (hpoint j)
    (hU j).1 (hU j).2.2 hζ₀ hSelf hBranch ?_ E r
  intro E' n α x
  obtain ⟨p, hp⟩ := (hStock j).1 E' n α x
  exact hp.analyticAt

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG
