-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningAllScales
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningOrdinary
import Mathlib.Tactic

/-! # Compensated native running fields from geometric UV coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The geometric UV source estimate and the sampled shell caps
propagate the actual compensated native field through every shell.
The same support-indexed disc works at every depth. The two seed
inequalities bound the geometric native seed and the sampled auxiliary
used to construct the ordinary Wick rows (§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceFieldDifference_allScales_of_geometricSeed_and_sampledCaps
    (T : Packet8NativeTrajectoryAt hb hx w d) (σ : NNReal) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 < Cpoint)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ j l b,
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    {A L R : ℝ} (hA : 0 < A) (hL : 0 < L) (hR : 0 < R) (hRσ : R < σ)
    (hLR : L * R < 1) (radius : Finset CoefficientRgEdge → NNReal) (hr : ∀ E, 0 < radius E)
    (hPack : ∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ R)
    {U₀ B₀ lin growth η : ℝ} (hB₀ : 0 ≤ B₀) (hlin : 0 ≤ lin)
    (hg : 0 ≤ growth) (hg₂ : growth ≤ 2) (hη : η ≤ 1 / 2)
    (hReserve : lin + 2 * η ≤ growth) (hbMass : A * (L * R) / (1 - L * R) ≤ B₀) :
    let s := infraredScale T.native.shell
    let ζ := T.prescription.normalization
    let τ := Real.sqrt Cgram / ρ
    let θ₀ := (Cpoint / Cint) * s 0
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated
    let u (j : ℕ) := ((U j).normAt κ ρ (s j)).toReal
    let δ (j : ℕ) (E : Finset CoefficientRgEdge) :=
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
        (F := E) j
    let series (j : ℕ) := ∀ E n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t => δ j E t n α x) p 0 (radius E)
    let reserve := 2 * ρ * Real.sqrt (s 0) / min 1 T.fieldWeight.val
    let t := R / (σ : ℝ)
    (Cint / Cgram) / 2 * (U₀ + θ₀ * B₀) ≤ η →
    κ * Real.sqrt (s 0) ≤ T.spatialWeight.val → s 0 ≤ 1 → reserve < 1 →
    (4 * (firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ).toReal / s 0) *
      (reserve ^ 2 / (1 - reserve)) * (t / (1 - t)) ≤ B₀ →
    (∀ j, (U j).FiniteAt κ ρ (s j) ∧ u j ≤ U₀ ∧ (Cint / Cgram) * u j ≤ 1 / 4) →
    (∀ j, let a := 1 / Real.sqrt (2 * ‖ζ j‖)
      (1 / 2 : ℝ) ≤ ‖ζ j‖ ∧ a + τ ≤ 4 / 5 ∧ a + 4 * τ ≤ 1 ∧
        ‖ζ j‖⁻¹ + 2 * jetKernelOneStepSelfConstant * τ ^ 2 ≤ lin) →
    (∀ (E : Finset CoefficientRgEdge) n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t : CoefficientRgFiniteSource E => T.sourceField t n α x) p 0 (radius E)) →
    (∀ {m : ℕ}, m ≠ 0 → ∀ (E : Finset CoefficientRgEdge) (e : Fin m → E),
      let row (z : SourceRGFixedMarkWord) := sourceRGFixedMarkWordWeight κ ρ (s 0) (Subtype.val ∘ e) z *
        ‖coefficientRgSourceTaylorReadout (fun t => T.sourceField t z.1.val
          (fun j => (z.2 j).1) (fun j => (z.2 j).2)) e‖
      Summable row ∧ (∑' z, row z) ≤ A * L ^ m) →
    ∀ j, series j ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j κ ρ e) ∧
        (∑' z, T.runningSourceWordRow j κ ρ e z) * R ^ m ≤ growth ^ j * B₀ := by
  intro s ζ τ θ₀ U u δ series reserve t hSmall hSpace hs₁ hFermion hAux hU hζ hSeed hWord
  let b₀ (m : ℕ) := A * (L * R) ^ m
  have hS : HasSum (fun m : ℕ => b₀ (m + 1)) (A * (L * R) / (1 - L * R)) := by
    have h := hasSum_geometric_of_norm_lt_one (by
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hL hR)]
      exact hLR)
    simpa only [b₀, pow_succ', mul_assoc, div_eq_mul_inv] using h.mul_left (A * (L * R))
  have hOrdinary := T.runningSourceOrdinaryWickWordBudget_allScales_of_sampledCaps σ hσ hρ
    hCpoint G hpoint hR hRσ hB₀ hlin hg hg₂ hη hReserve hMarked hSpace hs₁ hFermion
    hAux hSmall hU hζ
  refine T.runningSourceFieldDifference_allScales_of_seed_and_shellBudgets σ hσ hMarked hρ
    hCpoint G hpoint hR radius hr hPack hB₀ hlin hg hg₂ hη hReserve b₀
    (fun m => by unfold b₀; positivity) hS.summable (hS.tsum_eq.trans_le hbMass)
    hSmall (fun j => ⟨(hU j).1, (hU j).2.1⟩) hζ
    (fun j E => hOrdinary j E (radius E)) hSeed ?_
  intro m hm e
  let E := coefficientRgSourceTupleSupport e
  let eE (i : Fin m) : E := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hAna (n : ℕ) (a : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
      AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E => T.sourceField A n a z) 0 := by
    obtain ⟨p, hp⟩ := hSeed E n a z
    exact hp.analyticAt
  have hEq := T.runningSourceFixedWordMass_zero_of_seed κ ρ (Nat.pos_of_ne_zero hm) e hAna
  obtain ⟨hSum, hBound⟩ := hWord hm E eE
  have hSum' : Summable (T.runningSourceWordRow 0 κ ρ e) :=
    hSum.congr (fun z => (hEq z).symm)
  refine ⟨hSum', ?_⟩
  calc
    _ = (∑' z : SourceRGFixedMarkWord,
        sourceRGFixedMarkWordWeight κ ρ (s 0) (Subtype.val ∘ eE) z *
          ‖coefficientRgSourceTaylorReadout (fun t => T.sourceField t z.1.val
            (fun i => (z.2 i).1) (fun i => (z.2 i).2)) eE‖) * R ^ m :=
      congrArg (· * R ^ m) (tsum_congr hEq)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hBound (pow_nonneg hR.le _)).trans_eq (by
      unfold b₀
      rw [mul_pow, mul_assoc])

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
