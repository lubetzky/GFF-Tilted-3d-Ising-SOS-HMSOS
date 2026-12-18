-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeGrowth
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningFromSeed
import Mathlib.Tactic

/-! # Compensated native running fields from geometric UV coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- Run the geometric UV seed on the packed support disc using the selected
wide shell budgets and the matched normalization reserve. -/
theorem runningSourceFieldDifference_sevenSixths_of_geometricSeed_and_wideCaps
    (T : Packet8NativeTrajectoryAt hb hx w d) (C : JetFlowConstants)
    (hz : ∀ k, |T.normalization.z k| ≤ 1 / 100) (σ : NNReal) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {Cpoint : ℝ} (hCpoint : 0 < Cpoint)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) C.κ
      (infraredScale T.native.shell j) C.c₁ C.cΓ)
    (hpoint : ∀ j l b,
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight C.κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    {A L R : ℝ} (hA : 0 < A) (hL : 0 < L) (hR : 0 < R) (hRσ : R < σ)
    (hLR : L * R ≤ 1 / 4) {U₀ B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hbMass : A * (L * R) / (1 - L * R) ≤ B₀) :
    let radius (E : Finset CoefficientRgEdge) : NNReal := ⟨R / ((E.card : ℝ) + 1), by positivity⟩
    let s := infraredScale T.native.shell
    let θ₀ := (Cpoint / C.c₁) * s 0
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated
    let u (j : ℕ) := ((U j).normAt C.κ C.ρ (s j)).toReal
    let δ (j : ℕ) (E : Finset CoefficientRgEdge) :=
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
        (F := E) j
    let series (j : ℕ) := ∀ E n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t => δ j E t n α x) p 0 (radius E)
    let reserve := 2 * C.ρ * Real.sqrt (s 0) / min 1 T.fieldWeight.val
    let t := R / (σ : ℝ)
    (C.c₁ / C.cΓ) / 2 * (U₀ + θ₀ * B₀) ≤ 1 / 160 →
    C.κ * Real.sqrt (s 0) ≤ T.spatialWeight.val → s 0 ≤ 1 → reserve < 1 →
    (4 * (firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ).toReal / s 0) *
      (reserve ^ 2 / (1 - reserve)) * (t / (1 - t)) ≤ B₀ →
    (∀ j, (U j).FiniteAt C.κ C.ρ (s j) ∧ u j ≤ U₀ ∧ (C.c₁ / C.cΓ) * u j ≤ 1 / 4) →
    (∀ (E : Finset CoefficientRgEdge) n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t : CoefficientRgFiniteSource E => T.sourceField t n α x) p 0 (ENNReal.ofReal (1 / (2 * L * ((E.card : ℝ) + 1))))) →
    (∀ {m : ℕ}, m ≠ 0 → ∀ (E : Finset CoefficientRgEdge) (e : Fin m → E),
      let row (z : SourceRGFixedMarkWord) := sourceRGFixedMarkWordWeight C.κ C.ρ (s 0) (Subtype.val ∘ e) z *
        ‖coefficientRgSourceTaylorReadout (fun t => T.sourceField t z.1.val
          (fun j => (z.2 j).1) (fun j => (z.2 j).2)) e‖
      Summable row ∧ (∑' z, row z) ≤ A * L ^ m) →
    ∀ j, series j ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j C.κ C.ρ e) ∧
        (∑' z, T.runningSourceWordRow j C.κ C.ρ e z) * R ^ m ≤ (7 / 6 : ℝ) ^ j * B₀ := by
  intro radius s θ₀ U u δ series reserve t hSmall hSpace hs₁ hFermion hAux hU hSeed hWord
  have hr (E : Finset CoefficientRgEdge) : 0 < radius E := by
    exact div_pos hR (by positivity)
  have hPack (E : Finset CoefficientRgEdge) : (E.card : ℝ) * (radius E : ℝ) ≤ R := by
    change (E.card : ℝ) * (R / ((E.card : ℝ) + 1)) ≤ R
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hSeed' (E : Finset CoefficientRgEdge) n α x :
      ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
        (fun z : CoefficientRgFiniteSource E => T.sourceField z n α x) p 0 (radius E) := by
    obtain ⟨p, hp⟩ := hSeed E n α x
    refine ⟨p, hp.mono (by exact_mod_cast hr E) ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    change R / ((E.card : ℝ) + 1) ≤ 1 / (2 * L * ((E.card : ℝ) + 1))
    have hRL : R ≤ 1 / (2 * L) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [hLR]
    calc
      _ ≤ (1 / (2 * L)) / ((E.card : ℝ) + 1) :=
        div_le_div_of_nonneg_right hRL (by positivity)
      _ = _ := by field_simp
  obtain ⟨hζ, hlin, hg, hg₂, hη, hRes, -⟩ := T.nativeWordGrowth_sevenSixths C hz
  exact T.runningSourceFieldDifference_allScales_of_geometricSeed_and_sampledCaps σ hσ hMarked
    (zero_lt_one.trans_le C.rho_ge_one) hCpoint G hpoint hA hL hR hRσ
    (hLR.trans_lt (by norm_num)) radius hr hPack hB₀ hlin hg hg₂ hη hRes hbMass
    hSmall hSpace hs₁ hFermion hAux hU hζ hSeed' hWord

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
