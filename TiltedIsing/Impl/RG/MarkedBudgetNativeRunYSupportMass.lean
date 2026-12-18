-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningSupport
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkSeriesBudget
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningEvolution
import Mathlib.Tactic

/-! # Packed native Taylor masses from a running word bound -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51
open scoped NNReal ENNReal

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}

/-- Spending half the incoming word radius makes the uniform word
bound summable over source order. The support packing then controls
both actual counted Wick families on the retained source disc. -/
theorem Packet8NativeTrajectoryAt.runningSourceWickSupportMass_of_uniformWordBound
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : NNReal) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ c₁ cΓ Cp R B : ℝ} (hρ : 0 < ρ) (hCp : 0 < Cp) (hR : 0 < R) (hB : 0 ≤ B)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) c₁ cΓ)
    (hpoint : ∀ l v : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l v‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - v.2) ≤
        Cp * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + v.1.2.order)))
    {E : Finset CoefficientRgEdge} (radius : NNReal)
    (hPack : (E.card : ℝ) * (radius : ℝ) ≤ R / 2) :
    let s := infraredScale T.native.shell j
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let ζ := T.prescription.normalization j
    let u := (U.normAt κ ρ s).toReal
    let τ := Real.sqrt cΓ / ρ
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    U.FiniteAt κ ρ s → ζ ≠ 0 → a + τ ≤ 4 / 5 → a + 4 * τ ≤ 1 →
    (c₁ / cΓ) / 2 * (u + (Cp / c₁) * s * B) ≤ 1 / 2 →
    (∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0) →
    (∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow j κ ρ e) ∧
      (∑' z, T.runningSourceWordRow j κ ρ e z) * R ^ m ≤ B) →
    (Summable fun v : JetKernelOneStepCanonicalSelfIndex × ℕ =>
      (∑ e : Fin (v.2+1) → E, T.runningSourceWickDatumMass j κ ρ v.1.datum e) *
        (radius : ℝ) ^ (v.2+1)) ∧
    (Summable fun v : Σ k : ℕ, JetKernelOneStepColorDatum (k+2) × ℕ =>
      (∑ e : Fin (v.2.2+1) → E, T.runningSourceWickDatumMass j κ ρ v.2.1 e) *
        (radius : ℝ) ^ (v.2.2+1)) := by
  intro s U ζ u τ a hU hζ hSelf hBranch hSmall hA hWord
  let θ := (Cp / c₁) * s
  let b (m : ℕ) := B * (1 / 2 : ℝ) ^ m
  have hb (m : ℕ) : 0 ≤ b m := by unfold b; positivity
  have hhalf : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hbGeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_norm_lt_one hhalf
  have hbS : Summable (fun m : ℕ => b (m+1)) :=
    (summable_nat_add_iff 1).mpr (hbGeom.mul_left B)
  have hbTotal : (∑' m : ℕ, b (m+1)) ≤ B := by
    calc
      (∑' m : ℕ, b (m + 1)) = (∑' m : ℕ, (1 / 2 : ℝ) ^ m) * (B * (1 / 2)) := by
        rw [← tsum_mul_right]
        apply tsum_congr
        intro m
        dsimp only [b]
        rw [pow_succ]
        ring
      _ = B := by rw [tsum_geometric_of_norm_lt_one hhalf]; ring
      _ ≤ B := le_rfl
  have hθ : 0 < θ := mul_pos (div_pos hCp G.line_pos) G.scale_pos
  obtain ⟨p, hp, _, _, hP⟩ := sourceRGFixedMarkSeriesBudget_of_initial
    (div_nonneg G.line_pos.le G.gram_pos.le) hθ hB
    (show 0 ≤ (0 : ℝ) by norm_num) (show 0 ≤ (1 : ℝ) by norm_num)
    (by norm_num) (show (1 / 2 : ℝ) ≤ 1 / 2 by rfl)
    (by norm_num) hSmall (fun _ => u) (fun _ => ⟨ENNReal.toReal_nonneg, le_rfl⟩)
    b hb hbS hbTotal
  have hBranches := (hP 0).2.2
  simp only [hp, pow_zero, div_one] at hBranches
  refine T.runningSourceWickMass_support_summable_of_wordBudget j σ hσ hMarked hρ hCp.le
    G hpoint b hb (half_pos hR) radius hPack hU hζ hSelf hBranch hA ?_ hbS hBranches
  intro m hm e
  have hw := hWord hm e
  refine ⟨hw.1, ?_⟩
  have hrad : R / 2 = R * (1 / 2 : ℝ) := by ring
  rw [hrad, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw.2 (by positivity)

end TiltedIsing.Impl.RG
