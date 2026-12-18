-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartNativeEvaluation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartScaledWinding

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The whole-support planar mass in the units of the stopped chart
induction. The scale-zero coefficient includes the support diameter. -/
theorem runningSource_evaluatedPinnedMass_le_growth_of_powerSeries
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (κ ρ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) {E : Finset CoefficientRgEdge}
    (X : CoefficientRgFiniteSource E) {M : ℕ} (f : Fin M → ℤ × ℤ)
    (hf : ∀ e : E, selectedPatchFourierCoord e.val.1 ∈ Set.range f)
    {r R B S : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hB : 0 ≤ B)
    (hS : T.native.shell.dStar.val ≤ S) (hX : ‖X‖ ≤ r) (hPack : (E.card : ℝ) * r / R ≤ 1 / 2)
    (hWord : ∀ k (e : Fin (k + 1) → E),
      Summable (T.runningSourceWordRow j κ ρ (Subtype.val ∘ e)) ∧
        (∑' z, T.runningSourceWordRow j κ ρ (Subtype.val ∘ e) z) * R ^ (k + 1) ≤ (7 / 6 : ℝ) ^ j * B)
    {rad : ℝ≥0∞} (hRad : X ∈ Metric.eball 0 rad) :
    let δ (A : CoefficientRgFiniteSource E) := sourceRGSourceFieldDifference T.native T.shells
      T.prescription T.compensated T.sourceField j A
    let s := infraredScale T.native.shell
    (∀ (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ),
      ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun A => δ A n a x) p 0 rad) →
    let mass := planarSourcedJetRowNorm f (fun n a x => δ X (n + 2) a x) 2 κ ρ (s j)
    mass < ⊤ ∧ mass.toReal ≤
      (7 / 3 : ℝ) ^ j * (Real.exp (κ * Real.sqrt (S * planarTupleDiameter f)) * (B / s 0)) := by
  intro δ s hSeries mass
  have hMass := T.runningSource_evaluatedPinnedMass_le_of_powerSeries j κ ρ hκ hρ X f hf
    hr hR (B := (7 / 6 : ℝ) ^ j * B) (by positivity) hX hPack hWord hRad hSeries
  change mass ≤ _ at hMass
  refine ⟨hMass.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hExp : Real.exp (κ * Real.sqrt (s j * planarTupleDiameter f)) ≤
      Real.exp (κ * Real.sqrt (S * planarTupleDiameter f)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hκ
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      ((infraredScale_le_dStar T.native.shell j).trans hS) (planarTupleDiameter_nonneg f))
  have hs : 0 < s j := div_pos T.native.shell.dStar.property (by positivity)
  calc
    mass.toReal ≤ _ := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hMass
    _ = Real.exp (κ * Real.sqrt (s j * planarTupleDiameter f)) *
        ((7 / 6 : ℝ) ^ j / s j * B) := by
      rw [ENNReal.toReal_ofReal (by positivity)]
      ring
    _ ≤ Real.exp (κ * Real.sqrt (S * planarTupleDiameter f)) *
        ((7 / 6 : ℝ) ^ j / s j * B) :=
      mul_le_mul_of_nonneg_right hExp (by positivity)
    _ = _ := by rw [infraredScale_nativeSourceGrowth T.native.shell j]; ring

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
