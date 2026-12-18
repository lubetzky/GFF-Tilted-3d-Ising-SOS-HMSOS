-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartEvaluatedGrowth
import Mathlib.Tactic

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- A smaller source disc absorbs the support diameter in the scale-zero
mass and leaves an arbitrarily small positive fraction of the original
word budget for the stopped chart induction. -/
theorem runningSource_evaluatedPinnedMass_le_growth_of_packedDisc
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (κ ρ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) {E : Finset CoefficientRgEdge}
    (X : CoefficientRgFiniteSource E) {M : ℕ} (f : Fin M → ℤ × ℤ)
    (hf : ∀ e : E, selectedPatchFourierCoord e.val.1 ∈ Set.range f)
    {r R B S η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hr : 0 ≤ r) (hR : 0 < R) (hB : 0 ≤ B)
    (hS : T.native.shell.dStar.val ≤ S) (hX : ‖X‖ ≤ r) (hPack : (E.card : ℝ) * r / R * Real.exp (κ * Real.sqrt (S * planarTupleDiameter f)) ≤ η / 2)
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
      (7 / 3 : ℝ) ^ j * (η * (B / s 0)) := by
  intro δ s hSeries mass
  let F₀ := Real.exp (κ * Real.sqrt (S * planarTupleDiameter f))
  let θ := η / F₀
  have hF₀ : 0 < F₀ := Real.exp_pos _
  have hF₁ : 1 ≤ F₀ := Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have hθ : 0 < θ := div_pos hη hF₀
  have hθ₁ : θ ≤ 1 := (div_le_one hF₀).mpr (hη₁.trans hF₁)
  have hPack' : (E.card : ℝ) * r / (R * θ) ≤ 1 / 2 := by
    rw [div_mul_eq_div_div, div_le_iff₀ hθ]
    change (E.card : ℝ) * r / R ≤ 1 / 2 * (η / F₀)
    calc
      _ ≤ (η / 2) / F₀ := (le_div_iff₀ hF₀).mpr hPack
      _ = _ := by ring
  have hWord' k (e : Fin (k + 1) → E) :
      Summable (T.runningSourceWordRow j κ ρ (Subtype.val ∘ e)) ∧
        (∑' z, T.runningSourceWordRow j κ ρ (Subtype.val ∘ e) z) * (R * θ) ^ (k + 1) ≤
          (7 / 6 : ℝ) ^ j * (B * θ) := by
    obtain ⟨hSum, hBound⟩ := hWord k e
    refine ⟨hSum, ?_⟩
    rw [mul_pow, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hBound (pow_nonneg hθ.le _)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hB
    rw [pow_succ]
    exact mul_le_of_le_one_left hθ.le (pow_le_one₀ hθ.le hθ₁)
  obtain ⟨hFin, hMass⟩ := T.runningSource_evaluatedPinnedMass_le_growth_of_powerSeries j κ ρ
    hκ hρ X f hf hr (mul_pos hR hθ) (mul_nonneg hB hθ.le) hS hX hPack' hWord' hRad hSeries
  refine ⟨hFin, hMass.trans_eq ?_⟩
  change (7 / 3 : ℝ) ^ j * (F₀ * (B * (η / F₀) / s 0)) =
    (7 / 3 : ℝ) ^ j * (η * (B / s 0))
  have hCancel : F₀ * (η / F₀) = η := by
    rw [mul_comm, div_mul_cancel₀ _ hF₀.ne']
  congr 1
  calc
    _ = (F₀ * (η / F₀)) * (B / s 0) := by ring
    _ = _ := by rw [hCancel]

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
