-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryCommonWordEnvelope
import all TiltedIsing.Impl.Reference.PositionShellMassLimit

/-! # Auxiliary activity on the moving ordinary tables -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A common summable word envelope upgrades convergence of individual
signed word differences to convergence of the entire auxiliary activity. -/
theorem activity_tendsto_of_movingWords
    (w : Window) (κ ρ : ℝ) (j : ℕ)
    (a : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ∀ q : SectorWord 0, VM q.1 0)
    (E : PlaneInputIndex → ℝ≥0∞) :
    let Side := {B : ℝ // 0 < B}
    let l : Filter Side := comap Subtype.val atTop
    let mass (B : Side) := WordMassAt w κ j B.val B.property
    (∑' p, envelopeActivity ρ 1 j E p) < ⊤ →
    (∀ᶠ B in l, ∀ p, mass B (a B.val) p ≤ E p ∧ mass B v p ≤ E p) →
    (∀ p, Tendsto (fun B => mass B (a B.val - v) p) l (𝓝 0)) →
    Tendsto (fun B => ∑' p, envelopeActivity ρ 1 j (mass B (a B.val - v)) p) l (𝓝 0) := by
  intro Side l mass hE hBounds hDiff
  let F (p : PlaneInputIndex) := envelopeActivity ρ 1 j (fun _ => 1) p
  have hF (p : PlaneInputIndex) : F p ≠ ⊤ := by
    rcases p with ⟨f,m,β,c⟩
    unfold F envelopeActivity
    dsimp only
    by_cases h : Even f ∧ 0 < f ∧ m ≤ 2 <;> simp [h]
  have hAct (M : PlaneInputIndex → ℝ≥0∞) (p : PlaneInputIndex) :
      envelopeActivity ρ 1 j M p = F p * M p := by
    rcases p with ⟨f,m,β,c⟩
    unfold F envelopeActivity
    dsimp only
    by_cases h : Even f ∧ 0 < f ∧ m ≤ 2 <;> simp [h]
  have hSub (B : Side) (p : PlaneInputIndex) :
      mass B (a B.val - v) p ≤ mass B (a B.val) p + mass B v p := by
    rcases p with ⟨f,m,β,c⟩
    cases m with
    | zero =>
      dsimp only [mass, WordMassAt, torusReceivingWordMass, finiteWindowOrdinaryAsPlaneWords,
        Pi.sub_apply]
      exact (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_eq
        (lintegral_add_measure _ _ _)
    | succ m =>
      simp only [mass, WordMassAt, torusReceivingWordMass, finiteWindowOrdinaryAsPlaneWords,
        VectorMeasure.variation_zero, lintegral_zero_measure, add_zero, le_refl]
  let e (p : PlaneInputIndex) := envelopeActivity ρ 1 j E p
  have hDom : (∑' p, (e p + e p)) < ⊤ := by
    rw [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hE,hE⟩
  refine tendsto_massSum_zero_of_envelope _ _ hDom ?_ ?_
  · filter_upwards [hBounds] with B hB p
    rw [hAct, show e p = F p * E p from hAct E p, ← mul_add]
    exact mul_le_mul_right (a := F p) ((hSub B p).trans (add_le_add (hB p).1 (hB p).2))
  · intro p
    simp_rw [hAct]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hDiff p) (Or.inr (hF p))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
