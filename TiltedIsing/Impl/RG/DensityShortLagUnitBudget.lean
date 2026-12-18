-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagProduction
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroBudget
import Mathlib.Tactic

/-! # Ordinary differences in the short-lag unit comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open scoped ENNReal

variable {D : KernelChart}

/-- A unit birth replaces the positive endpoint and the entire local source
schedule, so erasing them before the insertion leaves its matrix fixed. -/
theorem withoutSources_unitMatrix (X : Item5PrescribedExpansion D) (j k : ℕ)
    (e : CoefficientRgEdge) : X.withoutSources.unitMatrix j k e = X.unitMatrix j k e := by
  funext out input
  simp only [unitMatrix, Item5PrimitivePrefix.unitMatrix]
  have h : X.withoutSources.toPrimitive.withUnitSource k e input.1 input.2 =
      X.toPrimitive.withUnitSource k e input.1 input.2 := by
    cases X
    rfl
  rw [h]

/-- After the two source schedules are erased, the unit comparison charges
the ordinary endpoint, the matched local history and the old-unit pairing.
The prescribed unit birth is common to both sides. -/
theorem withoutSources_differenceBudget_of_ordinary (X Y : Item5PrescribedExpansion D)
    {κ b ρ c₁ cΓ M aIn : ℝ} {a : ℕ → ℝ} {J : ℕ}
    (hIn : 0 ≤ aIn)
    (hOrd : wickJoinedNormAt (X.ordinary.add (Y.ordinary.smul (-1))) κ b
      (infraredScale D.shell 0) ≤ ENNReal.ofReal aIn)
    (hHist : ∀ t ≤ J, 0 ≤ a t ∧
      ‖(X.history t).1 - (Y.history t).1‖ + ‖(X.history t).2 - (Y.history t).2‖ +
        ‖X.outgoing t - Y.outgoing t‖ ≤ a t)
    (hCov : ∀ t ≤ J, X.RelativePairing Y t κ c₁ cΓ M (a t)) :
    X.withoutSources.DifferenceBudget Y.withoutSources κ b ρ c₁ cΓ M 0 aIn a J := by
  refine ⟨hIn, hOrd, ?_, fun t ht => ⟨(hHist t ht).1, (hHist t ht).2, ?_, hCov t ht⟩⟩
  · have hWords : Item5Expansion.positiveWords (0 : PosWord → Raw) = 0 := by
      funext e
      cases e <;> rfl
    simp [withoutSources, hWords, item5Difference, item5EndpointMass, jointSectorMass]
  · intro e v w
    simpa [withoutSources] using (hHist t ht).1

/-- Project the order-one observation on the erased runs to the original
unit entries. The reserves and the comparison constant precede both runs. -/
theorem _root_.TiltedIsing.Impl.RG.Packet3.KernelChart.item5UnitComparison_of_ordinary
    (D : KernelChart) {c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ}
    (hItem5 : D.Item5Conclusion c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M) (hκ₀ : 0 < κ₀)
    (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 192) (hρ : 0 < ρ) (hEnd : 0 < Cend)
    (hCz : 0 ≤ Cz) (hCs : 0 < Cs) :
    ∃ κWide bWide δ₀ C : ℝ, 0 < κWide ∧ κWide ≤ κ₀ ∧ 1 ≤ bWide ∧
      0 < δ₀ ∧ 0 < C ∧
      ∀ (X Y : Item5PrescribedExpansion D) {δ : ℝ} {j : ℕ} {aIn : ℝ} {a : ℕ → ℝ},
        0 ≤ δ → δ ≤ δ₀ → 0 ≤ aIn →
        X.withoutSources.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ 0 j →
        Y.withoutSources.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ 0 j →
        wickJoinedNormAt (X.ordinary.add (Y.ordinary.smul (-1))) κWide bWide
          (infraredScale D.shell 0) ≤ ENNReal.ofReal aIn →
        (∀ t ≤ j, 0 ≤ a t ∧
          ‖(X.history t).1 - (Y.history t).1‖ + ‖(X.history t).2 - (Y.history t).2‖ +
            ‖X.outgoing t - Y.outgoing t‖ ≤ a t) →
        (∀ t ≤ j, X.RelativePairing Y t κWide c₁ cΓ M (a t)) →
        ∀ k ≤ j, ∀ e v w v' w',
          ‖Y.unitMatrix j k e (v', w') (v, w) - X.unitMatrix j k e (v', w') (v, w)‖ ≤
            C * memory (1 / 4) j k * activities j (1 / 4) aIn a := by
  obtain ⟨κ, κWide, b, bWide, δ₀, η₀, τ, hκ, hκWide, hκ₀', _, _, hb, hbWide,
    _, hδ₀, _, hη₀, hBounds⟩ := hItem5 hc₁ hcΓ hM hκ₀ hℓ hℓ₁ hρ hEnd hCz hCs
  obtain ⟨C, hC, hOrderOne⟩ := hBounds 1 Nat.one_pos
  have hκWide₀ : 0 < κWide := (mul_pos (by positivity) hκ).trans_le hκWide
  have hbWide₁ : 1 ≤ bWide := (show 1 ≤ 2 * b by linarith only [hb]).trans hbWide
  refine ⟨κWide, bWide, δ₀, C, hκWide₀, hκ₀', hbWide₁, hδ₀, hC, ?_⟩
  intro X Y δ j aIn a hδ hδ' hIn hX hY hOrd hHist hCov k hk e v w v' w'
  have hDiff := X.withoutSources_differenceBudget_of_ordinary Y
    (b := bWide) (ρ := ρ) hIn hOrd hHist hCov
  have h := hOrderOne X.withoutSources Y.withoutSources δ 0 j aIn a
    hδ hδ' le_rfl hη₀.le hX hY hDiff
  simpa only [withoutSources_unitMatrix] using h.2.2.2.2.2.2 rfl k hk e v w v' w'

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
