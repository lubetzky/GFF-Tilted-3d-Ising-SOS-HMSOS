-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedPlanarAssembly
public import TiltedIsing.Impl.Lozenge.GeometryMixedEntropy

/-! # Minimum size and fatness of actual planar mixed summands

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]. Good mass is counted with
multiplicity; the geometric estimate uses the union of the six ball cores.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A nonzero fat coefficient supplies an actual summand, without a
summability hypothesis (the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
theorem mixedFatCoefficient_exists_summand (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (hc : mixedFatCoefficient φ β hR P ≠ 0) :
    ∃ F, IsPlanarMixedSummand φ β hR P F ∧
      mixedGoodMass φ β F < historyThinThreshold β * P.card := by
  by_contra hn
  apply hc
  apply ENNReal.tsum_eq_zero.mpr
  intro F
  exact if_neg (fun h => hn ⟨F,h⟩)

/-- A fat summand must contain a bad support, whose footprint forces
the minimum size Bβ (the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
theorem planarMixedFat_size (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (F : Finset (Finset Square)) (hF : IsPlanarMixedSummand φ β hR P F)
    (hd : historyThinThreshold β < 1)
    (hgood : mixedGoodMass φ β F < historyThinThreshold β * P.card) :
    historyBudget β ≤ P.card := by
  have hPne : P.Nonempty := by
    obtain ⟨D,hD⟩ := hF.1
    obtain ⟨e,he⟩ := enlargedPattern_nonempty φ β hR (hF.2.1 D hD)
    exact ⟨e,by rw [← hF.2.2.2.2]; exact Finset.mem_biUnion.mpr ⟨D,hD,he⟩⟩
  have hbad : ∃ D ∈ F, historyBudget β * D.card ≤ (footprintStackPattern φ.spin D).card := by
    by_contra hn
    have hg (D : Finset Square) (hD : D ∈ F) :
        ((footprintStackPattern φ.spin D).card : ℝ) < historyBudget β * D.card :=
      lt_of_not_ge (fun h => hn ⟨D,hD,h⟩)
    have hsize : (P.card : ℝ) ≤ mixedGoodMass φ β F := by
      have hc := Finset.card_biUnion_le (s := F) (t := enlargedPattern φ β hR)
      rw [hF.2.2.2.2] at hc
      have hc' : (P.card : ℝ) ≤ ∑ D ∈ F, ((enlargedPattern φ β hR D).card : ℝ) := by exact_mod_cast hc
      apply hc'.trans_eq
      apply Finset.sum_congr rfl
      intro D hD
      simp only [mixedGoodMass, enlargedPattern, enlargedPatternAtScales, hg D hD, ite_true]
    have hp : 0 < (P.card : ℝ) := by exact_mod_cast hPne.card_pos
    nlinarith
  obtain ⟨D,hD,hbad⟩ := hbad
  have hDP := (mixedEnvelopes_positiveBudgetPremise φ β hR P F hF D hD).1
  have hcard : ((footprintStackPattern φ.spin D).card : ℝ) ≤ P.card :=
    Nat.cast_le.mpr (Finset.card_le_card hDP)
  have hDc : (1 : ℝ) ≤ D.card := by exact_mod_cast (hF.2.1 D hD).1.card_pos
  have hB : 0 ≤ historyBudget β := by unfold historyBudget; positivity
  exact (le_mul_of_one_le_right hB hDc).trans (hbad.trans hcard)

end
end TiltedIsing.Impl.Lozenge
