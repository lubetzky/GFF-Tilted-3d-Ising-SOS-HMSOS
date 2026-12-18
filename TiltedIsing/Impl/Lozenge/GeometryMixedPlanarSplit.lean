-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedLocalityGas

/-!
# The planar thin/fat summand split

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]. This is the planar counterpart of the periodic
split, retaining the actual HMSOS activities and all decompositions.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Total good-footprint mass, with multiplicity (the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
def mixedGoodMass (φ : PlanarFootprintReference) (β : ℝ) (F : Finset (Finset Square)) : ℝ :=
  ∑ D ∈ F, if ((footprintStackPattern φ.spin D).card : ℝ) < historyBudget β * D.card
    then (footprintStackPattern φ.spin D).card else 0

/-- Planar thin part, including the equality case (the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
def mixedThinCoefficient (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex)) : ENNReal :=
  ∑' F : Finset (Finset Square),
    if IsPlanarMixedSummand φ β hR P F ∧ historyThinThreshold β * P.card ≤ mixedGoodMass φ β F
    then ∏ D ∈ F, hmsosDefectActivity φ β D else 0

/-- Planar fat part, with the strict cutoff (the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
def mixedFatCoefficient (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex)) : ENNReal :=
  ∑' F : Finset (Finset Square),
    if IsPlanarMixedSummand φ β hR P F ∧ mixedGoodMass φ β F < historyThinThreshold β * P.card
    then ∏ D ∈ F, hmsosDefectActivity φ β D else 0

/-- Planar specialization of the source summand allocation. The source
node already has its periodic declaration in `RG.MixedSummandSplit`. -/
theorem planarMixedSummandSplit (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex)) :
    mixedCoefficient φ β hR P = mixedThinCoefficient φ β hR P + mixedFatCoefficient φ β hR P := by
  unfold mixedCoefficient mixedThinCoefficient mixedFatCoefficient
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro F
  by_cases hF : IsPlanarMixedSummand φ β hR P F
  · by_cases hq : historyThinThreshold β * P.card ≤ mixedGoodMass φ β F
    · simp only [hF,hq,not_lt.mpr hq,and_self,and_false,ite_true,ite_false,add_zero]
    · simp only [hF,hq,lt_of_not_ge hq,and_false,and_self,ite_true,ite_false,zero_add]
  · simp only [hF,false_and,ite_false,add_zero]

theorem mixedFatCoefficient_le (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex)) :
    mixedFatCoefficient φ β hR P ≤ mixedCoefficient φ β hR P := by
  rw [planarMixedSummandSplit]
  exact le_add_left le_rfl

end
end TiltedIsing.Impl.Lozenge
