-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityOutputEquiv

/-! # Weights and the thin/fat allocation on the actual family bijection

See the proof of Lemma 4.10 [`lem:periodic-locality`]: the products of physical activities, q-mass and output
cardinality agree before any sums are reindexed.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance outputWeightSiteEq (Q : FiniteTransverseQuotient) :
    DecidableEq (TransverseQuotientSites Q) := Classical.decEq _
local instance outputWeightTorusEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance outputWeightSupportEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (Finset (TransverseTorus n Θ₁ Θ₂)) := Classical.decEq _
local instance outputWeightTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The finite lifted output has the same actual tile count as P. -/
theorem LocalityOutputChart.pattern_card {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (c : LocalityOutputChart φ P) : c.pattern.card = P.card := by
  have hper : 6*(c.radius+1) < (n : ℕ) := by linarith [c.period]
  calc
    _ = (c.pattern.image (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e))).card :=
      (Finset.card_image_iff.mpr
        (sortingOutputLift_projection_injective φ P c.center c.radius hper)).symm
    _ = _ := congrArg Finset.card (sortingOutputLift_image φ P c.occurs
      c.center c.radius c.diameter c.center_mem)

/-- The family bijection preserves the product of actual HMSOS weights. -/
theorem LocalityOutputChart.summand_weight {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (c : LocalityOutputChart φ P) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (F : Finset (Finset Square))
    (hF : IsPlanarMixedSummand (periodicSortingPlanarReference φ) β hR c.pattern F) :
    (∏ Q ∈ chartFamilyProject (periodicFootprintQuotient n Θ₁ Θ₂) F,
      periodicHmsosDefectActivity φ β Q) =
      ∏ S ∈ F, hmsosDefectActivity (periodicSortingPlanarReference φ) β S := by
  have hper : 6*(c.radius+1) < (n : ℕ) := by linarith [c.period]
  have hf := planarSummand_output_chart φ β hR P c.columns c.center c.radius
    c.chart hper F hF
  exact periodicHmsosDefectActivity_chartFamily_prod φ β c.columns c.chart.1 F
    (fun S hS => (hf S hS).1)

/-- The q-mass, including source multiplicities, agrees under the actual
family correspondence. -/
theorem LocalityOutputChart.summand_goodMass {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (c : LocalityOutputChart φ P) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (F : Finset (Finset Square))
    (hF : IsPlanarMixedSummand (periodicSortingPlanarReference φ) β hR c.pattern F) :
    periodicMixedGoodMass φ
      (fun Q : chartFamilyProject (periodicFootprintQuotient n Θ₁ Θ₂) F => Q.val)
      (historyBudget β) = mixedGoodMass (periodicSortingPlanarReference φ) β F := by
  classical
  have hper : 6*(c.radius+1) < (n : ℕ) := by linarith [c.period]
  have hf := planarSummand_output_chart φ β hR P c.columns c.center c.radius
    c.chart hper F hF
  let e := chartFamilyMemberEquiv c.columns c.chart.1 F (fun S hS => (hf S hS).1)
  have hmass := periodicMixedGoodMass_image_eq_planar φ β (fun S : F => S.val)
    (fun S => (hf S.val S.property).2.2.1)
  calc
    _ = periodicMixedGoodMass φ (fun S : F => S.val.image
        (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) (historyBudget β) := by
      unfold periodicMixedGoodMass
      exact (e.sum_comp _).symm
    _ = ∑ S : F, mixedSupportGoodMass (periodicSortingPlanarReference φ) β S.val := hmass
    _ = ∑ S ∈ F, mixedSupportGoodMass (periodicSortingPlanarReference φ) β S :=
      Finset.sum_coe_sort F _
    _ = _ := rfl

end
end TiltedIsing.Impl.RG

