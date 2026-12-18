-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityOutputData

/-! # The actual planar–periodic coefficient-family bijection

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Both maps act on the complete original summand
predicates and use the same support chart and finite lifted output.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance outputEquivSiteEq (Q : FiniteTransverseQuotient) :
    DecidableEq (TransverseQuotientSites Q) := Classical.decEq _
local instance outputEquivTorusEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance outputEquivSupportEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (Finset (TransverseTorus n Θ₁ Θ₂)) := Classical.decEq _
local instance outputEquivTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Every actual planar summand projects to an actual periodic summand. -/
theorem LocalityOutputChart.project_summand {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (c : LocalityOutputChart φ P) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (F : Finset (Finset Square))
    (hF : IsPlanarMixedSummand (periodicSortingPlanarReference φ) β hR c.pattern F) :
    IsPeriodicMixedSummand φ (historyBudget β) (historyLength β) (historyRadius β) hR P
      (chartFamilyProject (periodicFootprintQuotient n Θ₁ Θ₂) F) := by
  have hper : 6*(c.radius+1) < (n : ℕ) := by linarith [c.period]
  have hf := planarSummand_output_chart φ β hR P c.columns c.center c.radius c.chart hper F hF
  exact (chartFamily_summand_iff φ β hR c.columns c.chart.1 c.pattern P
    (sortingOutputLift_projection_injective φ P c.center c.radius hper)
    (sortingOutputLift_image φ P c.occurs c.center c.radius c.diameter c.center_mem)
    F (fun S hS => (hf S hS).1) (fun S hS => (hf S hS).2.2.1)
      (fun S hS => (hf S hS).2.2.2)).mpr hF

/-- Lifting an actual periodic summand recovers an actual planar summand. -/
theorem LocalityOutputChart.lift_summand {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (c : LocalityOutputChart φ P) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (hF : IsPeriodicMixedSummand φ (historyBudget β) (historyLength β) (historyRadius β) hR P F) :
    IsPlanarMixedSummand (periodicSortingPlanarReference φ) β hR c.pattern
      (chartFamilyLift (periodicFootprintQuotient n Θ₁ Θ₂) c.columns F) := by
  have hper : 6*(c.radius+1) < (n : ℕ) := by linarith [c.period]
  obtain ⟨hQ,hf⟩ := periodicSummand_output_chart φ β hR P c.columns c.center c.radius
    c.chart c.period c.diameter c.center_mem F hF
  apply (chartFamily_summand_iff φ β hR c.columns c.chart.1 c.pattern P
    (sortingOutputLift_projection_injective φ P c.center c.radius hper)
    (sortingOutputLift_image φ P c.occurs c.center c.radius c.diameter c.center_mem)
    _ (fun S hS => (hf S hS).1) (fun S hS => (hf S hS).2.2.1)
      (fun S hS => (hf S hS).2.2.2)).mp
  have he := chartFamilyProject_lift (periodicFootprintQuotient n Θ₁ Θ₂) c.columns F hQ
  exact he.symm ▸ hF

/-- The weight-preserving family correspondence of the proof of Lemma 4.10 [`lem:periodic-locality`],
before the product identity and thin/fat allocation are attached. -/
def LocalityOutputChart.summandEquiv {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (c : LocalityOutputChart φ P) (β : ℝ) (hR : 2 ≤ historyRadius β) :
    {F : Finset (Finset Square) //
      IsPlanarMixedSummand (periodicSortingPlanarReference φ) β hR c.pattern F} ≃
    {F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) //
      IsPeriodicMixedSummand φ (historyBudget β) (historyLength β) (historyRadius β) hR P F} where
  toFun F := ⟨chartFamilyProject (periodicFootprintQuotient n Θ₁ Θ₂) F.val,
    c.project_summand β hR F.val F.property⟩
  invFun F := ⟨chartFamilyLift (periodicFootprintQuotient n Θ₁ Θ₂) c.columns F.val,
    c.lift_summand β hR F.val F.property⟩
  left_inv F := by
    apply Subtype.ext
    have hper : 6*(c.radius+1) < (n : ℕ) := by linarith [c.period]
    have hf := planarSummand_output_chart φ β hR P c.columns c.center c.radius
      c.chart hper F.val F.property
    exact chartFamilyLift_project (periodicFootprintQuotient n Θ₁ Θ₂) c.columns c.chart.1.injOn_support F.val
      (fun S hS => (hf S hS).1)
  right_inv F := by
    apply Subtype.ext
    have hf := periodicSummand_output_chart φ β hR P c.columns c.center c.radius
      c.chart c.period c.diameter c.center_mem F.val F.property
    exact chartFamilyProject_lift (periodicFootprintQuotient n Θ₁ Θ₂) c.columns F.val hf.1

end
end TiltedIsing.Impl.RG

