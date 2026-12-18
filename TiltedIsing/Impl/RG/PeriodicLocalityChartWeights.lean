-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityChartFamilies

/-! # Actual Boltzmann products under simultaneous support lifting

See the proof of Lemma 4.10 [`lem:periodic-locality`]: the chart bijection preserves products of the physical
HMSOS activities. The existing configuration-fiber equivalence supplies
each local identity; this is not a model in which weights are prescribed
by support cardinality.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance chartWeightSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance chartWeightSupportEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (Finset (TransverseTorus n Θ₁ Θ₂)) := Classical.decEq _

/-- Subsets of a finite embedded support chart inherit collar injectivity. -/
theorem EmbeddedSupportChart.mono {Q : FiniteTransverseQuotient}
    {U S : Finset Square} (hU : EmbeddedSupportChart Q U) (hS : S ⊆ U) :
    EmbeddedSupportChart Q S := by
  have hcollar : nbhd1 (S : Set Square) ⊆ nbhd1 (U : Set Square) := by
    intro x hx
    rw [← defectNeighborhood_coe] at hx ⊢
    obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨y, hS hy, hxy⟩
  exact Set.InjOn.mono hcollar hU

/-- The one-step collar chart restricts to injectivity on its sites. -/
theorem EmbeddedSupportChart.injOn_support {Q : FiniteTransverseQuotient}
    {U : Finset Square} (hU : EmbeddedSupportChart Q U) :
    Set.InjOn (QuotientAddGroup.mk (s := Q.periods)) (U : Set Square) :=
  Set.InjOn.mono (fun _ hx => support_mem_nbhd1 U hx) hU

/-- Every quotient candidate contained in the projected chart has the
actual planar activity of its unique common-chart lift. -/
theorem periodicHmsosDefectActivity_eq_chartSupportLift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : D ⊆ U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) :
    periodicHmsosDefectActivity φ β D =
      hmsosDefectActivity (periodicSortingPlanarReference φ) β
        (chartSupportLift (periodicFootprintQuotient n Θ₁ Θ₂) U D) := by
  have hsub : chartSupportLift (periodicFootprintQuotient n Θ₁ Θ₂) U D ⊆ U :=
    chartSupportLift_subset (periodicFootprintQuotient n Θ₁ Θ₂) U D
  have hc : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (chartSupportLift (periodicFootprintQuotient n Θ₁ Θ₂) U D) :=
    EmbeddedSupportChart.mono hU hsub
  have h := periodicHmsosDefectActivity_eq_planar_of_embeddedChart β φ
    (chartSupportLift (periodicFootprintQuotient n Θ₁ Θ₂) U D) hc
  have hi : (chartSupportLift (periodicFootprintQuotient n Θ₁ Θ₂) U D).image
      (fun x : Square => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) = D :=
    chartSupportLift_image (periodicFootprintQuotient n Θ₁ Θ₂) U D hD
  rw [hi] at h
  exact h

/-- Simultaneous projection preserves the product of actual constrained
fiber activities for any family contained in the embedded chart. -/
theorem periodicHmsosDefectActivity_chartFamily_prod {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (F : Finset (Finset Square)) (hF : ∀ S ∈ F, S ⊆ U) :
    (∏ D ∈ chartFamilyProject (periodicFootprintQuotient n Θ₁ Θ₂) F,
      periodicHmsosDefectActivity φ β D) =
      ∏ S ∈ F, hmsosDefectActivity (periodicSortingPlanarReference φ) β S := by
  apply chartFamilyProject_prod _ U hU.injOn_support F hF
  intro S hS
  exact periodicHmsosDefectActivity_eq_planar_of_embeddedChart β φ S (hU.mono (hF S hS))

end
end TiltedIsing.Impl.RG

