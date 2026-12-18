-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityFootprintChartRecovery

/-! # Actual contributing candidates recover their footprint chart

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Each quotient footprint column contributes its reference
dot to P. Consequently a common chart of P contains the quotient
neighborhood, and local injectivity recovers its whole planar lift.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance candidateChartSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance candidateChartTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Every original support column occurs among the quotient footprint dots. -/
theorem support_subset_periodicFootprintNeighborhood {n Θ₁ Θ₂ : ℕ+}
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    D ⊆ periodicFootprintNeighborhood n Θ₁ Θ₂ D := by
  classical
  intro v hv
  apply Finset.mem_biUnion.mpr
  refine ⟨v,hv,Finset.mem_image.mpr ⟨0,?_,?_⟩⟩
  · simp [footprintOffsets,Finset.mem_Icc,Prod.le_def]
  · simp

/-- Actual footprint containment, tested on the dot of every column,
places every quotient footprint column in the common pattern chart. -/
theorem periodicFootprintNeighborhood_subset_of_patternColumns {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (U : Finset Square)
    (hcols : ∀ x : Square,
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin (φ.dot x)) ∈ P →
      QuotientAddGroup.mk x ∈
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)))
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (hD : periodicFootprintPattern φ D ⊆ P) :
    periodicFootprintNeighborhood n Θ₁ Θ₂ D ⊆
      U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) := by
  intro v hv
  let q := φ.dot (footprintSquareLift v)
  have hq : q ∈ periodicFootprintFaces φ D := by
    change QuotientAddGroup.mk (footprintSquareLift v) ∈
      periodicFootprintNeighborhood n Θ₁ Θ₂ D ∧ True
    exact ⟨by simpa only [footprintSquareLift_mk] using hv,trivial⟩
  have ht : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) ∈
      periodicFootprintPattern φ D := by
    rw [← Finset.mem_coe,periodicFootprintPattern_coe]
    exact ⟨q,hq,rfl⟩
  have hh := hcols (footprintSquareLift v) (hD ht)
  change QuotientAddGroup.mk (footprintSquareLift v) ∈ U.image
    (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) at hh
  simpa only [footprintSquareLift_mk] using hh

/-- A candidate whose actual footprint is in a charted pattern has a
finite lift there with the entire embedded footprint neighborhood. No
chart assumption is imposed separately on the candidate or its walls. -/
theorem periodicCandidate_footprintChart_of_patternColumns {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (hcols : ∀ x : Square,
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin (φ.dot x)) ∈ P →
      QuotientAddGroup.mk x ∈
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)))
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (hD : periodicFootprintPattern φ D ⊆ P) :
    ∃ S : Finset Square, S ⊆ U ∧
      S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) = D ∧
      footprintStackNeighborhood S ⊆ U ∧
      EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
        (footprintStackNeighborhood S) := by
  classical
  have hN := periodicFootprintNeighborhood_subset_of_patternColumns φ P U hcols D hD
  have hDU := (support_subset_periodicFootprintNeighborhood D).trans hN
  let S := U.filter (fun x => QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) x ∈ D)
  have hSU : S ⊆ U := Finset.filter_subset _ _
  have himage : S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) = D := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hx).2
    · intro hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hDU hv)
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hv⟩,rfl⟩
  have hNU : (footprintStackNeighborhood S).image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂)) ⊆
      U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) := by
    rw [← periodicFootprintNeighborhood_image S,himage]
    exact hN
  have hsub := footprintStackNeighborhood_subset_of_projectedChart U S hU hSU hNU
  exact ⟨S,hSU,himage,hsub,hU.mono hsub⟩

end
end TiltedIsing.Impl.RG

