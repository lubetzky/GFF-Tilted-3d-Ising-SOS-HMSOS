-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicReferenceFaces

/-! # The physical first-fiber patch contains the periodic footprint

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]. This transfers the literal radius-two
neighborhood and complete walls between the two coordinate orders.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
noncomputable section
open scoped Classical
local instance periodicBudgetFootprintSiteEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- A lifted radius-two square neighborhood projects into the existing
periodic footprint neighborhood, including identified offsets. -/
theorem nbhd2_mem_periodicFootprintNeighborhood {n Θ₁ Θ₂ : ℕ+}
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (x : Square)
    (hx : x ∈ nbhd2 (quotientSupportLift (periodicFootprintQuotient n Θ₁ Θ₂)
      (D : Set (TransverseTorus n Θ₁ Θ₂)))) :
    QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D := by
  obtain ⟨y,hy,hd⟩ := mem_nbhd2_exists hx
  apply Finset.mem_biUnion.mpr
  refine ⟨QuotientAddGroup.mk y,hy,Finset.mem_image.mpr ⟨x-y,?_,?_⟩⟩
  · rw [sqStarDist_eq_supDist] at hd
    have h₁ := (le_max_left _ _).trans hd
    have h₂ := (le_max_right _ _).trans hd
    simp only [footprintOffsets,Finset.mem_Icc,Prod.le_def,Prod.sub_def]
    constructor <;> constructor <;> omega
  · exact (QuotientAddGroup.mk_add (transverseLattice n Θ₁ Θ₂) y (x-y)).symm.trans (by simp)

/-- A reference face of a monotone spin has its occupied side positive. -/
theorem referenceFace_positive_of_monotone3 (σ : Cube → Bool) (hm : Monotone3 σ)
    (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces σ) :
    IsSurfacePlaquette σ q.1.1 q.1.2 ∧ q.2 = true := by
  have hback := hm (q.1.1 + TiltedIsing.unitVec q.1.2) q.1.2
  rw [add_sub_cancel_right] at hback
  have hl : σ q.1.1 = q.2 := hq.2
  have hneq := hq.1
  change σ q.1.1 ≠ σ (q.1.1 + TiltedIsing.unitVec q.1.2) at hneq
  cases hs : σ q.1.1 <;> cases ht : σ (q.1.1 + TiltedIsing.unitVec q.1.2) <;>
    simp_all [IsSurfacePlaquette]

/-- A sorting-last direction in the original physical coordinates. -/
def footprintSortAxis (i : Fin 3) : Fin 3 :=
  match i with | 0 => 1 | 1 => 2 | 2 => 0

/-- A positive surface face transported back to the actual physical axes. -/
def PeriodicFootprintReference.sortFace {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (q : SurfacePlaquette φ.sortSpin) :
    SurfacePlaquette φ.spin :=
  ⟨(footprintSortCube q.val.1,footprintSortAxis q.val.2), by
    have ho := q.property.1
    have hf := q.property.2
    rcases q with ⟨⟨c,j⟩,hq⟩
    fin_cases j <;>
      simpa [IsSurfacePlaquette,footprintSortCube,footprintSortAxis,PeriodicFootprintReference.sortSpin,
        TiltedIsing.unitVec,Prod.add_def] using And.intro ho hf⟩

/-- Changing coordinates in both directions preserves a surface face. -/
theorem PeriodicFootprintReference.quotientFace_sortFace {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (q : SurfacePlaquette φ.sortSpin) :
    (φ.quotientFace (φ.sortFace q)).val =
      quotientOrientedFace (periodicFootprintQuotient n Θ₁ Θ₂) (q.val,true) := by
  rcases q with ⟨⟨c,j⟩,hq⟩
  fin_cases j <;> rfl

/-- The complete physical wall mask maps into exactly the existing
periodic footprint face set. -/
theorem PeriodicFootprintReference.sortFace_mem_periodicFootprint {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (q : SurfacePlaquette φ.sortSpin)
    (hq : (q.val,true) ∈ physicalColumnFootprintMask
      (nbhd2 (quotientSupportLift (periodicFootprintQuotient n Θ₁ Θ₂)
        (D : Set (TransverseTorus n Θ₁ Θ₂))))) :
    φ.sortFace q ∈ periodicFootprintFaces φ D := by
  rcases q with ⟨⟨c,j⟩,hs⟩
  fin_cases j
  · obtain ⟨h₁,h₂⟩ := hq
    constructor
    · exact nbhd2_mem_periodicFootprintNeighborhood D _ h₁
    · simpa [sortingNeighbor,sortFace,footprintSortAxis,footprintSortCube,transverseProjection,squareOfCube,Prod.add_def] using
        nbhd2_mem_periodicFootprintNeighborhood D _ h₂
  · obtain ⟨h₁,h₂⟩ := hq
    constructor
    · exact nbhd2_mem_periodicFootprintNeighborhood D _ h₁
    · simpa [sortingNeighbor,sortFace,footprintSortAxis,footprintSortCube,transverseProjection,squareOfCube,Prod.add_def] using
        nbhd2_mem_periodicFootprintNeighborhood D _ h₂
  · exact ⟨nbhd2_mem_periodicFootprintNeighborhood D _ hq, trivial⟩

/-- Containment of the actual periodic footprint in P supplies the entire
physical reference patch required by the uniform first-fiber budget. -/
theorem periodicFootprint_subset_budgetPatch {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hDP : periodicFootprintPattern φ D ⊆ P) :
    thirdStageQuotientFootprint (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight (D : Set (TransverseTorus n Θ₁ Θ₂)) ⊆
    (fun q : QuotientReferenceFace (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight => q.val) '' (periodicPatternBudgetPatch φ P : Set _) := by
  rintro _ ⟨r,hr,rfl⟩
  have hrspin : r ∈ orientedReferenceFaces φ.sortSpin := by
    simpa only [φ.quotientHeight_spin] using hr.1
  obtain ⟨hs,hlabel⟩ := referenceFace_positive_of_monotone3 φ.sortSpin φ.sortSpin_monotone r hrspin
  let q : SurfacePlaquette φ.sortSpin := ⟨r.1,hs⟩
  have hqmask : (q.val,true) ∈ physicalColumnFootprintMask
      (nbhd2 (quotientSupportLift (periodicFootprintQuotient n Θ₁ Θ₂)
        (D : Set (TransverseTorus n Θ₁ Θ₂)))) := by
    have hre : (q.val,true) = r := Prod.ext rfl hlabel.symm
    exact hre.symm ▸ hr.2
  have hqfoot := φ.sortFace_mem_periodicFootprint D q hqmask
  have htile : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin (φ.sortFace q)) ∈ P := by
    apply hDP
    rw [← Finset.mem_coe,periodicFootprintPattern_coe]
    exact ⟨φ.sortFace q,hqfoot,rfl⟩
  refine ⟨φ.quotientFace (φ.sortFace q),mem_periodicPatternBudgetPatch φ P _ htile,?_⟩
  change (φ.quotientFace (φ.sortFace q)).val = _
  exact (φ.quotientFace_sortFace q).trans
    (congrArg (quotientOrientedFace (periodicFootprintQuotient n Θ₁ Θ₂))
      (Prod.ext rfl hlabel.symm))

end
end TiltedIsing.Impl.Lozenge
