-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicQuotientActivity
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprintRegion
public import TiltedIsing.Impl.Interface.FirstFiberPhysicalBudget

/-! # Periodic lozenge patterns as physical reference patches

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]. Reference plaquettes project to the
honeycomb tiles. Choosing one surface lift for each tile in P
produces at most |P| physical face orbits. The choice is immaterial
because equality of projected reference faces is physical-period equality.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
noncomputable section
open scoped Classical

/-- Inverse coordinate order to the sorting-last coordinates. -/
def footprintUnsortCube (c : Cube) : Cube := (c.2.1,c.2.2,c.1)

/-- The original physical direction in sorting-last coordinates. -/
def footprintUnsortAxis (i : Fin 3) : Fin 3 :=
  match i with | 0 => 2 | 1 => 0 | 2 => 1

/-- An original physical plaquette expressed in sorting-last coordinates. -/
def footprintUnsortFace {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (q : SurfacePlaquette φ.spin) : OrientedReferenceFace :=
  ((footprintUnsortCube q.val.1,footprintUnsortAxis q.val.2),true)

/-- Changing coordinates preserves the actual occupied and vacant endpoints. -/
theorem footprintUnsortFace_mem {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (q : SurfacePlaquette φ.spin) :
    footprintUnsortFace φ q ∈ orientedReferenceFaces φ.sortSpin := by
  have ho := q.property.1
  have hf := q.property.2
  rcases q with ⟨⟨c,j⟩,hq⟩
  fin_cases j <;>
    simp_all [footprintUnsortFace,footprintUnsortCube,footprintUnsortAxis,
      PeriodicFootprintReference.sortSpin,footprintSortCube,orientedReferenceFaces,
      IsReferencePlaquette,IsSurfacePlaquette,TiltedIsing.unitVec,Prod.add_def]

/-- The actual oriented quotient face of an original reference plaquette. -/
def PeriodicFootprintReference.quotientFace {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (q : SurfacePlaquette φ.spin) :
    QuotientReferenceFace (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight :=
  ⟨quotientOrientedFace _ (footprintUnsortFace φ q), by
    refine ⟨footprintUnsortFace φ q,?_,rfl⟩
    rw [φ.quotientHeight_spin]
    exact footprintUnsortFace_mem φ q⟩

/-- Equal projected reference tiles give the same oriented physical orbit. -/
theorem PeriodicFootprintReference.quotientFace_eq_of_project_eq {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (q r : SurfacePlaquette φ.spin)
    (he : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin r)) :
    φ.quotientFace q = φ.quotientFace r := by
  obtain ⟨γ,⟨a,rfl⟩,hc,hj⟩ := (φ.projectFace_eq_iff q r).mp he
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · apply QuotientAddGroup.eq_iff_sub_mem.mpr
      refine ⟨transversePeriodEquiv n Θ₁ Θ₂ a, ?_⟩
      change quotientPhysicalPeriod (periodicFootprintQuotient n Θ₁ Θ₂)
        (transversePeriodEquiv n Θ₁ Θ₂ a) =
          footprintUnsortCube q.val.1 - footprintUnsortCube r.val.1
      have hp := congrArg footprintUnsortCube (footprintSortCube_period n Θ₁ Θ₂ a)
      change quotientPhysicalPeriod (periodicFootprintQuotient n Θ₁ Θ₂)
        (transversePeriodEquiv n Θ₁ Θ₂ a) =
          footprintUnsortCube (physicalPeriods n Θ₁ Θ₂ a) at hp
      rw [hp,hc]
      ext <;> simp [footprintUnsortCube,Prod.add_def,Prod.sub_def]
    · exact congrArg footprintUnsortAxis hj
  · rfl

/-- Every tile in the projected reference has an actual surface lift. -/
theorem PeriodicFootprintReference.tileLift_exists {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (t : {t : PeriodicTile n Θ₁ Θ₂ //
      t ∈ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin}) :
    ∃ q : SurfacePlaquette φ.spin,
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) = t.val := by
  obtain ⟨e,⟨q,rfl⟩,he⟩ := t.property
  exact ⟨q,he⟩

/-- Choose a genuine surface face only for reference tiles. -/
def PeriodicFootprintReference.tileLift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (t : {t : PeriodicTile n Θ₁ Θ₂ //
      t ∈ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin}) :
    SurfacePlaquette φ.spin :=
  Classical.choose (φ.tileLift_exists t)

/-- The selected lift projects to exactly its given reference tile. -/
theorem PeriodicFootprintReference.tileLift_spec {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (t : {t : PeriodicTile n Θ₁ Θ₂ //
      t ∈ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin}) :
    projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin (φ.tileLift t)) = t.val :=
  Classical.choose_spec (φ.tileLift_exists t)

/-- The actual reference patch corresponding to a periodic pattern P. -/
def periodicPatternBudgetPatch {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    Finset (QuotientReferenceFace (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight) :=
  (P.subtype fun t => t ∈ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin).image
    (fun t => φ.quotientFace (φ.tileLift t))

/-- The physical patch has at most one face orbit for each tile of P. -/
theorem periodicPatternBudgetPatch_card_le {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (periodicPatternBudgetPatch φ P).card ≤ P.card := by
  apply Finset.card_image_le.trans
  rw [Finset.card_subtype]
  exact Finset.card_filter_le _ _

/-- Every actual reference face whose tile lies in P is retained in
its physical patch, independently of which lift the construction chose. -/
theorem mem_periodicPatternBudgetPatch {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (q : SurfacePlaquette φ.spin)
    (hq : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) ∈ P) :
    φ.quotientFace q ∈ periodicPatternBudgetPatch φ P := by
  let t : {t : PeriodicTile n Θ₁ Θ₂ //
    t ∈ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin} :=
    ⟨projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q),
      ⟨surfacePlaquetteEdge φ.spin q,⟨q,rfl⟩,rfl⟩⟩
  apply Finset.mem_image.mpr
  refine ⟨t,Finset.mem_subtype.mpr hq,?_⟩
  apply φ.quotientFace_eq_of_project_eq
  exact φ.tileLift_spec t

end
end TiltedIsing.Impl.Lozenge
