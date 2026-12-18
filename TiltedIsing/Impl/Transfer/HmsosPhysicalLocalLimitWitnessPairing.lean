-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitQuenchedPeriodic
public import TiltedIsing.Impl.Lozenge.GeometryMixedTorusThinCount

/-! # Both triangles of a reference lozenge have the same witness event

This is the factor-of-two incidence identity in the
annealed bound; the witness is a subpattern of the actual reference tiling.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _

/-- A reference subpattern containing one triangle of a reference lozenge
contains both triangles of that lozenge. -/
theorem hmsosReferencePattern_lozenge_saturated {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (q : SurfacePlaquette φ.spin)
    (x y : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hxq : x ∈ (periodicTileEdge n Θ₁ Θ₂
      (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q))).toFinset)
    (hyq : y ∈ (periodicTileEdge n Θ₁ Θ₂
      (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q))).toFinset)
    (hx : x ∈ periodicPatternSupport n Θ₁ Θ₂ P) :
    y ∈ periodicPatternSupport n Θ₁ Θ₂ P := by
  classical
  let t := projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q)
  let T := insert t P
  have hT : (T : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨surfacePlaquetteEdge φ.spin q,⟨q,rfl⟩,rfl⟩
    · exact hP he
  have hm := periodicTilePattern_matching n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin)
    (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
    φ.matching φ.matching_agreement T hT
  rw [← periodicTilePattern_support] at hx ⊢
  obtain ⟨e,he,hxe⟩ := Finset.mem_biUnion.mp hx
  have heT : e ∈ periodicTilePattern n Θ₁ Θ₂ T := by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨s,Finset.mem_insert_of_mem hs,rfl⟩
  have htT : periodicTileEdge n Θ₁ Θ₂ t ∈ periodicTilePattern n Θ₁ Θ₂ T :=
    Finset.mem_image.mpr ⟨t,Finset.mem_insert_self _ _,rfl⟩
  have heq : e = periodicTileEdge n Θ₁ Θ₂ t := by
    by_contra hne
    exact (Finset.disjoint_left.mp (hm.2 e heT _ htT hne)) hxe hxq
  exact Finset.mem_biUnion.mpr ⟨e,he,heq.symm ▸ hyq⟩

/-- The geometric reconstruction-witness event is identical at the two
triangles of every actual reference lozenge, including wrapping witnesses
and generating supports of zero activity. -/
theorem hmsosReconstructionWitnessEvent_lozenge_pair {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (s : ℝ) (q : SurfacePlaquette φ.spin) :
    let t := projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q)
    φ ∈ hmsosReconstructionWitnessEvent β hR t.1 s ↔
      φ ∈ hmsosReconstructionWitnessEvent β hR
        (quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2) s := by
  dsimp only
  let t := projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q)
  have hsub (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
      (periodicFootprintWitness φ D (historyLength β) (historyRadius β) hR : Set _) ⊆
        projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin := by
    rw [periodicFootprintWitness, Set.Finite.coe_toFinset]
    exact periodicStackEnlargement_subset_tiling n Θ₁ Θ₂ _ _ _ _ _
      (periodicFootprintPattern_subset_tiling φ D)
  constructor <;> rintro ⟨D,hn,hc,hb,hx,hs⟩
  · refine ⟨D,hn,hc,hb,?_,hs⟩
    apply hmsosReferencePattern_lozenge_saturated φ _ (hsub D) q t.1 _ _ _ hx
    all_goals simp [periodicTileEdge,t]
  · refine ⟨D,hn,hc,hb,?_,hs⟩
    apply hmsosReferencePattern_lozenge_saturated φ _ (hsub D) q _ t.1 _ _ hx
    all_goals simp [periodicTileEdge,t]

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction and helper statements

These declarations are the construction steps cited in the module docstring.
They do not register an additional source node. The actual complete-fiber
carrier retains every mark and wrapping atom.

### `hmsosReferencePattern_lozenge_saturated`

```lean
theorem hmsosReferencePattern_lozenge_saturated {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (q : SurfacePlaquette φ.spin)
    (x y : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hxq : x ∈ (periodicTileEdge n Θ₁ Θ₂
      (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q))).toFinset)
    (hyq : y ∈ (periodicTileEdge n Θ₁ Θ₂
      (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q))).toFinset)
    (hx : x ∈ periodicPatternSupport n Θ₁ Θ₂ P) :
    y ∈ periodicPatternSupport n Θ₁ Θ₂ P
```

### `hmsosReconstructionWitnessEvent_lozenge_pair`

```lean
theorem hmsosReconstructionWitnessEvent_lozenge_pair {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (s : ℝ) (q : SurfacePlaquette φ.spin) :
    let t := projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q)
    φ ∈ hmsosReconstructionWitnessEvent β hR t.1 s ↔
      φ ∈ hmsosReconstructionWitnessEvent β hR
        (quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2) s
```

* Source objects: the displayed reference, complete fiber, support, mark,
  height pair, or probability law has its full carrier meaning.
* Quantifiers and parameter scope: the displayed binders are universal;
  each existential and its scope is written in the conclusion.
* Normalization: a displayed summability certificate or temperature
  certificate types the actual normalized law. The periodic assembly
  derives the uniform summability and radius certificates internally.
* Conditional ingredients: only the hypotheses explicitly displayed in
  the helper signature are used. The unconditional periodic and annealed
  assemblies supply their quenched and normalization ingredients.
* Conclusions: the entire displayed result, including the periodic radius
  range and the source common-root stationarity clause where present.
-/
