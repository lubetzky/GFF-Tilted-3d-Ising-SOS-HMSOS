-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedLocalityGas
public import TiltedIsing.Impl.Tetris.ActivitiesBudget

/-!
# Discharging the positive-budget plaquette premise

`prop:mixed-envelopes#positive-budget-premise`, the proof of Proposition 3.12 [`prop:mixed-envelopes`].
Every incident reference dot or wall face belongs to the coefficient
pattern P, because both transverse endpoints lie in D‡.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Both transverse endpoints of an incident reference face lie in the
radius-two footprint neighborhood (the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
theorem referenceIncident_endpoints_in_footprint (D : Finset Square) (b : Bond)
    (hi : ReferenceIncident (defectNeighborhood D) b) :
    (referenceBondSquares b).1 ∈ footprintStackNeighborhood D ∧
      (referenceBondSquares b).2 ∈ footprintStackNeighborhood D := by
  rcases b with ⟨c,i⟩
  fin_cases i
  all_goals
    dsimp [ReferenceIncident, referenceBondSquares, TiltedIsing.unitVec, Prod.add_def] at hi
    simp only [defectNeighborhood, Finset.mem_biUnion, Finset.mem_Icc, Prod.le_def] at hi
    rcases hi with ⟨a,ha,h⟩ | ⟨a,ha,h⟩
    all_goals
      constructor
      all_goals
        apply Finset.mem_biUnion.mpr
        refine ⟨a,ha,?_⟩
        dsimp [referenceBondSquares, TiltedIsing.unitVec, Prod.add_def]
        simp only [footprintSquareBlock, Finset.mem_Icc, Prod.le_def]
        omega

/-- Incident surface faces belong to the actual footprint,
including the dots and every wall level (the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
theorem referenceIncident_mem_footprint (φ : PlanarFootprintReference)
    (D : Finset Square) (q : SurfacePlaquette φ.spin)
    (hi : ReferenceIncident (defectNeighborhood D) q.val) :
    q ∈ footprintPlaquettes φ.spin (nbhd2 (D : Set Square)) := by
  have hh := referenceIncident_endpoints_in_footprint D q.val hi
  have h1 := hh.1
  have h2 := hh.2
  rw [← Finset.mem_coe, footprintStackNeighborhood_coe] at h1 h2
  rcases q with ⟨⟨c,i⟩,hq⟩
  fin_cases i
  · change (c.1,c.2.1) ∈ nbhd2 (D : Set Square) ∧
      (c.1+1,c.2.1) ∈ nbhd2 (D : Set Square)
    simpa [referenceBondSquares, TiltedIsing.unitVec, Prod.add_def] using And.intro h1 h2
  · change (c.1,c.2.1) ∈ nbhd2 (D : Set Square) ∧
      (c.1,c.2.1+1) ∈ nbhd2 (D : Set Square)
    simpa [referenceBondSquares, TiltedIsing.unitVec, Prod.add_def] using And.intro h1 h2
  · change (c.1,c.2.1) ∈ nbhd2 (D : Set Square)
    simpa [referenceBondSquares] using h1

/-- `prop:mixed-envelopes#positive-budget-premise`, the proof of Proposition 3.12 [`prop:mixed-envelopes`].
For each support in an actual coefficient summand, P contains the
whole reference footprint and every reference plaquette incident to
D†. In the diagonal projection this is exactly the W=P premise of
the positive-budget bound; no budget containment is assumed. -/
theorem mixedEnvelopes_positiveBudgetPremise (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (F : Finset (Finset Square)) (hF : IsPlanarMixedSummand φ β hR P F) :
    ∀ D ∈ F, footprintStackPattern φ.spin D ⊆ P ∧
      ∀ q : SurfacePlaquette φ.spin, ReferenceIncident (defectNeighborhood D) q.val →
        surfacePlaquetteEdge φ.spin q ∈ P := by
  intro D hD
  have hDP : enlargedPattern φ β hR D ⊆ P :=
    ((mem_mixedCandidateSupports φ β hR P D).mp (hF.subset_candidates hD)).2
  have hfoot : footprintStackPattern φ.spin D ⊆ P :=
    (footprintStackPattern_subset_enlargedPatternAtScales φ _ _ _ hR D).trans hDP
  refine ⟨hfoot,?_⟩
  intro q hi
  apply hfoot
  apply Finset.mem_image.mpr
  refine ⟨q.val,?_,rfl⟩
  rw [← Finset.mem_coe, footprintStackBonds_eq φ.spin
    (footprintStack_graph φ.spin φ.monotone (φ.ends 2)) D]
  exact ⟨q,referenceIncident_mem_footprint φ D q hi,rfl⟩

end
end TiltedIsing.Impl.Lozenge

/-!
## `prop:mixed-envelopes#positive-budget-premise`

```lean
theorem mixedEnvelopes_positiveBudgetPremise (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (F : Finset (Finset Square)) (hF : IsPlanarMixedSummand φ β hR P F) :
    ∀ D ∈ F, footprintStackPattern φ.spin D ⊆ P ∧
      ∀ q : SurfacePlaquette φ.spin, ReferenceIncident (defectNeighborhood D) q.val →
        surfacePlaquetteEdge φ.spin q ∈ P
```

* A source coefficient summand: `φ`, `β`, `hR`, `P`, `F`, and `hF : IsPlanarMixedSummand ... P F`.
* Every defect indexing this summand: `∀ D ∈ F`.
* Qφ(D) is contained in P: discharged from the exact union clause of `hF`, through `subset_candidates`.
* Reference footprint contained in P: the first conclusion `footprintStackPattern φ.spin D ⊆ P`.
* Every reference dot and arrow incident to D†: `∀ q : SurfacePlaquette φ.spin` and `ReferenceIncident (defectNeighborhood D) q.val`; the surface-face carrier includes both sorting-direction dots and full wall levels.
* W=P plaquette-set condition after Υ: `surfacePlaquetteEdge φ.spin q ∈ P`, the second conclusion.
* Neighborhood inclusion and enlargement containment are proved; neither is added as a hypothesis.
-/
