-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedCoefficient

/-!
# Finite candidate lists for mixed coefficients

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: a candidate support is a subset
of the finitely many transverse columns whose reference dots lie in P.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

theorem PlanarFootprintReference.dot_injective (φ : PlanarFootprintReference) :
    Function.Injective (planarFootprintDot φ.spin) := by
  intro x y hxy
  let q : SurfacePlaquette φ.spin := ⟨footprintStackDot φ.spin x,
    footprintStack_dot_face φ.spin (footprintStack_graph φ.spin φ.monotone (φ.ends 2)) x⟩
  let r : SurfacePlaquette φ.spin := ⟨footprintStackDot φ.spin y,
    footprintStack_dot_face φ.spin (footprintStack_graph φ.spin φ.monotone (φ.ends 2)) y⟩
  have hqr : q = r := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).1 hxy
  exact Prod.ext (congrArg (fun s : SurfacePlaquette φ.spin => s.val.1.1) hqr)
    (congrArg (fun s : SurfacePlaquette φ.spin => s.val.1.2.1) hqr)

/-- The finite list of columns whose dots occur in P, Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]. -/
def mixedCandidateColumns (φ : PlanarFootprintReference) (P : Finset (HexVertex × HexVertex)) :
    Finset Square :=
  (P.finite_toSet.preimage φ.dot_injective.injOn).toFinset

@[simp] theorem mem_mixedCandidateColumns (φ : PlanarFootprintReference)
    (P : Finset (HexVertex × HexVertex)) (x : Square) :
    x ∈ mixedCandidateColumns φ P ↔ planarFootprintDot φ.spin x ∈ P :=
  Set.Finite.mem_toFinset _

theorem footprintStack_support_mem_neighborhood (D : Finset Square) {x : Square} (hx : x ∈ D) :
    x ∈ footprintStackNeighborhood D := by
  apply Finset.mem_biUnion.mpr
  refine ⟨x, hx, ?_⟩
  simp [footprintSquareBlock, Prod.le_def]

theorem mixedCandidateColumns_contains (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex)) (D : Finset Square)
    (hDP : enlargedPattern φ β hR D ⊆ P) : D ⊆ mixedCandidateColumns φ P := by
  intro x hx
  apply (mem_mixedCandidateColumns φ P x).mpr
  apply hDP
  exact footprintStackPattern_subset_enlargedPatternAtScales φ
    (historyBudget β) (historyLength β) (historyRadius β) hR D
    (planarFootprintDot_mem φ.spin D (footprintStack_support_mem_neighborhood D hx))

/-- Enumerate all support candidates by a finite powerset and the exact
enlarged-pattern containment test, Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]. This list does not
assert independence of the ambient tiling; that is a separate locality claim. -/
def mixedCandidateSupports (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex)) :
    Finset (Finset Square) :=
  (mixedCandidateColumns φ P).powerset.filter
    fun D => IsPlanarDefectSupport D ∧ enlargedPattern φ β hR D ⊆ P

theorem mem_mixedCandidateSupports (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex)) (D : Finset Square) :
    D ∈ mixedCandidateSupports φ β hR P ↔
      IsPlanarDefectSupport D ∧ enlargedPattern φ β hR D ⊆ P := by
  simp only [mixedCandidateSupports, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨mixedCandidateColumns_contains φ β hR P D h.2, h⟩⟩

theorem IsPlanarMixedSummand.subset_candidates {φ : PlanarFootprintReference} {β : ℝ}
    {hR : 2 ≤ historyRadius β} {P : Finset (HexVertex × HexVertex)}
    {F : Finset (Finset Square)} (hF : IsPlanarMixedSummand φ β hR P F) :
    F ⊆ mixedCandidateSupports φ β hR P := by
  intro D hD
  apply (mem_mixedCandidateSupports φ β hR P D).mpr
  refine ⟨hF.2.1 D hD, ?_⟩
  intro e he
  rw [← hF.2.2.2.2]
  exact Finset.mem_biUnion.mpr ⟨D, hD, he⟩

/-- The coefficient's nominally infinite sum is exactly a finite sum over
subfamilies of its finite candidate list (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). -/
theorem mixedCoefficient_eq_finite_sum (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex)) :
    mixedCoefficient φ β hR P =
      ∑ F ∈ (mixedCandidateSupports φ β hR P).powerset,
        if IsPlanarMixedSummand φ β hR P F
        then ∏ D ∈ F, hmsosDefectActivity φ β D else 0 := by
  apply tsum_eq_sum
  intro F hF
  have hn : ¬ IsPlanarMixedSummand φ β hR P F := by
    intro hf
    exact hF (Finset.mem_powerset.mpr hf.subset_candidates)
  exact if_neg hn

end
end TiltedIsing.Impl.Lozenge
