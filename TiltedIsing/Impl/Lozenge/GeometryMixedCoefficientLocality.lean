-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedFamilyTransport

/-!
# Coefficient locality under intrinsic restrictions

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: restrictions read projected footprints,
so the common diagonal ambiguity of the lift cannot change their value.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- An intrinsic footprint restriction (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]).
The predicate may include fixed domain data or transported reference data;
its argument is the complete projected reference footprint. -/
def footprintAvailable (φ : PlanarFootprintReference)
    (r : Finset (HexVertex × HexVertex) → Prop) : Set (Finset Square) :=
  {D | r (footprintStackPattern φ.spin D)}

/-- One common shift identifies the *entire* finite candidate lists,
including the reverse membership test. -/
theorem mixedCandidates_shift_iff (φ ψ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (hφ : (P : Set _) ⊆ φ.tiling) (hψ : (P : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected) :
    ∃ k : ℤ,
      (∀ D, diagonalShiftSupport k D ∈ mixedCandidateSupports ψ β hR P ↔
        D ∈ mixedCandidateSupports φ β hR P) ∧
      (∀ D ∈ mixedCandidateSupports φ β hR P,
        enlargedPattern ψ β hR (diagonalShiftSupport k D) = enlargedPattern φ β hR D ∧
        footprintStackPattern ψ.spin (diagonalShiftSupport k D) = footprintStackPattern φ.spin D ∧
        hmsosDefectActivity ψ β (diagonalShiftSupport k D) = hmsosDefectActivity φ β D) := by
  obtain ⟨k, e, he⟩ := mixedCandidates_equiv φ ψ β hR P hφ hψ hconn
  refine ⟨-k, ?_, ?_⟩
  · intro D
    constructor
    · intro hD
      obtain ⟨E, hE⟩ := e.surjective ⟨diagonalShiftSupport (-k) D, hD⟩
      have hED : E.val = D := diagonalShiftSupport_injective (-k)
        ((he E).1.symm.trans (congrArg Subtype.val hE))
      exact hED ▸ E.property
    · intro hD
      rw [← (he ⟨D,hD⟩).1]
      exact (e ⟨D,hD⟩).property
  · intro D hD
    simpa only [(he ⟨D,hD⟩).1] using (he ⟨D,hD⟩).2

/-- Locality of the actual restricted coefficient, with no convergence
or nonempty-availability hypothesis (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). -/
theorem restrictedMixedCoefficient_locality (φ ψ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (hφ : (P : Set _) ⊆ φ.tiling) (hψ : (P : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected)
    (r : Finset (HexVertex × HexVertex) → Prop) :
    restrictedMixedCoefficient φ β hR (footprintAvailable φ r) P =
      restrictedMixedCoefficient ψ β hR (footprintAvailable ψ r) P := by
  obtain ⟨k, hc, hd⟩ := mixedCandidates_shift_iff φ ψ β hR P hφ hψ hconn
  let e := (diagonalSupportEquiv k).finsetCongr
  unfold restrictedMixedCoefficient
  conv_rhs => rw [← e.tsum_eq]
  apply tsum_congr
  intro F
  have hsub : e F ⊆ mixedCandidateSupports ψ β hR P ↔
      F ⊆ mixedCandidateSupports φ β hR P := by
    change F.map (diagonalSupportEquiv k).toEmbedding ⊆ _ ↔ _
    constructor
    · intro h D hD
      exact (hc D).mp (h (Finset.mem_map.mpr ⟨D, hD, rfl⟩))
    · intro h D hD
      obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hD
      exact (hc E).mpr (h hE)
  by_cases hF : F ⊆ mixedCandidateSupports φ β hR P
  · have hQ := fun D hD => (hd D (hF hD)).1
    have htest := mixedSummand_map_iff φ ψ β hR P k F hQ
    change IsPlanarMixedSummand ψ β hR P (e F) ↔
      IsPlanarMixedSummand φ β hR P F at htest
    have ha : (∀ D ∈ e F, D ∈ footprintAvailable ψ r) ↔
        ∀ D ∈ F, D ∈ footprintAvailable φ r := by
      change (∀ D ∈ F.map (diagonalSupportEquiv k).toEmbedding, _) ↔ _
      simp only [Finset.forall_mem_map]
      apply forall₂_congr
      intro D hD
      change r (footprintStackPattern ψ.spin (diagonalShiftSupport k D)) ↔ _
      rw [(hd D (hF hD)).2.1]
      rfl
    simp only [htest, ha]
    split_ifs
    · exact (mixedFamilyWeight_map φ ψ β k F (fun D hD => (hd D (hF hD)).2.2)).symm
    · rfl
  · have hn : ¬ IsPlanarMixedSummand φ β hR P F :=
      fun h => hF h.subset_candidates
    have hn' : ¬ IsPlanarMixedSummand ψ β hR P (e F) :=
      fun h => hF (hsub.mp h.subset_candidates)
    simp only [hn, hn', false_and, if_false]

/-- The unrestricted coefficient is independent of the reference tiling
containing the connected pattern (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). -/
theorem mixedCoefficient_locality (φ ψ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (hφ : (P : Set _) ⊆ φ.tiling) (hψ : (P : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected) :
    mixedCoefficient φ β hR P = mixedCoefficient ψ β hR P := by
  have h := restrictedMixedCoefficient_locality φ ψ β hR P hφ hψ hconn (fun _ => True)
  have he (χ : PlanarFootprintReference) : footprintAvailable χ (fun _ => True) = Set.univ := rfl
  simpa only [he, restrictedMixedCoefficient_univ] using h

end
end TiltedIsing.Impl.Lozenge
