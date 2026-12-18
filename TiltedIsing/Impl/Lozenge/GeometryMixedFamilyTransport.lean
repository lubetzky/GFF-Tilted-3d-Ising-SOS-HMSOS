-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedCandidateTransport

/-!
# Transport of whole candidate families

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: compatibility, overlap connectivity, exact union, and
weights are tests on the finite candidate list, with a common lift shift.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Common diagonal shift on the full support carrier (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
def diagonalSupportEquiv (k : ℤ) : Finset Square ≃ Finset Square where
  toFun := diagonalShiftSupport k
  invFun := diagonalShiftSupport (-k)
  left_inv := diagonalShiftSupport_inverse k
  right_inv := by intro D; simpa using diagonalShiftSupport_inverse (-k) D

theorem footprintIncompatible_shift (k : ℤ) (D E : Finset Square) :
    footprintIncompatible (diagonalShiftSupport k D) (diagonalShiftSupport k E) ↔
      footprintIncompatible D E := by
  unfold footprintIncompatible
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine ⟨x + (k,k), (mem_diagonalShiftSupport k D x).mp hx,
      y + (k,k), (mem_diagonalShiftSupport k E y).mp hy, ?_⟩
    simpa [SqStarAdj, Prod.ext_iff, Prod.add_def] using hxy
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine ⟨x - (k,k), (mem_diagonalShiftSupport k D _).mpr (by simpa using hx),
      y - (k,k), (mem_diagonalShiftSupport k E _).mpr (by simpa using hy), ?_⟩
    simpa [SqStarAdj, Prod.ext_iff, Prod.sub_def] using hxy

/-- Family transport preserves all tests in the mixed summand, once the
individual enlargements agree. The latter is discharged by the intrinsic
candidate equivalence, not assumed by the source node. -/
theorem mixedSummand_map_iff (φ ψ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (k : ℤ) (F : Finset (Finset Square))
    (hQ : ∀ D ∈ F, enlargedPattern ψ β hR (diagonalShiftSupport k D) =
      enlargedPattern φ β hR D) :
    IsPlanarMixedSummand ψ β hR P ((diagonalSupportEquiv k).finsetCongr F) ↔
      IsPlanarMixedSummand φ β hR P F := by
  let e := diagonalSupportEquiv k
  let E := e.finsetCongr F
  let f : ↥F ≃ ↥E :=
    { toFun := fun D => ⟨e D, Finset.mem_map.mpr ⟨D, D.property, rfl⟩⟩
      invFun := fun D => ⟨e.symm D, by
        obtain ⟨a, ha, he⟩ := Finset.mem_map.mp D.property
        simpa only [← he, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using ha⟩
      left_inv := by intro D; exact Subtype.ext (e.symm_apply_apply D)
      right_inv := by intro D; exact Subtype.ext (e.apply_symm_apply D) }
  let g : ((enlargedPatternOverlapGraph φ β hR).induce (F : Set _)) ≃g
      ((enlargedPatternOverlapGraph ψ β hR).induce (E : Set _)) :=
    { toEquiv := f
      map_rel_iff' := by
        intro D D'
        change (e D.val ≠ e D'.val ∧
          ¬ Disjoint (enlargedPattern ψ β hR (diagonalShiftSupport k D.val))
            (enlargedPattern ψ β hR (diagonalShiftSupport k D'.val))) ↔
          (D.val ≠ D'.val ∧ _)
        rw [e.injective.ne_iff, hQ D.val D.property, hQ D'.val D'.property]
        rfl }
  have hc := g.connected_iff
  have hu : E.biUnion (enlargedPattern ψ β hR) =
      F.biUnion (enlargedPattern φ β hR) := by
    change (F.map e.toEmbedding).biUnion _ = _
    simp only [Finset.map_eq_image, Finset.image_biUnion]
    exact Finset.biUnion_congr rfl (fun D hD => hQ D hD)
  have hn : E.Nonempty ↔ F.Nonempty := by simp [E]
  have hs : (∀ D ∈ E, IsPlanarDefectSupport D) ↔
      ∀ D ∈ F, IsPlanarDefectSupport D := by
    change (∀ D ∈ F.map e.toEmbedding, _) ↔ _
    simp only [Finset.forall_mem_map]
    apply forall₂_congr
    intro D _
    exact ⟨fun h => by
      have hi := isPlanarDefectSupport_shift (-k) h
      change IsPlanarDefectSupport (diagonalShiftSupport (-k) (diagonalShiftSupport k D)) at hi
      simpa only [diagonalShiftSupport_inverse] using hi,
      isPlanarDefectSupport_shift k⟩
  have hp : (E : Set (Finset Square)).Pairwise (fun D D' => ¬ footprintIncompatible D D') ↔
      (F : Set (Finset Square)).Pairwise (fun D D' => ¬ footprintIncompatible D D') := by
    constructor
    · intro h D hD D' hD' hne
      have hh := h (f ⟨D,hD⟩).property (f ⟨D',hD'⟩).property (e.injective.ne hne)
      exact (footprintIncompatible_shift k D D').not.mp hh
    · intro h D hD D' hD' hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hD
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hD'
      exact (footprintIncompatible_shift k a b).not.mpr (h ha hb (fun hab => hne (congrArg e hab)))
  change (E.Nonempty ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
  rw [hn, hs, hp, ← hc, hu]
  rfl

theorem mixedFamilyWeight_map (φ ψ : PlanarFootprintReference) (β : ℝ)
    (k : ℤ) (F : Finset (Finset Square))
    (hz : ∀ D ∈ F, hmsosDefectActivity ψ β (diagonalShiftSupport k D) =
      hmsosDefectActivity φ β D) :
    (∏ D ∈ (diagonalSupportEquiv k).finsetCongr F, hmsosDefectActivity ψ β D) =
      ∏ D ∈ F, hmsosDefectActivity φ β D := by
  rw [Equiv.finsetCongr_apply, Finset.prod_map]
  exact Finset.prod_congr rfl hz

end
end TiltedIsing.Impl.Lozenge
