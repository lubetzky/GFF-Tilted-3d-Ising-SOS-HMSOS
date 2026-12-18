-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryLatticeWitness

/-! # Intrinsic family tests under simultaneous translations

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: a carrier equivalence preserving the actual supports
and patterns transports every family test.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Helper transporting the exact family test under proven carrier maps. -/
theorem mixedSummand_transport_iff (φ ψ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (e : Finset Square ≃ Finset Square)
    (a : (HexVertex × HexVertex) ≃ (HexVertex × HexVertex))
    (hsupport : ∀ D, IsPlanarDefectSupport (e D) ↔ IsPlanarDefectSupport D)
    (hcompat : ∀ D E, footprintIncompatible (e D) (e E) ↔ footprintIncompatible D E)
    (F : Finset (Finset Square))
    (hQ : ∀ D ∈ F, enlargedPattern ψ β hR (e D) =
      a.finsetCongr (enlargedPattern φ β hR D)) :
    IsPlanarMixedSummand ψ β hR (a.finsetCongr P) (e.finsetCongr F) ↔
      IsPlanarMixedSummand φ β hR P F := by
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
          ¬ Disjoint (enlargedPattern ψ β hR (e D.val))
            (enlargedPattern ψ β hR (e D'.val))) ↔
          (D.val ≠ D'.val ∧ _)
        rw [e.injective.ne_iff, hQ D.val D.property, hQ D'.val D'.property]
        simp only [Equiv.finsetCongr_apply, Finset.disjoint_map]
        rfl }
  have hc := g.connected_iff
  have hu : E.biUnion (enlargedPattern ψ β hR) =
      a.finsetCongr (F.biUnion (enlargedPattern φ β hR)) := by
    change (F.map e.toEmbedding).biUnion _ = _
    simp only [Finset.map_eq_image, Finset.image_biUnion]
    calc
      _ = F.biUnion (fun D => a.finsetCongr (enlargedPattern φ β hR D)) :=
        Finset.biUnion_congr rfl hQ
      _ = _ := by simp only [Equiv.finsetCongr_apply, Finset.map_eq_image, Finset.biUnion_image]
  have hn : E.Nonempty ↔ F.Nonempty := by simp [E]
  have hs : (∀ D ∈ E, IsPlanarDefectSupport D) ↔
      ∀ D ∈ F, IsPlanarDefectSupport D := by
    change (∀ D ∈ F.map e.toEmbedding, _) ↔ _
    simp only [Finset.forall_mem_map]
    apply forall₂_congr
    intro D _
    exact hsupport D
  have hp : (E : Set (Finset Square)).Pairwise (fun D D' => ¬ footprintIncompatible D D') ↔
      (F : Set (Finset Square)).Pairwise (fun D D' => ¬ footprintIncompatible D D') := by
    constructor
    · intro h D hD D' hD' hne
      have hh := h (f ⟨D,hD⟩).property (f ⟨D',hD'⟩).property (e.injective.ne hne)
      exact (hcompat D D').not.mp hh
    · intro h D hD D' hD' hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hD
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hD'
      exact (hcompat a b).not.mpr (h ha hb (fun hab => hne (congrArg e hab)))
  change (E.Nonempty ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
  rw [hn, hs, hp, ← hc, hu, a.finsetCongr.injective.eq_iff]
  rfl


end
end TiltedIsing.Impl.Lozenge
