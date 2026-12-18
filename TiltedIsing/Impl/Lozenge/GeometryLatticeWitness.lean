-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryLatticeFootprintPieces

/-!
# Translation of the deterministic enlarged witness

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: translate all complete rows, retain the
same long rows, and translate their Euclidean tubes and removed pieces.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The union of a prescribed region over the retained rows; an
index-independent form of the unions in the proof of Proposition 3.6 [`prop:stack-witness`]. -/
def longRowRegion {ι : Type*} (p : ι → StackCoverPiece) (L : ℝ)
    (U : StraightRow → Set (HexVertex × HexVertex)) : Set (HexVertex × HexVertex) :=
  {e | ∃ i J, p i = Sum.inr J ∧ L ≤ (J.length : ℝ) ∧ e ∈ U J}

theorem longRowRegion_translate {ι κ : Type*} (f : ι ≃ κ)
    (p : κ → StackCoverPiece) (q : ι → StackCoverPiece) (t : HexCoord)
    (hq : ∀ i, q i = translatedPiece t (p (f i)))
    (U V : StraightRow → Set (HexVertex × HexVertex))
    (hU : ∀ J e, translatedEdge t e ∈ V (translatedRow t J) ↔ e ∈ U J)
    (L : ℝ) (e : HexVertex × HexVertex) :
    translatedEdge t e ∈ longRowRegion q L V ↔ e ∈ longRowRegion p L U := by
  constructor
  · rintro ⟨i,J,hi,hL,he⟩
    cases hp : p (f i) with
    | inl a => simp [hq i, hp, translatedPiece] at hi
    | inr K =>
      have hJ : translatedRow t K = J := by
        simpa only [hq i, hp, translatedPiece, Sum.map_inr, Sum.inr.injEq] using hi
      subst J
      exact ⟨f i,K,hp,hL,(hU K e).mp he⟩
  · rintro ⟨i,J,hi,hL,he⟩
    refine ⟨f.symm i,translatedRow t J,?_,hL,(hU J e).mpr he⟩
    simp [hq, hi, translatedPiece]

theorem rowRemainder_mem_iff_longRowRegion {ι : Type*} [Fintype ι]
    (T : Finset (HexVertex × HexVertex)) (p : ι → StackCoverPiece) (L : ℝ)
    (e : HexVertex × HexVertex) :
    e ∈ rowRemainder T p L ↔ e ∈ T ∧
      e ∉ longRowRegion p L (fun J => (J.tiles : Set _)) := by
  have h (e : HexVertex × HexVertex) :
      e ∈ (retainedRows p L).biUnion (fun i => pieceTiles (p i)) ↔
      e ∈ longRowRegion p L (fun J => (J.tiles : Set _)) := by
    simp only [Finset.mem_biUnion, mem_retainedRows_iff_exists, longRowRegion,
      Set.mem_setOf_eq, Finset.mem_coe]
    constructor
    · rintro ⟨i,⟨J,hi,hL⟩,he⟩
      exact ⟨i,J,hi,hL,by simpa only [hi, pieceTiles] using he⟩
    · rintro ⟨i,J,hi,hL,he⟩
      exact ⟨i,⟨J,hi,hL⟩,by simpa only [hi, pieceTiles] using he⟩
  simp only [rowRemainder, Finset.mem_sdiff, h]

theorem mem_translatedPattern (t : HexCoord) (P : Finset (HexVertex × HexVertex))
    (e : HexVertex × HexVertex) : translatedEdge t e ∈ translatedPattern t P ↔ e ∈ P := by
  change (edgeTranslationEquiv t) e ∈ P.map (edgeTranslationEquiv t).toEmbedding ↔ _
  simp

/-- The full deterministic witness, including its removed pieces,
commutes with physical translations (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). -/
theorem footprintStackWitness_latticeShift (v : Cube) (φ : PlanarFootprintReference)
    (D : Finset Square) (L R : ℝ) (hR : 2 ≤ R) :
    footprintStackWitness (latticeShiftReference v φ).spin
        (latticeShiftReference v φ).monotone (latticeShiftReference v φ).ends
        (latticeShiftSupport v D) L R hR =
      translatedPattern (-diagProj v)
        (footprintStackWitness φ.spin φ.monotone φ.ends D L R hR) := by
  let t := -diagProj v
  let p := footprintStackPieces φ.spin D
  let q := footprintStackPieces (latticeShiftReference v φ).spin (latticeShiftSupport v D)
  let f := footprintPiecesLatticeEquiv v D
  have hq : ∀ i, q i = translatedPiece t (p (f i)) := footprintStackPieces_latticeShift v φ D
  have ht (J : StraightRow) (e : HexVertex × HexVertex) :
      translatedEdge t e ∈ (translatedRow t J).tiles ↔ e ∈ J.tiles := by
    rw [translatedRow_tiles]
    exact mem_translatedPattern t J.tiles e
  apply Finset.coe_injective
  apply Set.ext
  intro a
  obtain ⟨e,rfl⟩ := (edgeTranslationEquiv t).surjective a
  change translatedEdge t e ∈ (footprintStackWitness (latticeShiftReference v φ).spin
    (latticeShiftReference v φ).monotone (latticeShiftReference v φ).ends
    (latticeShiftSupport v D) L R hR : Set _) ↔
    translatedEdge t e ∈ (translatedPattern t (footprintStackWitness φ.spin φ.monotone φ.ends D L R hR) : Set _)
  simp only [Finset.mem_coe]
  rw [mem_translatedPattern, ← Finset.mem_coe, ← Finset.mem_coe,
    footprintStackWitness_coe, footprintStackWitness_coe]
  simp only [stackEnlargement, Set.mem_union, mem_retainedTubeUnion_iff, Finset.mem_coe,
    rowRemainder_mem_iff_longRowRegion]
  have hlong := longRowRegion_translate f p q t hq
    (fun J => straightTube φ.tiling J R)
    (fun J => straightTube (latticeShiftReference v φ).tiling J R)
    (fun J e => straightTube_latticeShift_mem v φ J R e) L e
  have hrem := longRowRegion_translate f p q t hq
    (fun J => (J.tiles : Set _)) (fun J => (J.tiles : Set _)) ht L e
  have hfoot := footprintStackPattern_latticeShift v φ D
  change (_ ∨ _ ∧ _) ↔ (_ ∨ _ ∧ _)
  rw [show footprintStackPattern (latticeShiftReference v φ).spin (latticeShiftSupport v D) =
    translatedPattern t (footprintStackPattern φ.spin D) from hfoot,
    mem_translatedPattern]
  exact or_congr hlong (and_congr Iff.rfl hrem.not)

/-- The good/bad branch and the bad witness are both translation
covariant, so Q itself is (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). -/
theorem enlargedPattern_latticeShift (v : Cube) (φ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (D : Finset Square) :
    enlargedPattern (latticeShiftReference v φ) β hR (latticeShiftSupport v D) =
      translatedPattern (-diagProj v) (enlargedPattern φ β hR D) := by
  have hcard : (translatedPattern (-diagProj v) (footprintStackPattern φ.spin D)).card =
      (footprintStackPattern φ.spin D).card := Finset.card_map _
  unfold enlargedPattern enlargedPatternAtScales
  rw [footprintStackPattern_latticeShift, hcard, latticeShiftSupport_card]
  split_ifs
  · rfl
  · exact footprintStackWitness_latticeShift v φ D _ _ hR

end
end TiltedIsing.Impl.Lozenge
