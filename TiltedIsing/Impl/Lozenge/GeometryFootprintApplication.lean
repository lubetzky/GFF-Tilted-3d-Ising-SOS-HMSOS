-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryFootprintConnectivity

/-!
# Applying the stack witness to the planar footprint

The cover in §3.1.2 [`sec:fattening`] is disjoint, has at most `75 |D|`
pieces, and consists of the actual reference dots and complete walls.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section

/-- The physical faces of each cover piece, before diagonal projection. -/
def footprintStackPieceBonds (φ : Cube → Bool) (D : Finset Square) :
    (↥(footprintStackNeighborhood D) ⊕ ↥(footprintStackEdges D)) → Finset Bond
  | .inl x => {footprintStackDot φ x.val}
  | .inr e => (footprintStackLevels φ e.val).image (footprintStackBond e.val)

theorem footprintStackPieceBonds_image (φ : Cube → Bool) (D : Finset Square)
    (i : ↥(footprintStackNeighborhood D) ⊕ ↥(footprintStackEdges D)) :
    (footprintStackPieceBonds φ D i).image (fun b => plaquetteEdge b.1 b.2) =
      pieceTiles (footprintStackPieces φ D i) := by
  rcases i with x | e
  · simp [footprintStackPieceBonds, footprintStackPieces, pieceTiles]
  · change ((footprintStackLevels φ e.val).image (footprintStackBond e.val)).image _ =
      (footprintStackRow φ e.val).tiles
    rw [Finset.image_image, footprintStackRow_tiles]
    rfl

theorem footprintStackPieceBonds_subset (φ : Cube → Bool) (D : Finset Square)
    (i : ↥(footprintStackNeighborhood D) ⊕ ↥(footprintStackEdges D)) :
    footprintStackPieceBonds φ D i ⊆ footprintStackBonds φ D := by
  intro b hb
  rcases i with x | e
  · have h := Finset.mem_singleton.mp hb
    rw [h]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e.val, e.property, hb⟩)

theorem footprintStackPieceBonds_unique (φ : Cube → Bool) (D : Finset Square)
    (i j : ↥(footprintStackNeighborhood D) ⊕ ↥(footprintStackEdges D))
    {b : Bond} (hi : b ∈ footprintStackPieceBonds φ D i)
    (hj : b ∈ footprintStackPieceBonds φ D j) : i = j := by
  rcases i with x | e <;> rcases j with y | f
  · have h := (Finset.mem_singleton.mp hi).symm.trans (Finset.mem_singleton.mp hj)
    have hxy : x.val = y.val := Prod.ext
      (congrArg (fun b : Bond => b.1.1) h) (congrArg (fun b : Bond => b.1.2.1) h)
    exact congrArg Sum.inl (Subtype.ext hxy)
  · obtain ⟨z, hz, h⟩ := Finset.mem_image.mp hj
    have ho := congrArg (fun b : Bond => b.2) (h.trans (Finset.mem_singleton.mp hi))
    by_cases hd : f.val.2 = 0 <;> simp [footprintStackBond, footprintStackDot, hd] at ho
  · obtain ⟨z, hz, h⟩ := Finset.mem_image.mp hi
    have ho := congrArg (fun b : Bond => b.2) (h.trans (Finset.mem_singleton.mp hj))
    by_cases hd : e.val.2 = 0 <;> simp [footprintStackBond, footprintStackDot, hd] at ho
  · obtain ⟨z, hz, h⟩ := Finset.mem_image.mp hi
    obtain ⟨w, hw, h'⟩ := Finset.mem_image.mp hj
    exact congrArg Sum.inr (Subtype.ext (footprintStackBond_edge_injective (h.trans h'.symm)))

theorem footprintStack_projection_injective (φ : Cube → Bool) (hg : IsGraphConfiguration φ)
    (hm : Monotone3 φ) (he : ∀ i : Fin 3, HasFiberEnds i φ) (D : Finset Square) :
    Set.InjOn (fun b : Bond => plaquetteEdge b.1 b.2) (footprintStackBonds φ D : Set Bond) := by
  intro b hb c hc hbc
  rw [footprintStackBonds_eq φ hg D] at hb hc
  obtain ⟨q, hq, rfl⟩ := hb
  obtain ⟨r, hr, rfl⟩ := hc
  exact congrArg Subtype.val ((monotoneSurface_isPerfectMatching φ hm he).1 hbc)

/-- Distinct pieces have disjoint projected lozenges, §3.1.2 [`sec:fattening`]. -/
theorem footprintStackPieces_disjoint (φ : Cube → Bool) (hm : Monotone3 φ)
    (he : ∀ i : Fin 3, HasFiberEnds i φ) (D : Finset Square) :
    Pairwise (fun i j => Disjoint (pieceTiles (footprintStackPieces φ D i))
      (pieceTiles (footprintStackPieces φ D j))) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro a hai haj
  rw [← footprintStackPieceBonds_image] at hai haj
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hai
  obtain ⟨c, hc, hca⟩ := Finset.mem_image.mp haj
  have hbc := footprintStack_projection_injective φ (footprintStack_graph φ hm (he 2)) hm he D
    (footprintStackPieceBonds_subset φ D i hb) (footprintStackPieceBonds_subset φ D j hc)
    (hba.trans hca.symm)
  exact hij (footprintStackPieceBonds_unique φ D i j hb (hbc ▸ hc))

theorem footprintStackPieces_multiplicity (φ : Cube → Bool) (hm : Monotone3 φ)
    (he : ∀ i : Fin 3, HasFiberEnds i φ) (D : Finset Square) (a : HexVertex × HexVertex) :
    (Finset.univ.filter fun i => a ∈ pieceTiles (footprintStackPieces φ D i)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hij
  exact Finset.disjoint_left.mp (footprintStackPieces_disjoint φ hm he D hij)
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

theorem footprintStackPattern_in_tiling (φ : Cube → Bool) (hm : Monotone3 φ)
    (he : ∀ i : Fin 3, HasFiberEnds i φ) (D : Finset Square) :
    (footprintStackPattern φ D : Set _) ⊆ surfacePlaquetteImage φ := by
  rw [footprintStackPattern_coe φ (footprintStack_graph φ hm (he 2)) D]
  rintro a ⟨q, hq, rfl⟩
  exact ⟨q, rfl⟩

theorem footprintStackPattern_card (φ : Cube → Bool) (hm : Monotone3 φ)
    (he : ∀ i : Fin 3, HasFiberEnds i φ) (D : Finset Square) :
    (footprintStackPattern φ D).card = (footprintPlaquettes φ (nbhd2 (D : Set Square))).ncard := by
  rw [footprintStackPattern, Finset.card_image_iff.mpr]
  · exact footprintStackBonds_card_eq_plaquettes φ (footprintStack_graph φ hm (he 2)) D
  · exact footprintStack_projection_injective φ (footprintStack_graph φ hm (he 2)) hm he D

/-- `Wφ(D)`, the deterministic footprint enlargement of §3.1.2 [`sec:fattening`].
It uses every long wall stack and all removed pieces, exactly as in
`stackEnlargement`; choosing a finite enumeration does not choose a witness. -/
def footprintStackWitness (φ : Cube → Bool) (hm : Monotone3 φ)
    (he : ∀ i : Fin 3, HasFiberEnds i φ) (D : Finset Square)
    (L R : ℝ) (hR : 2 ≤ R) : Finset (HexVertex × HexVertex) :=
  (stackEnlargement_finite_subset (surfacePlaquetteImage φ)
    (monotoneSurface_isPerfectMatching φ hm he).2 (footprintStackPattern φ D)
    (footprintStackPieces φ D) L hR (footprintStackPattern_in_tiling φ hm he D)).1.toFinset

theorem footprintStackWitness_coe (φ : Cube → Bool) (hm : Monotone3 φ)
    (he : ∀ i : Fin 3, HasFiberEnds i φ) (D : Finset Square)
    (L R : ℝ) (hR : 2 ≤ R) :
    (footprintStackWitness φ hm he D L R hR : Set _) =
      stackEnlargement (surfacePlaquetteImage φ) (footprintStackPattern φ D)
        (footprintStackPieces φ D) L R := Set.Finite.coe_toFinset _

/-- `app:footprint-stack-cover`, §3.1.2 [`sec:fattening`]. All stack-witness
conclusions hold for the deterministic enlargement of an actual footprint,
with the absolute cover constant `C₀ = 75`. -/
theorem footprintStackCover :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SixUnionCounting ∧ StackWitnessEntropy C ∧
      ∀ R L B : ℝ, (hR : 2 ≤ R) → C * R ^ 2 ≤ L → C * L ≤ B →
      ∀ (φ : Cube → Bool) (hm : Monotone3 φ) (he : ∀ i : Fin 3, HasFiberEnds i φ),
      ∀ D : Finset Square, D.Nonempty → SqStarConnected (D : Set Square) →
      B * D.card ≤ (footprintPlaquettes φ (nbhd2 (D : Set Square))).ncard →
      Fintype.card (↥(footprintStackNeighborhood D) ⊕ ↥(footprintStackEdges D)) ≤ 75 * D.card ∧
      footprintStackPattern φ D = Finset.univ.biUnion
        (fun i => pieceTiles (footprintStackPieces φ D i)) ∧
      Pairwise (fun i j => Disjoint (pieceTiles (footprintStackPieces φ D i))
        (pieceTiles (footprintStackPieces φ D j))) ∧
      StackWitnessConclusion C c R L B (surfacePlaquetteImage φ)
        (footprintStackPattern φ D) (footprintStackWitness φ hm he D L R hR)
        (footprintStackPieces φ D) := by
  obtain ⟨C, c, hC, hc, hcount, hent, hw⟩ := stackWitness 75 (by norm_num)
  refine ⟨C, c, hC, hc, hcount, hent, ?_⟩
  intro R L B hR hL hB φ hm he D hDne hD hbad
  have hm' : (1 : ℝ) ≤ D.card := by exact_mod_cast hDne.card_pos
  have hpieces :
      (Fintype.card (↥(footprintStackNeighborhood D) ⊕ ↥(footprintStackEdges D)) : ℝ) ≤
        75 * D.card := by exact_mod_cast footprintStackPieces_count D
  have hmass : B * D.card ≤ (footprintStackPattern φ D).card := by
    rwa [footprintStackPattern_card φ hm he D]
  obtain ⟨W, hW⟩ := hw R L B D.card hR hL hB hm'
    (↥(footprintStackNeighborhood D) ⊕ ↥(footprintStackEdges D))
    (surfacePlaquetteImage φ) (monotoneSurface_isPerfectMatching φ hm he).2
    (footprintStackPattern φ D) (footprintStackPieces φ D)
    (footprintStackPattern_in_tiling φ hm he D)
    (footprintStackPattern_connected φ hm (he 2) D hDne hD)
    (footprintStackPieces_cover φ D) hpieces (by
      intro a ha
      have h := footprintStackPieces_multiplicity φ hm he D a
      have h' : ((Finset.univ.filter fun i => a ∈ pieceTiles (footprintStackPieces φ D i)).card : ℝ) ≤ 1 := by
        exact_mod_cast h
      linarith) hmass
  have heq : W = footprintStackWitness φ hm he D L R hR := by
    apply Finset.coe_injective
    exact hW.construction.trans (footprintStackWitness_coe φ hm he D L R hR).symm
  exact ⟨footprintStackPieces_count D, footprintStackPieces_cover φ D,
    footprintStackPieces_disjoint φ hm he D, heq ▸ hW⟩

end
end TiltedIsing.Impl.Lozenge

/-!
## `app:footprint-stack-cover`

```lean
theorem footprintStackCover :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SixUnionCounting ∧ StackWitnessEntropy C ∧
      ∀ R L B : ℝ, (hR : 2 ≤ R) → C * R ^ 2 ≤ L → C * L ≤ B →
      ∀ (φ : Cube → Bool) (hm : Monotone3 φ) (he : ∀ i : Fin 3, HasFiberEnds i φ),
      ∀ D : Finset Square, D.Nonempty → SqStarConnected (D : Set Square) →
      B * D.card ≤ (footprintPlaquettes φ (nbhd2 (D : Set Square))).ncard →
      Fintype.card (↥(footprintStackNeighborhood D) ⊕ ↥(footprintStackEdges D)) ≤ 75 * D.card ∧
      footprintStackPattern φ D = Finset.univ.biUnion
        (fun i => pieceTiles (footprintStackPieces φ D i)) ∧
      Pairwise (fun i j => Disjoint (pieceTiles (footprintStackPieces φ D i))
        (pieceTiles (footprintStackPieces φ D j))) ∧
      StackWitnessConclusion C c R L B (surfacePlaquetteImage φ)
        (footprintStackPattern φ D) (footprintStackWitness φ hm he D L R hR)
        (footprintStackPieces φ D)
```

* Absolute constants: `∃ C c`, before all scales, references and supports; `SixUnionCounting` and `StackWitnessEntropy C` are the same family assertions as the proposition.
* Parameters as in the proposition: `R L B`, `hR`, `C * R^2 ≤ L`, `C * L ≤ B`.
* Monotone reference tiling: `φ hm he`; its matching is `surfacePlaquetteImage φ`.
* For each defect support: `D`, nonempty and square-star-connected.
* Bad footprint threshold: `B * D.card ≤ footprintPlaquettes ... .ncard`.
* T is the projected footprint: `footprintStackPattern φ D`, with the equality to the `footprintTileSet` proved by `footprintStackPattern_coe`.
* At most 25|D| dots and 50|D| complete walls: the pieces are `footprintStackPieces`; their individual bounds are `footprintStackNeighborhood_card_le` and `footprintStackEdges_card_le`.
* C₀=75 and m=|D|: the first conclusion bounds the total number of pieces by `75 * D.card`; the proof invokes `stackWitness 75` at `m = D.card`.
* Disjoint straight rows and dots: the cover equality and pairwise disjointness clauses, with each wall projected to `footprintStackRow`.
* Wφ(D) denotes the resulting enlargement: `footprintStackWitness` is exactly `stackEnlargement`, and `StackWitnessConclusion` supplies all conclusions of the source proposition for that same witness.
-/

/-!
Verification: `#print axioms TiltedIsing.Impl.Lozenge.footprintStackCover`
returned `[propext, Classical.choice, Quot.sound]`.
-/
