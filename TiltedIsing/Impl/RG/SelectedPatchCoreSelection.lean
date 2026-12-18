-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchCoreGrid
import Mathlib.Tactic

/-! # Select the actual finite tiles meeting a geometric fat core

See the proof of Lemma 5.4 [`lem:fat-coverage`]. The core is selected by positive area intersection
inside the given partial pattern. No complete tiling extension is
assumed or constructed.
-/

public section
open Classical MeasureTheory Set
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Positive-area closure restricted to the actual finite pattern. -/
@[expose] noncomputable def selectedPatchCoreTiles
    (P : Finset (HexVertex × HexVertex)) (A : Set DiagonalPoint) : Finset (HexVertex × HexVertex) :=
  P.filter fun e => 0 < diagonalArea (lozengeRegion e ∩ A)

theorem selectedPatchCoreTiles_subset (P : Finset (HexVertex × HexVertex)) (A : Set DiagonalPoint) :
    selectedPatchCoreTiles P A ⊆ P := Finset.filter_subset _ _

/-- The positive-intersection selection still covers every point of
the open core, including points on the sides of elementary triangles. -/
theorem selectedPatchCoreTiles_cover (P : Finset (HexVertex × HexVertex))
    (A : Set DiagonalPoint) (hA : IsOpen A) (hcore : A ⊆ coveredRegion (P : Set _)) :
    A ⊆ coveredRegion (selectedPatchCoreTiles P A : Set _) := by
  intro x hx
  obtain ⟨e,he,hxe⟩ := Set.mem_iUnion₂.mp (hcore hx)
  have hp : 0 < diagonalArea (lozengeRegion e ∩ A) := by
    rcases hxe with hxv | hxv
    · have h := diagonalArea_triangleRegion_inter_pos hA hxv hx
      apply h.trans_le
      unfold diagonalArea
      exact mul_le_mul' le_rfl
        (measure_mono (Set.inter_subset_inter_left A Set.subset_union_left))
    · have h := diagonalArea_triangleRegion_inter_pos hA hxv hx
      apply h.trans_le
      unfold diagonalArea
      exact mul_le_mul' le_rfl
        (measure_mono (Set.inter_subset_inter_left A Set.subset_union_right))
  exact Set.mem_iUnion₂.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hp⟩,hxe⟩

theorem selectedPatchCoreTiles_inter_nonempty (P : Finset (HexVertex × HexVertex))
    (A : Set DiagonalPoint) (e : HexVertex × HexVertex) (he : e ∈ selectedPatchCoreTiles P A) :
    (lozengeRegion e ∩ A).Nonempty := by
  by_contra hn
  have hp := (Finset.mem_filter.mp he).2
  simp only [Set.not_nonempty_iff_eq_empty.mp hn,diagonalArea,measure_empty,mul_zero,
    lt_self_iff_false] at hp

/-- The discarded finite tile region meets the core only on a null
set. This controls the exceptional tiles by the source's area remainder. -/
theorem selectedPatchCoreTiles_discarded_inter_null (P : Finset (HexVertex × HexVertex))
    (A : Set DiagonalPoint) :
    volume (coveredRegion ((P \ selectedPatchCoreTiles P A : Finset _) : Set _) ∩ A) = 0 := by
  have hn (e : {e // e ∈ P \ selectedPatchCoreTiles P A}) :
      volume (lozengeRegion e.val ∩ A) = 0 := by
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp e.property
    have hz : diagonalArea (lozengeRegion e.val ∩ A) = 0 := by
      apply le_antisymm _ bot_le
      apply not_lt.mp
      intro hp
      exact hn (Finset.mem_filter.mpr ⟨he,hp⟩)
    have hk : ENNReal.ofReal (1/Real.sqrt 3) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hz).resolve_left hk
  have hs : coveredRegion ((P \ selectedPatchCoreTiles P A : Finset _) : Set _) ∩ A ⊆
      ⋃ e : {e // e ∈ P \ selectedPatchCoreTiles P A}, lozengeRegion e.val ∩ A := by
    rintro x ⟨hx,hA⟩
    obtain ⟨e,he,hxe⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨e,he⟩,hxe,hA⟩
  exact measure_mono_null hs (measure_iUnion_null hn)

/-- Area of the discarded tile region is at most the literal
exceptional-region area in the fatness decomposition. -/
theorem selectedPatchCoreTiles_discarded_volume_le (P : Finset (HexVertex × HexVertex))
    (A B : Set DiagonalPoint) (hP : coveredRegion (P : Set _) = A ∪ B) :
    volume (coveredRegion ((P \ selectedPatchCoreTiles P A : Finset _) : Set _)) ≤ volume B := by
  let E := P \ selectedPatchCoreTiles P A
  have hsub : coveredRegion (E : Set _) \ A ⊆ B := by
    rintro x ⟨hx,hxA⟩
    obtain ⟨e,he,hxe⟩ := Set.mem_iUnion₂.mp hx
    have hxP : x ∈ coveredRegion (P : Set _) :=
      Set.mem_iUnion₂.mpr ⟨e,(Finset.mem_sdiff.mp he).1,hxe⟩
    rw [hP] at hxP
    exact hxP.resolve_left hxA
  calc
    _ ≤ volume (coveredRegion (E : Set _) ∩ A) + volume (coveredRegion (E : Set _) \ A) :=
      measure_le_inter_add_sdiff _ _ _
    _ = volume (coveredRegion (E : Set _) \ A) := by
      rw [selectedPatchCoreTiles_discarded_inter_null,zero_add]
    _ ≤ volume B := measure_mono hsub

/-- Area-to-cardinality bound for a finite partial matching. This is
the inset argument from the full-tiling version, with uniqueness
taken directly from the actual partial pattern. -/
theorem selectedPatch_partial_card_le_volume
    (P : Finset (HexVertex × HexVertex))
    (hP : ∀ e ∈ P, honeycomb.Adj e.1 e.2)
    (hdisj : ∀ e ∈ P, ∀ f ∈ P,
      (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f) :
    ENNReal.ofReal (1/16)*P.card ≤ volume (coveredRegion (P : Set _)) := by
  have hinj : Set.InjOn tileBlackAnchor (P : Set _) := by
    intro e he f hf ha
    have he' : blackVertex (tileBlackAnchor e) = e.1 ∨ blackVertex (tileBlackAnchor e) = e.2 := by
      rcases honeycomb_edge_canonical (hP e he) with h | h <;>
        rw [h] <;> simp [tileBlackAnchor,blackVertex,whiteVertex]
    have hf' : blackVertex (tileBlackAnchor f) = f.1 ∨ blackVertex (tileBlackAnchor f) = f.2 := by
      rcases honeycomb_edge_canonical (hP f hf) with h | h <;>
        rw [h] <;> simp [tileBlackAnchor,blackVertex,whiteVertex]
    rw [ha] at he'
    apply hdisj e he f hf
    rcases he' with he' | he' <;> rcases hf' with hf' | hf'
    · exact Or.inl (he'.symm.trans hf')
    · exact Or.inr (Or.inl (he'.symm.trans hf'))
    · exact Or.inr (Or.inr (Or.inl (he'.symm.trans hf')))
    · exact Or.inr (Or.inr (Or.inr (he'.symm.trans hf')))
  have hd : (P : Set _).PairwiseDisjoint (fun e => blackInset (tileBlackAnchor e)) :=
    fun e he f hf hef => blackInset_disjoint (fun h => hef (hinj he hf h))
  calc
    _ = ∑ e ∈ P, volume (blackInset (tileBlackAnchor e)) := by
      simp [volume_blackInset,mul_comm]
    _ = volume (⋃ e ∈ P, blackInset (tileBlackAnchor e)) :=
      (measure_biUnion_finset hd (fun _ _ => measurableSet_Icc.prod measurableSet_Icc)).symm
    _ ≤ volume (coveredRegion (P : Set _)) := by
      apply measure_mono
      intro x hx
      obtain ⟨e,he,hxe⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨e,he,blackInset_subset_lozenge (hP e he) hxe⟩

end TiltedIsing.Impl.RG
