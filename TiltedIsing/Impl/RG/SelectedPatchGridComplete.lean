-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchGrid
public import TiltedIsing.Impl.RG.SelectedPatchTranslate
import Mathlib.Tactic

/-! # Complete finite candidate grid and deterministic anchoring

The grid in the proof of Lemma 5.4 [`lem:fat-coverage`]; §5.3 [`sec:first-integration`] has a unique index
for every support vertex. The candidates below include every square
which can contribute a vertex to the support, without an arbitrary
finite search window.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- The unique half-open grid index relative to the chosen anchor. -/
@[expose] def selectedPatchGridIndex (L : ℕ+) (o : HexCoord) (v : HexVertex) : HexCoord :=
  ((v.1.1-o.1)/(L : ℤ), (v.1.2-o.2)/(L : ℤ))

theorem mem_selectedPatchGridSquare_iff_index (L : ℕ+) (o q : HexCoord) (v : HexVertex) :
    v ∈ selectedPatchGridSquare L o q ↔ selectedPatchGridIndex L o v = q := by
  have hL : (0 : ℤ) < L := by exact_mod_cast L.pos
  rcases q with ⟨q₁,q₂⟩
  rw [mem_selectedPatchGridSquare]
  simp only [selectedPatchGridIndex, Prod.mk.injEq, Int.ediv_eq_iff_of_pos hL]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨⟨by nlinarith,by nlinarith⟩,⟨by nlinarith,by nlinarith⟩⟩
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

/-- Canonical finite candidates: precisely the cells which meet the
support. Empty supports give no candidates. -/
@[expose] def selectedPatchGridCandidates (L : ℕ+) (o : HexCoord)
    (V : Finset HexVertex) : Finset HexCoord := V.image (selectedPatchGridIndex L o)

/-- The complete retained grid of the proof of Lemma 5.4 [`lem:fat-coverage`]. -/
@[expose] def selectedPatchCompleteGrid (L : ℕ+) (o : HexCoord)
    (V : Finset HexVertex) : Finset HexCoord :=
  selectedPatchRetainedGrid L o V (selectedPatchGridCandidates L o V)

theorem selectedPatchGridCandidates_complete (L : ℕ+) (o : HexCoord)
    (V : Finset HexVertex) (v : HexVertex) (hv : v ∈ V) :
    selectedPatchGridIndex L o v ∈ selectedPatchGridCandidates L o V :=
  Finset.mem_image.mpr ⟨v,hv,rfl⟩

theorem selectedPatch_completeGrid_membership (L : ℕ+) (o : HexCoord)
    (V : Finset HexVertex) (v : HexVertex) :
    v ∈ (selectedPatchCompleteGrid L o V).biUnion (selectedPatchGridSquare L o) ↔
      v ∈ V ∧ selectedPatchGridSquare L o (selectedPatchGridIndex L o v) ⊆ V := by
  constructor
  · intro hv
    obtain ⟨q,hq,hv⟩ := Finset.mem_biUnion.mp hv
    have he := (mem_selectedPatchGridSquare_iff_index L o q v).mp hv
    have hsub := (Finset.mem_filter.mp hq).2
    exact ⟨hsub hv,he.symm ▸ hsub⟩
  · rintro ⟨hv,hsub⟩
    exact Finset.mem_biUnion.mpr ⟨selectedPatchGridIndex L o v,
      Finset.mem_filter.mpr ⟨selectedPatchGridCandidates_complete L o V v hv,hsub⟩,
      (mem_selectedPatchGridSquare_iff_index L o _ v).mpr rfl⟩

theorem selectedPatchGridSquare_card (L : ℕ) (o q : HexCoord) :
    (selectedPatchGridSquare L o q).card = 2*L^2 := by
  have h₁ : o.1+(L : ℤ)*(q.1+1)-(o.1+(L : ℤ)*q.1) = L := by ring
  have h₂ : o.2+(L : ℤ)*(q.2+1)-(o.2+(L : ℤ)*q.2) = L := by ring
  simp only [selectedPatchGridSquare, Finset.product_eq_sprod, Finset.card_product, Int.card_Ico,
    h₁,h₂,Int.toNat_natCast,Finset.card_univ,Fintype.card_bool]
  ring

/-- Exact coverage count: disjoint retained squares contribute `2L²`
vertices each, with both colors retained. -/
theorem selectedPatch_completeGrid_card (L : ℕ+) (o : HexCoord) (V : Finset HexVertex) :
    ((selectedPatchCompleteGrid L o V).biUnion (selectedPatchGridSquare L o)).card =
      (selectedPatchCompleteGrid L o V).card * (2*(L : ℕ)^2) := by
  rw [Finset.card_biUnion]
  · simp [selectedPatchGridSquare_card]
  · intro a _ b _ hab
    exact selectedPatchGridSquare_disjoint L L.pos o a b hab

theorem selectedPatchGridIndex_translate (L : ℕ+) (o a : HexCoord) (v : HexVertex) :
    selectedPatchGridIndex L (o+a) (translateHex a v) = selectedPatchGridIndex L o v := by
  simp [selectedPatchGridIndex,translateHex,add_sub_add_right_eq_sub]

/-- The lexicographically first coordinate of a nonempty support,
as prescribed at §5.3 [`sec:first-integration`]. No arbitrary choice is used. -/
@[expose] noncomputable def selectedPatchAnchor (V : Finset HexVertex) (hV : V.Nonempty) : HexCoord :=
  ofLex ((V.image (fun v => toLex v.1)).min' (hV.image _))

theorem selectedPatchAnchor_mem (V : Finset HexVertex) (hV : V.Nonempty) :
    ∃ v ∈ V, v.1 = selectedPatchAnchor V hV := by
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp
    (Finset.min'_mem (V.image (fun v => toLex v.1)) (hV.image _))
  exact ⟨v,hv,congrArg ofLex he⟩

theorem selectedPatchAnchor_le (V : Finset HexVertex) (hV : V.Nonempty)
    (v : HexVertex) (hv : v ∈ V) :
    toLex (selectedPatchAnchor V hV) ≤ toLex v.1 :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)

/-- The prescribed anchor commutes with all lattice translations. -/
theorem selectedPatchAnchor_translate (V : Finset HexVertex) (hV : V.Nonempty)
    (a : HexCoord) :
    selectedPatchAnchor (V.image (translateHex a)) (hV.image _) = selectedPatchAnchor V hV + a := by
  let W := V.image (translateHex a)
  have hW : W.Nonempty := hV.image _
  obtain ⟨v,hv,he⟩ := selectedPatchAnchor_mem V hV
  obtain ⟨u,hu,he'⟩ := selectedPatchAnchor_mem W hW
  obtain ⟨u₀,hu₀,rfl⟩ := Finset.mem_image.mp hu
  have hl := selectedPatchAnchor_le V hV u₀ hu₀
  have hr := selectedPatchAnchor_le W hW (translateHex a v) (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
  rw [← he] at hl
  rw [← he'] at hr
  have hc : u₀.1 = v.1 := by
    apply (toLex : HexCoord ≃ Lex HexCoord).injective
    apply le_antisymm
    · simpa only [Prod.Lex.toLex_le_toLex, translateHex, Prod.fst_add, Prod.snd_add,
        add_lt_add_iff_right, add_left_inj, add_le_add_iff_right] using hr
    · exact hl
  change selectedPatchAnchor W hW = selectedPatchAnchor V hV + a
  rw [← he', ← he, translateHex, hc]

end TiltedIsing.Impl.RG
