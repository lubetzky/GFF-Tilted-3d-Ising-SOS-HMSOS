-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchEntropyNode
import Mathlib.Tactic

/-! # Disjoint fundamental-cell grid for patch selection

See the proof of Lemma 5.4 [`lem:fat-coverage`]; §5.3 [`sec:first-integration`]. The grid depends on its lattice
anchor. Retaining only complete squares constructs disjoint candidate
patches inside the actual support; coverage estimates remain separate.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- The `L × L` square at grid index `q`, based at lattice anchor `o`.
Both colors in every fundamental cell are retained (the proof of Lemma 5.4 [`lem:fat-coverage`]). -/
@[expose] def selectedPatchGridSquare (L : ℕ) (o q : HexCoord) : Finset HexVertex :=
  ((Finset.Ico (o.1 + (L : ℤ)*q.1) (o.1 + (L : ℤ)*(q.1+1))).product
    (Finset.Ico (o.2 + (L : ℤ)*q.2) (o.2 + (L : ℤ)*(q.2+1)))).product Finset.univ

theorem mem_selectedPatchGridSquare (L : ℕ) (o q : HexCoord) (v : HexVertex) :
    v ∈ selectedPatchGridSquare L o q ↔
      o.1 + (L : ℤ)*q.1 ≤ v.1.1 ∧ v.1.1 < o.1 + (L : ℤ)*(q.1+1) ∧
      o.2 + (L : ℤ)*q.2 ≤ v.1.2 ∧ v.1.2 < o.2 + (L : ℤ)*(q.2+1) := by
  simp [selectedPatchGridSquare, and_assoc]

private theorem grid_interval_unique {L a b x o : ℤ} (hL : 0 < L)
    (ha : o+L*a ≤ x) (ha' : x < o+L*(a+1))
    (hb : o+L*b ≤ x) (hb' : x < o+L*(b+1)) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have hh := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr h) hL.le
    nlinarith
  · have hh := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr h) hL.le
    nlinarith

/-- Grid squares have disjoint vertex supports, including both colors.
The proof uses half-open intervals, so shared geometric sides do not
duplicate lattice vertices. -/
theorem selectedPatchGridSquare_disjoint (L : ℕ) (hL : 0 < L)
    (o a b : HexCoord) (hab : a ≠ b) :
    Disjoint (selectedPatchGridSquare L o a) (selectedPatchGridSquare L o b) := by
  apply Finset.disjoint_left.mpr
  intro v hva hvb
  obtain ⟨ha,ha',ha2,ha2'⟩ := (mem_selectedPatchGridSquare L o a v).mp hva
  obtain ⟨hb,hb',hb2,hb2'⟩ := (mem_selectedPatchGridSquare L o b v).mp hvb
  have hLp : (0 : ℤ) < L := by exact_mod_cast hL
  exact hab (Prod.ext (grid_interval_unique hLp ha ha' hb hb')
    (grid_interval_unique hLp ha2 ha2' hb2 hb2'))

/-- Retained grid indices are taken from a finite list of candidates
and kept exactly when the whole fundamental-cell square lies in the
support. This never substitutes a coverage premise into the carrier. -/
@[expose] def selectedPatchRetainedGrid (L : ℕ) (o : HexCoord)
    (support : Finset HexVertex) (candidates : Finset HexCoord) : Finset HexCoord :=
  candidates.filter fun q => selectedPatchGridSquare L o q ⊆ support

theorem selectedPatchRetainedGrid_subset (L : ℕ) (o : HexCoord)
    (support : Finset HexVertex) (candidates : Finset HexCoord) :
    (selectedPatchRetainedGrid L o support candidates).biUnion
      (selectedPatchGridSquare L o) ⊆ support := by
  intro v hv
  obtain ⟨q,hq,hv⟩ := Finset.mem_biUnion.mp hv
  exact (Finset.mem_filter.mp hq).2 hv

/-- Translating both the anchor and a lattice vertex preserves its
grid index (§5.3 [`sec:first-integration`]). -/
theorem selectedPatchGridSquare_translate (L : ℕ) (o q t : HexCoord) (v : HexVertex) :
    translateHex t v ∈ selectedPatchGridSquare L (o+t) q ↔
      v ∈ selectedPatchGridSquare L o q := by
  rw [mem_selectedPatchGridSquare, mem_selectedPatchGridSquare]
  simp only [translateHex, Prod.fst_add, Prod.snd_add]
  constructor <;> rintro ⟨h1,h2,h3,h4⟩ <;> constructor
  all_goals omega

end TiltedIsing.Impl.RG
