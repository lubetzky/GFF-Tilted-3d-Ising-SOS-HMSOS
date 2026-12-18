-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic

/-! # Full cyclic contours in the periodic plaquette expansion

The vertices are the parallel bonds of one periodic row. The edge indexed by
`i` is the adjacent pair of bonds at `i` and `i + 1` in (2.46). A selected
edge set contributes to the full contour precisely when it connects the row. -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

/-- The graph on the bonds of one row induced by the chosen adjacent pairs. -/
def selectedCycle (L : ℕ) [NeZero L] (S : Finset (ZMod L)) : SimpleGraph (ZMod L) :=
  SimpleGraph.fromEdgeSet ↑(S.image fun i => s(i, i + 1))

private theorem selectedCycle_mono {L : ℕ} [NeZero L] {S T : Finset (ZMod L)}
    (h : S ⊆ T) : selectedCycle L S ≤ selectedCycle L T :=
  SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr (Finset.image_mono _ h))

private theorem selectedCycle_connected_erase {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (i : ZMod L) : (selectedCycle L (Finset.univ.erase i)).Connected := by
  classical
  let f : Fin L → ZMod L := fun u => i + 1 + (u.val : ZMod L)
  have hf : Function.Injective f := by
    intro u v huv
    dsimp only [f] at huv
    have h := congrArg ZMod.val (add_left_cancel huv)
    rw [ZMod.val_natCast_of_lt u.isLt, ZMod.val_natCast_of_lt v.isLt] at h
    exact Fin.ext h
  have hmap : ∀ u v : Fin L, u.val + 1 = v.val →
      (selectedCycle L (Finset.univ.erase i)).Adj (f u) (f v) := by
    intro u v huv
    have hs : f u + 1 = f v := by
      dsimp only [f]
      rw [← huv, Nat.cast_add, Nat.cast_one, add_assoc]
    have he : f u ≠ i := by
      intro hi
      have hz : ((u.val + 1 : ℕ) : ZMod L) = 0 := by
        dsimp only [f] at hi
        push_cast
        calc
          (u.val : ZMod L) + 1 = (i + 1 + (u.val : ZMod L)) - i := by ring
          _ = 0 := by rw [hi, sub_self]
      have hh := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt (show u.val + 1 < L by omega), ZMod.val_zero] at hh
      omega
    refine (SimpleGraph.fromEdgeSet_adj _).mpr ⟨?_, fun h => by
      have := congrArg Fin.val (hf h)
      omega⟩
    exact Finset.mem_image.mpr ⟨f u, Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩,
      by rw [hs]⟩
  let hom : SimpleGraph.pathGraph L →g selectedCycle L (Finset.univ.erase i) :=
    ⟨f, fun {u v} huv => by
      rcases SimpleGraph.pathGraph_adj.mp huv with h | h
      · exact hmap u v h
      · exact (hmap v u h).symm⟩
  have hs : Function.Surjective f := by
    intro x
    let y := x - (i + 1)
    refine ⟨⟨y.val, ZMod.val_lt y⟩, ?_⟩
    change i + 1 + (y.val : ZMod L) = x
    rw [ZMod.natCast_zmod_val]
    dsimp only [y]
    abel
  have hp : (SimpleGraph.pathGraph L).Connected := by
    cases L with
    | zero => omega
    | succ L => exact SimpleGraph.connected_pathGraph_add_one L
  exact hp.map hom hs

/-- A full row is connected exactly when at most one adjacency is omitted. -/
theorem selectedCycle_connected_iff {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (S : Finset (ZMod L)) : (selectedCycle L S).Connected ↔ L - 1 ≤ S.card := by
  classical
  constructor
  · intro h
    have hc := h.card_vert_le_card_edgeSet_add_one
    have he : Nat.card (selectedCycle L S).edgeSet ≤ S.card := by
      have hi : (selectedCycle L S).edgeSet ⊆
          (↑(S.image fun i => s(i, i + 1)) : Set (Sym2 (ZMod L))) := by
        rw [selectedCycle, SimpleGraph.edgeSet_fromEdgeSet]
        exact Set.sdiff_subset
      exact (Nat.card_le_card_of_injective (Set.inclusion hi)
        (Set.inclusion_injective hi)).trans (by simpa using Finset.card_image_le)
    rw [Nat.card_eq_fintype_card, ZMod.card] at hc
    omega
  · intro h
    by_cases hS : S = Finset.univ
    · subst S
      exact (selectedCycle_connected_erase hL 0).mono
        (selectedCycle_mono (Finset.subset_univ _))
    · obtain ⟨i, -, hle⟩ := Finset.ssubset_iff_exists_subset_erase.mp
        (show S ⊂ Finset.univ from Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, hS⟩)
      have hc : (Finset.univ.erase i : Finset (ZMod L)).card ≤ S.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, ZMod.card]
        exact h
      rw [Finset.eq_of_subset_of_card_le hle hc]
      exact selectedCycle_connected_erase hL i

/-- The coefficient of a full row in (2.47), summing all connected selections
of the factors `α 1_b 1_b'` from (2.46). -/
noncomputable def fullCycleActivity (L : ℕ) [NeZero L] (α : ℂ) : ℂ := by
  classical
  exact ∑ S : Finset (ZMod L), if (selectedCycle L S).Connected then α ^ S.card else 0

/-- The (L) spanning paths and the whole cycle are exactly the contributing
selections. The activity printed in (2.48) counts an open path. -/
theorem fullCycleActivity_eq {L : ℕ} [NeZero L] (hL : 3 ≤ L) (α : ℂ) :
    fullCycleActivity L α = (L : ℂ) * α ^ (L - 1) + α ^ L := by
  classical
  simp only [fullCycleActivity, selectedCycle_connected_iff hL]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.univ.filter (fun S : Finset (ZMod L) => L - 1 ≤ S.card)) =
      Finset.univ.powersetCard (L - 1) ∪ {Finset.univ} := by
    ext S
    have hcard : S.card ≤ L := by simpa using Finset.card_le_univ S
    have hfull : S.card = L ↔ S = Finset.univ := by
      simpa only [ZMod.card] using (Finset.card_eq_iff_eq_univ S :
        S.card = Fintype.card (ZMod L) ↔ S = Finset.univ)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_powersetCard, Finset.subset_univ, Finset.mem_singleton, ← hfull]
    omega
  rw [hfilter, Finset.sum_union, Finset.sum_singleton]
  · have hterm : ∀ S ∈ (Finset.univ.powersetCard (L - 1) : Finset (Finset (ZMod L))),
        α ^ S.card = α ^ (L - 1) := fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hterm]
    have hchoose : L.choose (L - 1) = L := by
      rw [Nat.choose_symm (show 1 ≤ L by omega), Nat.choose_one_right]
    simp [Finset.card_powersetCard, ZMod.card, hchoose]
  · simp [Finset.disjoint_singleton_right, Finset.mem_powersetCard, ZMod.card,
      show L ≠ L - 1 by omega]

end TiltedIsing.Impl.Reference.GMT17Native
