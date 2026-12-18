-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5JointCover

import Mathlib.Tactic

/-! # The spatial cover and source order of the literal allocated child -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The joint spatial cover used for a Wick child is exactly the
cover of its canonical field word and its allocated ordered source
subword. Source occurrences can repeat even when their sites coincide. -/
theorem item5_childSites_eq_subword {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (s : ℝ) (x : Fin (q + q + n) → Pt) (e : SourceWord)
    (owner : Fin e.length → Fin (r + 1)) (i : Fin (r + 1)) :
    item5ChildSites a s x (anchor ∘ e.get) owner i =
      wickSpatialSites s (Fin.append (fun k => x ((a.words i).get k))
        (anchor ∘ (subword e owner i).get)) := by
  classical
  let E := item5SubwordSlotEquiv e owner i
  apply Finset.ext
  intro z
  simp only [item5ChildSites, wickSpatialSites, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro (⟨k, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨Fin.castAdd _ k, by rw [Fin.append_left]⟩
    · let v := E.symm ⟨j, hj⟩
      refine ⟨Fin.natAdd _ v, ?_⟩
      rw [Fin.append_right, Function.comp_apply, item5_get_subwordSlotEquiv]
      change s • rgIntegerDisplacement (anchor (e.get (E v).val)) = _
      rw [Equiv.apply_symm_apply]
  · rintro ⟨j, rfl⟩
    cases j using Fin.addCases with
    | left k => exact Or.inl ⟨k, by rw [Fin.append_left]⟩
    | right k =>
      refine Or.inr ⟨(E k).val, (E k).property, ?_⟩
      rw [Fin.append_right, Function.comp_apply, item5_get_subwordSlotEquiv]

/-- The source orders on all descendants of a Wick allocation add
to the original order. This is an occurrence count and so does not
collapse equal physical source labels. -/
theorem item5_sum_subword_length {r : ℕ} (e : SourceWord)
    (owner : Fin e.length → Fin r) :
    (∑ i, (subword e owner i).length) = e.length := by
  classical
  have h (i : Fin r) :
      (subword e owner i).length = Fintype.card {j : Fin e.length // owner j = i} := by
    rw [← Fintype.card_congr (item5SubwordSlotEquiv e owner i), Fintype.card_fin]
  simp_rw [h]
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv owner), Fintype.card_fin]

/-- At the same upper scale for all children, multiplying the
source-growth factors gives one factor per source slot of the parent. -/
theorem item5_prod_sourceGrowth_subword {r : ℕ} (e : SourceWord)
    (owner : Fin e.length → Fin r) (C η : ℝ) (j : ℕ) :
    (∏ i, (C * (2 : ℝ) ^ (η * (j : ℝ))) ^ (subword e owner i).length) =
      (C * (2 : ℝ) ^ (η * (j : ℝ))) ^ e.length := by
  rw [Finset.prod_pow_eq_pow_sum, item5_sum_subword_length]

end TiltedIsing.Impl.RG.Packet3
