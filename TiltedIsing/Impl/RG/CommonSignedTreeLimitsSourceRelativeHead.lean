-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceJointFiniteHead

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeGeometry
import Mathlib.Tactic

/-! # One finite relative head for all first-source pins -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private def translatePinnedSources (m : ℕ) (y : Pt) : Item5PinnedSources m 0 ≃ Item5PinnedSources m y where
  toFun e := ⟨fun k => item5SourceAt (anchor (e.val k) + y) (e.val k).2, by
    rw [item5SourceAt_anchor, e.property, zero_add]⟩
  invFun e := ⟨fun k => item5SourceAt (anchor (e.val k) - y) (e.val k).2, by
    rw [item5SourceAt_anchor, e.property, sub_self]⟩
  left_inv e := by
    apply Subtype.ext
    funext k
    change item5SourceAt (anchor (item5SourceAt (anchor (e.val k) + y) (e.val k).2) - y)
      (item5SourceAt (anchor (e.val k) + y) (e.val k).2).2 = e.val k
    rw [item5SourceAt_anchor, add_sub_cancel_right]
    exact item5SourceAt_reconstruct _
  right_inv e := by
    apply Subtype.ext
    funext k
    change item5SourceAt (anchor (item5SourceAt (anchor (e.val k) - y) (e.val k).2) + y)
      (item5SourceAt (anchor (e.val k) - y) (e.val k).2).2 = e.val k
    rw [item5SourceAt_anchor, sub_add_cancel]
    exact item5SourceAt_reconstruct _

/-- A relative source and field configuration determines exactly one
configuration at each first-source pin. The ordered labels are retained. -/
def sourceJointIndexTranslate (m : ℕ) (y : Pt) : SourceJointIndex m 0 ≃ SourceJointIndex m y :=
  Equiv.sigmaCongrRight fun n =>
    (translatePinnedSources m y).prodCongr
      ((Equiv.refl _).prodCongr (Equiv.piCongrRight fun _ : Fin n => Equiv.addRight y))

/-- The translated index preserves each ordered edge direction and
moves its anchor by the same lattice displacement. -/
theorem sourceJointIndexTranslate_source {m : ℕ} (y : Pt) (i : SourceJointIndex m 0)
    (k : Fin (m + 1)) :
    ((sourceJointIndexTranslate m y i).2.1.val k).2 = (i.2.1.val k).2 ∧
      anchor ((sourceJointIndexTranslate m y i).2.1.val k) = anchor (i.2.1.val k) + y := by
  rcases i with ⟨n, e, a, x⟩
  exact ⟨rfl, item5SourceAt_anchor _ _⟩

private theorem translate_joined_length {m : ℕ} (y : Pt) (s : ℝ) (i : SourceJointIndex m 0) :
    let k := sourceJointIndexTranslate m y i
    conditionalRGPositionTreeLength s (Fin.append k.2.2.2 (anchor ∘ k.2.1.val)) =
      conditionalRGPositionTreeLength s (Fin.append i.2.2.2 (anchor ∘ i.2.1.val)) := by
  rcases i with ⟨n, e, a, x⟩
  change conditionalRGPositionTreeLength s
      (Fin.append (fun q => x q + y) (fun q => anchor (item5SourceAt (anchor (e.val q) + y) (e.val q).2))) =
    conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e.val))
  have ht : Fin.append (fun q => x q + y) (fun q => anchor (e.val q) + y) =
      fun q => (Fin.append x (anchor ∘ e.val)) q + y := by
    funext q
    refine Fin.addCases (fun j => ?_) (fun j => ?_) q <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply]
  simp only [item5SourceAt_anchor, ht, item5_positionTreeLength_translate]

/-- The scalar coefficient weight is identical at the origin and at
the translated pin, since both the labels and joined length agree. -/
theorem sourceJointIndexTranslate_weight {m : ℕ} (y : Pt) (κ b s : ℝ)
    (i : SourceJointIndex m 0) :
    let k := sourceJointIndexTranslate m y i
    item5JointWeight κ b s k.2.2.1 (Fin.append k.2.2.2 (anchor ∘ k.2.1.val)) =
      item5JointWeight κ b s i.2.2.1 (Fin.append i.2.2.2 (anchor ∘ i.2.1.val)) := by
  have hl := translate_joined_length y s i
  rcases i with ⟨n, e, a, x⟩
  dsimp only at hl ⊢
  have ha : (sourceJointIndexTranslate m y ⟨n, e, a, x⟩).2.2.1 = a := rfl
  have hn : (sourceJointIndexTranslate m y ⟨n, e, a, x⟩).1 = n := rfl
  simp only [item5JointWeight, hl, ha, hn]
  rfl

/-- The same finite set of relative labels exhausts the degree and
joined-range head after translation to any first-source pin. -/
theorem sourceJointIndex_finite_head_map_translate (m : ℕ) (y : Pt)
    {s : ℝ} (hs : 0 < s) (N : ℕ) :
    (sourceJointIndex_finite_head m 0 hs N).toFinset.map
        (sourceJointIndexTranslate m y).toEmbedding =
      (sourceJointIndex_finite_head m y hs N).toFinset := by
  classical
  ext k
  obtain ⟨i, rfl⟩ := (sourceJointIndexTranslate m y).surjective k
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, translate_joined_length]
  rfl

end TiltedIsing.Impl.RG.Packet3
