-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAllocatedTransfer

/-! # Ordered source owners of a Route B occurrence -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The ordered source slots of a generating occurrence are determined
by its owner map. The dependent casts preserve each within-owner
ordinal even when evaluated source edges coincide. -/
theorem packet9RouteB_sourceSlots_eq_groupedAllocation
    {m r : ℕ} (src : Fin r → ℕ) (keep : Fin m ≃ Σ i, Fin (src i))
    (hKeep : ∀ i, StrictMono (fun k => keep.symm ⟨i,k⟩)) :
    let owner (l : Fin m) := (keep l).1
    ∃ h : ∀ i, src i = finiteWindowAllocationDegree owner i,
      keep.trans (Equiv.sigmaCongrRight fun i => finCongr (h i)) = finiteWindowAllocationSlots owner := by
  intro owner
  let P (i : Fin r) : Fin (src i) ≃ {l : Fin m // owner l = i} :=
    Equiv.ofBijective (fun k => ⟨keep.symm ⟨i,k⟩, by simp [owner]⟩) (by
      constructor
      · intro a b hab
        exact eq_of_heq (Sigma.mk.inj_iff.mp (keep.symm.injective (congrArg Subtype.val hab))).2
      · intro l
        rcases he : keep l.val with ⟨i',k⟩
        have hi : i' = i := by simpa only [owner, he] using l.property
        subst i'
        exact ⟨k, Subtype.ext (keep.symm_apply_eq.mpr he.symm)⟩)
  let Q (i : Fin r) := Fintype.orderIsoFinOfCardEq {l : Fin m // owner l = i} rfl
  have h (i : Fin r) : src i = finiteWindowAllocationDegree owner i := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (P i)
  have hEq (i : Fin r) (k : Fin (src i)) :
      keep.symm ⟨i,k⟩ = (Q i (Fin.cast (h i) k)).val := by
    let H (l : Fin (src i)) := Fin.cast (h i).symm ((Q i).symm (P i l))
    have hH : StrictMono H := by
      intro a b hab
      apply (Fin.cast_lt_cast (h i).symm).mpr
      apply (Q i).symm.strictMono
      exact hKeep i hab
    have he := congrArg (fun l => (Q i (Fin.cast (h i) l)).val) (hH.apply_eq (x := k))
    change (P i k).val = _
    simpa only [H, Fin.cast_cast, Fin.cast_eq_self, OrderIso.apply_symm_apply] using he
  refine ⟨h, Equiv.ext fun l => ?_⟩
  apply (finiteWindowAllocationSlots owner).symm.injective
  obtain ⟨⟨i,k⟩,rfl⟩ := keep.symm.surjective l
  rw [Equiv.symm_apply_apply, Equiv.trans_apply, keep.apply_symm_apply]
  exact (hEq i k).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
