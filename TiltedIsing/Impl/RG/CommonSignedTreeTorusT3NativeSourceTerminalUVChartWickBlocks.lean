-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Logic.Equiv.Fin.Basic

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Agreement on the black, white and emitted inclusions identifies the
whole permutation of the Wick word. -/
theorem physicalT3_wickBlockPerm_eq_of_slots
    {q n : ℕ} (e : Equiv.Perm (Fin (q + q + n)))
    (b w : Equiv.Perm (Fin q)) (p : Equiv.Perm (Fin n))
    (hb : ∀ i, e (Fin.castAdd n (Fin.castAdd q i)) = Fin.castAdd n (Fin.castAdd q (b i)))
    (hw : ∀ i, e (Fin.castAdd n (Fin.natAdd q i)) = Fin.castAdd n (Fin.natAdd q (w i)))
    (hp : ∀ i, e (Fin.natAdd (q + q) i) = Fin.natAdd (q + q) (p i)) :
    e = finSumFinEquiv.permCongr ((finSumFinEquiv.permCongr (b.sumCongr w)).sumCongr p) := by
  apply Equiv.ext
  intro j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective j
  rcases x with j | i
  · obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective j
    rcases x with i | i
    · simpa only [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left] using hb i
    · simpa only [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using hw i
  · simpa only [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
      Sum.map_inr, finSumFinEquiv_apply_right] using hp i

end TiltedIsing.Impl.RG.Packet3
