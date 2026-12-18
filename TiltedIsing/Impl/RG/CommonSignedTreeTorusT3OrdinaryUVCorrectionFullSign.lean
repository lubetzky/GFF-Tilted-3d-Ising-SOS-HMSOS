-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionFullAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedOrder
import Mathlib.Tactic

/-! # Fermionic signs on full correction trees -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

/-- The permutations of native contracted slots enter the Wick and
deletion signs together. After expressing the child words in the
original labels, only their concatenation sign and common pair
normalization remain. -/
theorem physicalT3_fullCorrection_sign_of_labels
    {r q d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+d))
    (e : Equiv.Perm (Fin (q+q+d))) (σ τ : Equiv.Perm (Fin q)) (π : Equiv.Perm (Fin d))
    (hB : ∀ i, e (Fin.castAdd d (Fin.castAdd q i)) = Fin.castAdd d (Fin.castAdd q (σ i)))
    (hW : ∀ i, e (Fin.castAdd d (Fin.natAdd q i)) = Fin.castAdd d (Fin.natAdd q (τ i)))
    (hE : ∀ i, e (Fin.natAdd (q+q) i) = Fin.natAdd (q+q) (π i))
    {m : ℕ} (hist : ContractionHistory q m)
    (hhist : contractionHistorySign hist = σ.sign * τ.sign) :
    (π.sign : ℂ) * a.wickSign * (contractionHistorySign hist : ℂ) =
      ((e * gaussianOccurrencePermutation _ a.partition).sign : ℂ) * pairNormalization q := by
  let t : Equiv.Perm (Fin (q+q)) := finSumFinEquiv.permCongr (σ.sumCongr τ)
  let l : Equiv.Perm (Fin (q+q+d)) := finSumFinEquiv.permCongr (t.sumCongr π)
  have he : e = l := by
    apply Equiv.ext
    intro j
    refine Fin.addCases (m := q+q) (n := d) ?_ ?_ j
    · intro k
      have hl : l (Fin.castAdd d k) = Fin.castAdd d (t k) := by
        change l ((@finSumFinEquiv (q+q) d) (Sum.inl k)) = _
        simp [l, Equiv.permCongr_apply] <;> rfl
      rw [hl]
      refine Fin.addCases (m := q) (n := q) ?_ ?_ k
      · intro i
        rw [hB]
        congr 1
        symm
        change t ((@finSumFinEquiv q q) (Sum.inl i)) = _
        simp [t, Equiv.permCongr_apply] <;> rfl
      · intro i
        rw [hW]
        congr 1
        symm
        change t ((@finSumFinEquiv q q) (Sum.inr i)) =
          (@finSumFinEquiv q q) (Sum.inr (τ i))
        simp only [t, Equiv.permCongr_apply, Equiv.symm_apply_apply,
          Equiv.sumCongr_apply, Sum.map_inr]
    · intro i
      rw [hE]
      change _ = l ((@finSumFinEquiv (q+q) d) (Sum.inr i))
      simp [l, Equiv.permCongr_apply] <;> rfl
  have heSign : e.sign = (σ.sign * τ.sign) * π.sign := by
    rw [he]
    simp [l, t, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  rw [GaussianOccurrenceFamily.wickSign, map_mul, heSign, hhist]
  simp only [Units.val_mul, Int.cast_mul]
  ring

end TiltedIsing.Impl.RG.Packet3
