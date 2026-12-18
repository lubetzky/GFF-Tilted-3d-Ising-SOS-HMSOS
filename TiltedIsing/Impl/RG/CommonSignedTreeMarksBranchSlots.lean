-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTags

import Mathlib.Algebra.BigOperators.Fin

/-! # Ordered branching addresses with one distinguished child

At an internal vertex above a mark, exactly one child supplies the
marked kernel. All the other children retain their ordinary activities
and their original slots.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- A branching address with exactly one marked child. The other slots
are ordered by the increasing injection that skips the marked slot. -/
abbrev SingleMarkBranchIx (I M : Type) :=
  (r : ℕ) × JetKernelOneStepColorDatum (r + 2) ×
    Fin (r + 2) × M × (Fin (r + 1) → I)

/-- The inserted child is at the marked slot. Each other child keeps
its slot and can repeat any of the ordinary addresses. -/
@[expose] def singleMarkChildren {I M J : Type} {n : ℕ}
    (ordinary : I → J) (marked : M → J) (slot : Fin (n + 1))
    (mark : M) (siblings : Fin n → I) : Fin (n + 1) → J :=
  Fin.insertNth slot (marked mark) (fun i => ordinary (siblings i))

theorem singleMarkChildren_prod {I M J : Type} {n : ℕ}
    (ordinary : I → J) (marked : M → J) (A : J → ENNReal)
    (slot : Fin (n + 1)) (mark : M) (siblings : Fin n → I) :
    (∏ i, A (singleMarkChildren ordinary marked slot mark siblings i)) =
      A (marked mark) * ∏ i, A (ordinary (siblings i)) := by
  rw [Fin.prod_univ_succAbove _ slot]
  simp only [singleMarkChildren, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- Sum an actual distinguished child slot with multiplicity. Only
the unmarked input must lie in the small-activity ball. The marked
activity enters linearly, even when the ordinary kernel at that slot is
zero. -/
theorem singleMarkBranchSeries_le_of_tuple_mass {I M J : Type}
    (ordinary : I → J) (marked : M → J) (A : J → ENNReal)
    (lam x m : ℝ) (hlam : 0 ≤ lam) (hx : 0 ≤ x) (hm : 0 ≤ m) (hsmall : lam * x ≤ 1)
    (hA : (∑' i, A (ordinary i)) ≤ ENNReal.ofReal x)
    (hM : (∑' u, A (marked u)) ≤ ENNReal.ofReal m)
    (F : SingleMarkBranchIx I M → ENNReal)
    (hF : ∀ r slot mark siblings,
      (∑' d, F ⟨r, d, slot, mark, siblings⟩) ≤
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
          lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) *
          ∏ i, A (singleMarkChildren ordinary marked slot mark siblings i)) :
    (∑' a, F a) ≤ ENNReal.ofReal (2 * lam * x * m) := by
  let C (r : ℕ) := ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
    lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹)
  rw [ENNReal.tsum_sigma']
  refine le_trans ?_ (sineBranch_taggedSeries_le lam x m hlam hx hm hsmall)
  apply ENNReal.tsum_le_tsum
  intro r
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm, ENNReal.tsum_prod']
  calc
    _ ≤ ∑' slot : Fin (r + 2), ∑' t : M × (Fin (r + 1) → I),
        C r * (A (marked t.1) * ∏ i, A (ordinary (t.2 i))) := by
      apply ENNReal.tsum_le_tsum
      intro slot
      apply ENNReal.tsum_le_tsum
      intro t
      simpa only [C, singleMarkChildren_prod] using hF r slot t.1 t.2
    _ = C r * (((r + 2 : ℕ) : ENNReal) *
        ((∑' u, A (marked u)) * (∑' i, A (ordinary i)) ^ (r + 1))) := by
      have hprod : (∑' g : Fin (r + 1) → I, ∏ i, A (ordinary (g i))) =
          (∑' i, A (ordinary i)) ^ (r + 1) := by
        rw [TiltedIsing.Impl.Tetris.ennreal_tsum_finPi_prod
          (r + 1) (fun _ => I) (fun _ i => A (ordinary i))]
        simp
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_prod', hprod,
        ENNReal.tsum_mul_right, tsum_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ac_rfl
    _ ≤ _ := mul_le_mul_right (mul_le_mul_right (mul_le_mul' hM (pow_le_pow_left' hA _)) _) _

end TiltedIsing.Impl.RG.Packet3
