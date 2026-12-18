-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentMixedArity
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedPretrim
import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorBranchPretrim
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchSlots
import Mathlib.Tactic

/-! # Joined mass of a distinguished child on the ordered mixed branches -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The contraction at a mixed branching address. Siblings before the
marked slot come from the printed family and siblings after it come
from the canonical family. -/
@[expose] noncomputable def preparedParentMixedBranchTerm {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {I J : Type}
    (canonical printed : I → JetKernel p) (mark : J → JetKernel p) (ζ : ℂ)
    (a : SingleMarkBranchIx I J) : JetKernel p :=
  let ⟨r, d, slot, u, siblings⟩ := a
  let K : Fin (r + 2) → JetKernel p := slot.insertNth (mark u)
    (fun j => if (slot.succAbove j).val < slot.val then printed (siblings j) else canonical (siblings j))
  ((JetKernel.oneStepColorContraction g (r + 2) d K).smul
    ((Nat.factorial (r + 2) : ℂ)⁻¹)).normalize ζ

/-- The mixed branch agrees with the signed telescope term when the
marked child is indexed by its original ordinary address. -/
theorem preparedParentMixedBranchTerm_eq_ordered {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {I : Type}
    (canonical printed mark : I → JetKernel p) (ζ : ℂ)
    (l r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (slot : Fin (r + 2))
    (a : Fin (r + 2) → I) :
    preparedParentMixedBranchTerm g canonical printed mark ζ ⟨r, d, slot, a slot, slot.removeNth a⟩ =
      preparedParentOrderedBranchTerm (jetKernelCanonicalIntegration (fun _ => g))
        l canonical printed mark ζ ⟨r, slot, d, a⟩ := by
  have hK : slot.insertNth (α := fun _ => JetKernel p) (mark (a slot)) (fun j =>
      if (slot.succAbove j).val < slot.val then printed (a (slot.succAbove j))
      else canonical (a (slot.succAbove j))) =
      (fun i => if i = slot then mark (a i)
        else preparedParentMixedChildren (fun k => canonical (a k)) (fun k => printed (a k)) slot.val i) := by
    funext i
    refine Fin.succAboveCases slot ?_ (fun j => ?_) i
    · simp only [Fin.insertNth_apply_same, ite_true]
    · simp only [Fin.insertNth_apply_succAbove, Fin.succAbove_ne, ite_false,
        preparedParentMixedChildren]
  simp only [preparedParentMixedBranchTerm, preparedParentOrderedBranchTerm,
    jetKernelCanonicalIntegration, Fin.removeNth, hK]

/-- The joined pre-trim estimate for an ordered mixed branch.
The ordinary and marked families can have different address types,
as happens after a mark has passed through its first parent. -/
theorem preparedParentMixedBranch_joinedPretrim_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ b s c₁ cΓ x m : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hκ : 0 ≤ κ) (hb : 0 < b) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    {I J : Type} (canonical printed : I → JetKernel p) (mark : J → JetKernel p)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (hSides : (∑' i, wickJoinedNormAt (canonical i) κ b s) +
      (∑' i, wickJoinedNormAt (printed i) κ b s) ≤ ENNReal.ofReal x)
    (hMark : (∑' i, wickJoinedNormAt (mark i) κ b s) ≤ ENNReal.ofReal m) :
    (∑' a, (wickJoinedReweight (preparedParentMixedBranchTerm g canonical printed mark ζ a)
      κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (2 * (c₁ / cΓ) * x * m) := by
  let N (K : JetKernel p) := wickJoinedNormAt K κ b s
  let A (i : I) := N (canonical i) + N (printed i)
  have hA : ∑' i, A i ≤ ENNReal.ofReal x := by
    simpa only [A, N, ENNReal.tsum_add] using hSides
  have hfinA i : A i < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hA.trans_lt ENNReal.ofReal_lt_top)
  have hfinM i : N (mark i) < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hMark.trans_lt ENNReal.ofReal_lt_top)
  let F (a : SingleMarkBranchIx I J) :=
    (wickJoinedReweight (preparedParentMixedBranchTerm g canonical printed mark ζ a) κ s).pretrimNorm κ b s
  let Am (a : I ⊕ J) : ENNReal := a.elim A (N ∘ mark)
  refine singleMarkBranchSeries_le_of_tuple_mass Sum.inl Sum.inr Am (c₁ / cΓ) x m
    (div_nonneg S.line_pos.le S.gram_pos.le) hx hm hsmall hA hMark F ?_
  intro r slot u siblings
  let K (i : Fin (r + 2)) := slot.insertNth (α := fun _ => JetKernel p) (mark u)
    (fun j => if (slot.succAbove j).val < slot.val then printed (siblings j) else canonical (siblings j)) i
  have hK (i : Fin (r + 2)) :
      N (K i) ≤ Am (singleMarkChildren Sum.inl Sum.inr slot u siblings i) := by
    refine Fin.succAboveCases slot ?_ (fun j => ?_) i
    · simp [K, singleMarkChildren, Am]
    · simp only [K, singleMarkChildren, Fin.insertNth_apply_succAbove, Am, Sum.elim_inl, A]
      split
      · exact le_add_of_nonneg_left bot_le
      · exact le_add_of_nonneg_right bot_le
  have hFinite (i : Fin (r + 2)) : N (K i) < ⊤ := by
    refine (hK i).trans_lt (Fin.succAboveCases slot ?_ (fun j => ?_) i)
    · simpa only [singleMarkChildren, Fin.insertNth_apply_same, Am, Sum.elim_inr, Function.comp_apply]
        using hfinM u
    · simpa only [singleMarkChildren, Fin.insertNth_apply_succAbove, Am, Sum.elim_inl] using hfinA (siblings j)
  have H := wickJoined_canonical_branching_pretrim_estimate_of_finite S hb hκ ζ
    (r := r + 1) (by omega) hζ hreserve K hFinite
  let C := ENNReal.ofReal
    (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * (c₁ / cΓ) ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹)
  calc
    _ ≤ C * ∏ i, N (K i) := by
      simpa only [C, F, preparedParentMixedBranchTerm, K, N,
        show r + 1 + 1 = r + 2 from rfl,
        show r + 2 - 1 = r + 1 by omega, one_div, inv_pow] using H
    _ ≤ _ := mul_le_mul_right (Finset.prod_le_prod (fun i _ => hK i)) C

end TiltedIsing.Impl.RG.Packet3
