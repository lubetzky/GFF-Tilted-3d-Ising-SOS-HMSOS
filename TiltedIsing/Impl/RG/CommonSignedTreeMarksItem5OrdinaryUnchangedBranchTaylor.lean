-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedTaylorColor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedBranchSine

import Mathlib.Tactic

/-! # Summing the unchanged ordinary Taylor branches on their original cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- Sum the complete Taylor rows of all branching arities. An endpoint
tag restricts one original child. Its mass is linear in the tagged input. -/
theorem ordinaryUnchangedWickMass_branch_taylor_le_of_joined
    {D : KernelChart} (X : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ)
    (hD : D.loc = .taylor) (tags : Set (Option ℕ)) {κ τ c₁ cΓ b δ q xR qR : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 1 ≤ b) (hΓ : 0 < cΓ)
    (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hxR : 0 ≤ xR) (hqR : 0 ≤ qR) :
    let s := infraredScale D.shell (j + 1)
    let H : Hist (j + 1) := fun i => X.history i.val
    let ζ := 1 + KernelChart.z H
    let lam := c₁ / cΓ
    let C := 6 * b ^ 2 + 5 * b ^ 4
    let x := xR + C * δ
    let q' := qR + C * q
    let tag (ts : List (Option ℕ)) := ∃ u ∈ ts, u ∈ tags
    let N (keep : List (Option ℕ) → Prop) :=
      Item5OrdinaryRow.mass (fun u => (X.addressRemainder (j + 1) u.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s
    JetKernelTreeShellControl (X.paired (j + 1)) ((κ + τ) * Real.sqrt (Real.sqrt 2))
      s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) →
    ζ ≠ 0 → ‖ζ‖ ≤ 2 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
    ‖(X.history (j + 1)).1‖ ≤ δ → (some (j + 1) ∈ tags → ‖(X.history (j + 1)).1‖ ≤ q) →
    N (fun _ => True) ≤ ENNReal.ofReal xR → N tag ≤ ENNReal.ofReal qR →
    lam * x ≤ 1 →
    (∑' r, X.ordinaryUnchangedWickMassAtArity F (j + 1) (r + 1) κ b τ tag) ≤
      ENNReal.ofReal (2 * lam * x * q') := by
  intro s H ζ lam C x q' tag N S hζ hζ₂ hreserve hc htag hAll hTag hsmall
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hq' : 0 ≤ q' := by dsimp only [q']; positivity
  have hlam : 0 ≤ lam := div_nonneg ((pos_of_mul_pos_right S.line_pos (norm_nonneg ζ)).le) hΓ.le
  have hL (e : ℝ) (he : ‖(X.history (j + 1)).1‖ ≤ e) :
      wickJoinedNormAt (D.item5TaylorOldLocal H) κ b s ≤ ENNReal.ofReal (C * e) :=
    (D.item5TaylorOldLocal_joined_le hD H κ b hζ₂).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he hC))
  refine le_trans (ENNReal.tsum_le_tsum (fun r => ?_))
    (sineBranch_taggedSeries_le lam x q' hlam hx hq' hsmall)
  let I := Fin (r + 2)
  let sibling (i : I) : I := if i = 0 then ⟨1, by omega⟩ else 0
  have hsibling (i : I) : i ≠ sibling i := by
    by_cases hi : i = 0
    · intro he
      have hval := congrArg Fin.val he
      simp [sibling, hi] at hval
    · exact fun he => hi (he.trans (ite_eq_right hi))
  let keep (p i : I) (ts : List (Option ℕ)) := i = p → tag ts
  let A (p i : I) (v : Item5OrdinaryRow) :=
    X.inheritedTaylorChild X (j + 1) F τ (keep p i) (sibling i) i (v.1 + 1) v.2.1 v.2.2.val
  let B (p i : I) := Item5OrdinaryRow.mass (A p i) κ b s s
  have hkeep (p i : I) : keep p i = if i = p then tag else fun _ => True := by
    funext ts
    by_cases hi : i = p <;> simp [keep, hi]
  have hB (p i : I) : B p i =
      N (keep p i) + if keep p i [some (j + 1)] then wickJoinedNormAt (D.item5TaylorOldLocal H) κ b s
        else 0 := by
    have he := X.inheritedTaylorChild_mass X (j + 1) F κ b τ (keep p i) (sibling i) i
    dsimp only at he
    have hR : X.inheritedOrdinaryRegularRows X (j + 1) F τ (keep p i) (sibling i) i =
        fun u => (X.addressRemainder (j + 1) u.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ (keep p i)) := by
      funext v
      simp only [inheritedOrdinaryRegularRows, hsibling, ite_false, ite_self]
    have hHist : (fun u : Fin (j + 2) => (if i < sibling i then X else X).history u.val) = H := by
      funext u
      simp only [ite_self, H]
    rw [hR] at he
    by_cases ht : keep p i [some (j + 1)]
    · rw [ite_eq_left ⟨hsibling i, ht⟩, hHist] at he
      rw [ite_eq_left ht]
      exact he
    · have ht' : ¬ (i ≠ sibling i ∧ keep p i [some (j + 1)]) := fun h => ht h.2
      rw [ite_eq_right ht'] at he
      rw [ite_eq_right ht]
      exact he
  have hOther (p i : I) (hi : i ≠ p) : B p i ≤ ENNReal.ofReal x := by
    rw [hB]
    have hN : N (keep p i) = N (fun _ => True) := congrArg N ((hkeep p i).trans (ite_eq_right hi))
    have ht : keep p i [some (j + 1)] := fun h => (hi h).elim
    rw [hN, ite_eq_left ht, ENNReal.ofReal_add hxR (mul_nonneg hC hδ)]
    exact add_le_add hAll (hL δ hc)
  have hMarked (p : I) : B p p ≤ ENNReal.ofReal q' := by
    rw [hB]
    have hN : N (keep p p) = N tag := congrArg N ((hkeep p p).trans (ite_eq_left rfl))
    rw [hN, ENNReal.ofReal_add hqR (mul_nonneg hC hq)]
    apply add_le_add hTag
    split
    · rename_i h
      obtain ⟨u, hu, ht⟩ := h rfl
      exact hL q (htag (List.mem_singleton.mp hu ▸ ht))
    · exact bot_le
  have hfin (p i : I) : B p i < ⊤ := by
    by_cases hi : i = p
    · subst i
      exact (hMarked p).trans_lt ENNReal.ofReal_lt_top
    · exact (hOther p i hi).trans_lt ENNReal.ofReal_lt_top
  let L p i := X.inheritedTaylorLabelSlice X (j + 1) F κ τ (keep p i) (sibling i) i
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let θ := Real.sqrt cΓ / b
  let W (d : JetKernelOneStepColorDatum (r + 2)) (p : I) :=
    ENNReal.ofReal (sineBranchWeight d a θ lam *
      ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        sineBranchDegreeWeight b s (d.degree i + 2) * L p i (d.degree i + 2) l else 0)
  have hcanon : X.ordinaryUnchangedWickMassAtArity F (j + 1) (r + 1) κ b τ tag ≤
      ∑' d, ∑ p : I, W d p := by
    have hplace := X.ordinaryUnchangedWickMassAtArity_le_completePlacement F (j + 1) r κ b τ tag
    dsimp only at hplace
    have hsel : Item5CenteredState.selection D (j + 1) [] = {.regular} := by
      simp [Item5CenteredState.selection, hD]
    rw [hsel] at hplace
    refine hplace.trans ?_
    apply ENNReal.tsum_le_tsum
    intro d
    have hpi : Finset.univ.pi (fun _ : I => ({.regular} : Finset Item5InputComponent)) =
        {fun _ _ => Item5InputComponent.regular} := by
      ext f
      simp only [Finset.mem_pi, Finset.mem_singleton]
      exact ⟨fun hf => funext fun i => funext fun hi => hf i hi, fun he i hi => congrFun (congrFun he i) hi⟩
    rw [hpi]
    simp only [Finset.sum_singleton]
    exact item5_ordinaryUnchangedTaylorBranch_tagged_color_le_of_mass X hD d sibling hsibling
      F tags hκ hτ (zero_lt_one.trans_le hb) hΓ S hζ hfin
  let E₀ := ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) *
    ((2 : ℝ) ^ (r + 2))⁻¹)
  have hA (p i : I) : wickSineLabelActivity b s (L p i) = B p i :=
    Item5OrdinaryRow.regularActivitySlice_mass (A p i) (zero_lt_one.trans_le hb) S.scale_pos (hfin p i)
  refine hcanon.trans (le_trans (show _ ≤ E₀ * ∑ p, ∏ i, B p i from ?_) ?_)
  · rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    have h := sineBranch_count_le_of_labelActivities (r := r + 2) (by omega) a θ lam b s
      (by unfold a; positivity) (by unfold θ; positivity) hlam (zero_lt_one.trans_le hb)
      S.scale_pos hreserve (L p)
      (fun i => item5_inheritedTaylorLabelSlice_nonneg X X (j + 1) F κ τ (keep p i) (sibling i) i)
      (fun i => (hA p i).symm ▸ hfin p i)
    simpa only [W, E₀, hA, show r + 2 - 1 = r + 1 by omega, one_div, inv_pow] using h
  · apply mul_le_mul_right
    calc
      (∑ p : I, ∏ i, B p i) ≤ ∑ _p : I, ENNReal.ofReal q' * ENNReal.ofReal x ^ (r + 1) := by
        apply Finset.sum_le_sum
        intro p _
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
        refine mul_le_mul' (hMarked p) ?_
        calc
          _ ≤ ∏ _i ∈ Finset.univ.erase p, ENNReal.ofReal x :=
            Finset.prod_le_prod (fun i hi => hOther p i (Finset.ne_of_mem_erase hi))
          _ = _ := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ p),
              Finset.card_univ, Fintype.card_fin]
            rfl
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
