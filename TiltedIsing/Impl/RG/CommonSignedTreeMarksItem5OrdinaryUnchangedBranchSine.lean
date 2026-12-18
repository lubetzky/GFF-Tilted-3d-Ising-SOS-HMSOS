-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedSineArity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchEstimate

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointSupport
import Mathlib.Tactic

/-! # Summing the unchanged ordinary sine branches on their original cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- Every nonzero unchanged ordinary row contains an ordinary endpoint.
The universal endpoint tag therefore recovers the unrestricted mass. -/
theorem ordinaryUnchangedWickMassAtArity_eq_universalTag {D : KernelChart}
    (X : Item5PrimitivePrefix D) (F : Item5Cutoff) (j r : ℕ) (hj : j ≠ 0)
    (hz : (X.history 0).2 = 0) (κ b τ : ℝ) :
    X.ordinaryUnchangedWickMassAtArity F j r κ b τ (fun _ => True) =
      X.ordinaryUnchangedWickMassAtArity F j r κ b τ
        (fun ts => ∃ u ∈ ts, u ∈ (Set.univ : Set (Option ℕ))) := by
  unfold ordinaryUnchangedWickMassAtArity
  dsimp only
  apply congrArg (fun A => Item5OrdinaryRow.mass A κ b (infraredScale D.shell j)
    (infraredScale D.shell (j + 1)))
  funext v
  apply Finset.sum_congr rfl
  intro π _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  refine Item5AddressFamily.cutoffMass_eq_universalTag_of_endpoint ?_ D τ
  exact item5_ordinary_unmarkedWick_hasEndpoint i.2 (fun u => X.history u.val) (X.source j)
    i.1.datum.mask _ _ _ (X.addressRemainder j) F
    (fun s hs => X.addressRemainder_ordinary_hasEndpoint hz j s hs F)
    (fun he => (hj he).elim) (fun _ he => (hj he).elim)

/-- The full series of unchanged branching arities at one positive sine
shell. The only descendant input is the ordinary predecessor mass, and
each required tag is charged at a single child, including at zero activity. -/
theorem ordinaryUnchangedWickMass_branch_sine_le_of_joined
    {D : KernelChart} (X : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ)
    (hD : D.loc = .sine) (tags : Set (Option ℕ)) {κ τ c₁ cΓ M b δ q xR qR : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 1 ≤ b) (hΓ : 0 < cΓ)
    (hδ : 0 ≤ δ) (hδ₀ : δ ≤ 1) (hq : 0 ≤ q) (hxR : 0 ≤ xR) (hqR : 0 ≤ qR) :
    let s := infraredScale D.shell (j + 1)
    let _H : Hist (j + 1) := fun i => X.history i.val
    let z := (X.history (j + 1)).2
    let c := (X.history (j + 1)).1
    let ζ := 1 + z
    let lam := c₁ / cΓ
    let C := D.item5OrdinaryBranchLocalConstant b M
    let x := xR + C * δ
    let q' := qR + C * q
    let tag (ts : List (Option ℕ)) := ∃ u ∈ ts, u ∈ tags
    let N (keep : List (Option ℕ) → Prop) :=
      Item5OrdinaryRow.mass (fun u => (X.addressRemainder (j + 1) u.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s
    ∀ (_S : SineBranchShellControl (X.paired (j + 1)) (κ + τ) s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) M),
    ζ ≠ 0 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
    ‖c‖ ≤ δ → ‖z‖ ≤ δ →
    (some (j + 1) ∈ tags → ‖c‖ ≤ q ∧ ‖z‖ ≤ q) →
    N (fun _ => True) ≤ ENNReal.ofReal xR → N tag ≤ ENNReal.ofReal qR →
    lam * x ≤ 1 →
    (∑' r, X.ordinaryUnchangedWickMassAtArity F (j + 1) (r + 1) κ b τ tag) ≤
      ENNReal.ofReal (2 * lam * x * q') := by
  intro s H z c ζ lam C x q' tag N S hζ hreserve hc hz htag hAll hTag hsmall
  let L := ∑ c ∈ Item5InputComponent.all, wickSineLabelActivity b s
    (fun _ l => Item5InputComponent.oldUnitLabelSlice D H κ S.radius c l)
  have hC : 0 ≤ C := D.item5OrdinaryBranchLocalConstant_nonneg b M
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hq' : 0 ≤ q' := by dsimp only [q']; positivity
  have hlam : 0 ≤ lam := div_nonneg ((pos_of_mul_pos_right S.shell.line_pos (norm_nonneg ζ)).le) hΓ.le
  have hL (e : ℝ) (he : e ≤ 1) (hce : ‖c‖ ≤ e) (hze : ‖z‖ ≤ e) :
      L ≤ ENNReal.ofReal (C * e) := by
    have hrad : S.radius ≤ max 1 M * s := S.radius_le.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) S.shell.scale_pos.le)
    refine (Item5InputComponent.oldUnitLabelSlice_activity_le_of_radius D H κ b
      S.radius (max 1 M) (zero_lt_one.trans_le hb) S.radius_nonneg (le_max_left ..) hrad).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change max 1 M * D.oldUnitWeightedLocalCost b c z ≤ C * e
    have hcost := sineLocalCost_le D b hb c z e he
      (fun w => (norm_le_pi_norm _ w).trans ((norm_fst_le c).trans hce))
      (fun w u => (norm_le_pi_norm _ u).trans ((norm_le_pi_norm _ w).trans
        ((norm_fst_le c.2).trans ((norm_snd_le c).trans hce))))
      ((norm_snd_le c.2).trans ((norm_snd_le c).trans hce)) hze
    simp only [C, KernelChart.item5OrdinaryBranchLocalConstant, hD,
      mul_assoc (max 1 M) (b ^ 4 * _)]
    exact mul_le_mul_of_nonneg_left hcost (zero_le_one.trans (le_max_left 1 M))
  have hLtag (ht : some (j + 1) ∈ tags) : L ≤ ENNReal.ofReal (C * q) := by
    refine (hL (min δ q) ((min_le_left ..).trans hδ₀)
      (le_min hc (htag ht).1) (le_min hz (htag ht).2)).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_right ..) hC)
  refine le_trans (ENNReal.tsum_le_tsum (fun r => ?_))
    (sineBranch_taggedSeries_le lam x q' hlam hx hq' hsmall)
  let I := Fin (r + 2)
  let keep (p i : I) (ts : List (Option ℕ)) := i = p → tag ts
  let B (p i : I) := N (keep p i) + if keep p i [some (j + 1)] then L else 0
  have hkeep (p i : I) : keep p i = if i = p then tag else fun _ => True := by
    funext ts
    by_cases hi : i = p <;> simp [keep, hi]
  have hfin (p i : I) : N (keep p i) < ⊤ := by
    rw [hkeep]
    split
    · exact hTag.trans_lt ENNReal.ofReal_lt_top
    · exact hAll.trans_lt ENNReal.ofReal_lt_top
  refine (X.ordinaryUnchangedWickMassAtArity_sine_le_of_regularMass F j r hD tags hκ hτ
    (zero_lt_one.trans_le hb) hΓ S hζ hreserve hfin).trans ?_
  apply mul_le_mul_right
  have hOther (p i : I) (hi : i ≠ p) : B p i ≤ ENNReal.ofReal x := by
    unfold B
    have hN : N (keep p i) = N (fun _ => True) := congrArg N ((hkeep p i).trans (ite_eq_right hi))
    have ht : keep p i [some (j + 1)] := fun h => (hi h).elim
    rw [hN, ite_eq_left ht, ENNReal.ofReal_add hxR (mul_nonneg hC hδ)]
    exact add_le_add hAll (hL δ hδ₀ hc hz)
  have hMarked (p : I) : B p p ≤ ENNReal.ofReal q' := by
    unfold B
    have hN : N (keep p p) = N tag := congrArg N ((hkeep p p).trans (ite_eq_left rfl))
    rw [hN, ENNReal.ofReal_add hqR (mul_nonneg hC hq)]
    apply add_le_add hTag
    split
    · rename_i h
      obtain ⟨u, hu, ht⟩ := h rfl
      exact hLtag (List.mem_singleton.mp hu ▸ ht)
    · exact bot_le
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
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
