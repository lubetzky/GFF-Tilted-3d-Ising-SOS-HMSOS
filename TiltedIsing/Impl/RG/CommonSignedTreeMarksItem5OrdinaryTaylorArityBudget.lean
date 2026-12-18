-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTaylorColorMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySineArityCount

import Mathlib.Tactic

/-! # The tagged inherited Taylor arity count from joined predecessors -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The actual Taylor arity bound uses the earlier ordinary restrictions
and the current primitive local coefficients. A distinct tagged sibling
pays its own endpoint activity, including when that activity is zero. -/
theorem ordinaryWickMarkMassAtArity_taylor_le_of_joined
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j r : ℕ)
    (hD : D.loc = .taylor) (hh : X.history (j + 1) = Y.history (j + 1))
    (hg : X.paired (j + 1) = Y.paired (j + 1)) (tags : Set (Option ℕ))
    {κ τ c₁ cΓ b δ q xR qR m E : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 1 ≤ b) (hΓ : 0 < cΓ)
    (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hxR : 0 ≤ xR) (hqR : 0 ≤ qR) :
    let s := infraredScale D.shell (j + 1)
    let H : Hist (j + 1) := fun u => X.history u.val
    let ζ := 1 + KernelChart.z H
    let c := (X.history (j + 1)).1
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let θ := Real.sqrt cΓ / b
    let lam := c₁ / cΓ
    let all := fun _ : List (Option ℕ) => True
    let tag := fun ts : List (Option ℕ) => ∃ u ∈ ts, u ∈ tags
    let N (P : Item5RemainderSlot → Item5AddressFamily) (keep : List (Option ℕ) → Prop) :=
      Item5OrdinaryRow.mass (fun u => (P u.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s
    JetKernelTreeShellControl (X.paired (j + 1)) ((κ + τ) * Real.sqrt (Real.sqrt 2))
      s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) →
    ζ ≠ 0 → ‖ζ‖ ≤ 2 → a + 4 * θ ≤ 1 →
    ‖c‖ ≤ δ →
    (some (j + 1) ∈ tags → ‖c‖ ≤ q) →
    (∀ P : Item5PrimitivePrefix D, P = X ∨ P = Y →
      N (P.addressRemainder (j + 1)) all ≤ ENNReal.ofReal xR ∧
      N (P.addressRemainder (j + 1)) tag ≤ ENNReal.ofReal qR) →
    N (X.addressRemainderChange Y (j + 1)) all ≤ ENNReal.ofReal m →
    N (X.addressRemainderChange Y (j + 1)) tag ≤ ENNReal.ofReal E →
    let C := 6 * b ^ 2 + 5 * b ^ 4
    let x := xR + C * δ
    let q' := qR + C * q
    X.ordinaryWickMarkMassAtArity Y F (j + 1) r κ b τ tag ≤
      ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) *
        ((2 : ℝ) ^ (r + 2))⁻¹) *
        (((r + 2 : ℕ) : ENNReal) * (ENNReal.ofReal E * ENNReal.ofReal x ^ (r + 1)) +
          ((r + 2 : ℕ) : ENNReal) * ((r + 1 : ℕ) : ENNReal) *
            (ENNReal.ofReal m * ENNReal.ofReal q' * ENNReal.ofReal x ^ r)) := by
  intro s H ζ c a θ lam all tag N S hζ hζ₂ hreserve hc htag hOr hMark hBoth C x q'
  let I := Fin (r + 2)
  let keep (p i : I) (ts : List (Option ℕ)) := i = p → tag ts
  let R (k p i : I) := X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep p i) k i
  let G (k i : I) : Hist (j + 1) := fun u => (if i < k then Y else X).history u.val
  let A (k p i : I) (v : Item5OrdinaryRow) :=
    X.inheritedTaylorChild Y (j + 1) F τ (keep p i) k i (v.1 + 1) v.2.1 v.2.2.val
  let B (k p i : I) := Item5OrdinaryRow.mass (A k p i) κ b s s
  have hkeep (p i : I) : keep p i = if i = p then tag else all := by
    funext ts
    by_cases hi : i = p <;> simp [keep, hi, all]
  have hR (k p i : I) :
      Item5OrdinaryRow.mass (R k p i) κ b s s ≤
        ENNReal.ofReal (if i = k then if i = p then E else m
          else if i = p then qR else xR) := by
    let P := if i < k then Y else X
    have hP : P = X ∨ P = Y := by by_cases hi : i < k <;> simp [P, hi]
    change N (if i = k then X.addressRemainderChange Y (j + 1) else P.addressRemainder (j + 1))
      (keep p i) ≤ _
    rw [hkeep]
    by_cases hik : i = k
    · by_cases hip : i = p
      · simpa only [ite_eq_left hik, ite_eq_left hip] using hBoth
      · simpa only [ite_eq_left hik, ite_eq_right hip] using hMark
    · by_cases hip : i = p
      · simpa only [ite_eq_right hik, ite_eq_left hip] using (hOr P hP).2
      · simpa only [ite_eq_right hik, ite_eq_right hip] using (hOr P hP).1
  have hLoc (k i : I) (e : ℝ) (hce : ‖c‖ ≤ e) :
      wickJoinedNormAt (D.item5TaylorOldLocal (G k i)) κ b s ≤ ENNReal.ofReal (C * e) := by
    have hH : G k i (Fin.last (j + 1)) = X.history (j + 1) := by
      by_cases hi : i < k <;> simp [G, hi, hh]
    have hζG : 1 + KernelChart.z (G k i) = ζ := congrArg (fun v => 1 + v.2) hH
    refine (D.item5TaylorOldLocal_joined_le hD (G k i) κ b (hζG.symm ▸ hζ₂)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [hH]
    exact mul_le_mul_of_nonneg_left hce (by positivity)
  have hB (k p i : I) : B k p i = Item5OrdinaryRow.mass (R k p i) κ b s s +
      if i ≠ k ∧ keep p i [some (j + 1)] then
        wickJoinedNormAt (D.item5TaylorOldLocal (G k i)) κ b s
      else 0 := by
    have hm := X.inheritedTaylorChild_mass Y (j + 1) F κ b τ (keep p i) k i
    dsimp only at hm
    by_cases hp : i ≠ k ∧ keep p i [some (j + 1)]
    · rw [ite_eq_left hp] at hm ⊢
      simpa only [B, A, R, G, s] using hm
    · rw [ite_eq_right hp] at hm ⊢
      simpa only [B, A, R, G, s] using hm
  have hfin (k p i : I) : B k p i < ⊤ := by
    rw [hB]
    refine ENNReal.add_lt_top.mpr ⟨(hR k p i).trans_lt ENNReal.ofReal_lt_top, ?_⟩
    split
    · exact (hLoc k i δ hc).trans_lt ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  have hProducts :
      (∑ k, ∑ p, ∏ i, B k p i) ≤ ((r + 2 : ℕ) : ENNReal) *
        (ENNReal.ofReal E * ENNReal.ofReal x ^ (r + 1)) +
        ((r + 2 : ℕ) : ENNReal) * ((r + 1 : ℕ) : ENNReal) *
          (ENNReal.ofReal m * ENNReal.ofReal q' * ENNReal.ofReal x ^ r) := by
    apply ordinaryTaggedChildProducts_le r B
    · intro k
      rw [hB, ite_eq_right (fun h => h.1 rfl), add_zero]
      simpa using hR k k k
    · intro k p hp
      rw [hB, ite_eq_right (fun h => h.1 rfl), add_zero]
      simpa only [ite_eq_left rfl, ite_true, ite_eq_right (Ne.symm hp)] using hR k p k
    · intro k p hp
      rw [hB]
      have hreg : Item5OrdinaryRow.mass (R k p p) κ b s s ≤ ENNReal.ofReal qR := by
        simpa only [ite_eq_right hp, ite_eq_left rfl, ite_true] using hR k p p
      have hloc : (if p ≠ k ∧ keep p p [some (j + 1)] then
          wickJoinedNormAt (D.item5TaylorOldLocal (G k p)) κ b s else 0) ≤
          ENNReal.ofReal (C * q) := by
        split
        · rename_i h
          obtain ⟨u, hu, ht⟩ := h.2 rfl
          exact hLoc k p q (htag (List.mem_singleton.mp hu ▸ ht))
        · exact bot_le
      change _ ≤ ENNReal.ofReal (qR + C * q)
      rw [ENNReal.ofReal_add hqR (by positivity)]
      exact add_le_add hreg hloc
    · intro k p i hik hip
      rw [hB]
      have hreg : Item5OrdinaryRow.mass (R k p i) κ b s s ≤ ENNReal.ofReal xR := by
        simpa only [ite_eq_right hik, ite_eq_right hip] using hR k p i
      change _ ≤ ENNReal.ofReal (xR + C * δ)
      rw [ite_eq_left ⟨hik, fun he => (hip he).elim⟩, ENNReal.ofReal_add hxR (by positivity)]
      exact add_le_add hreg (hLoc k i δ hc)
  let L k p i := X.inheritedTaylorLabelSlice Y (j + 1) F κ τ (keep p i) k i
  let W (d : JetKernelOneStepColorDatum (r + 2)) (k p : I) :=
    ENNReal.ofReal (sineBranchWeight d a θ lam *
      ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        sineBranchDegreeWeight b s (d.degree i + 2) * L k p i (d.degree i + 2) l else 0)
  have hcanon : X.ordinaryWickMarkMassAtArity Y F (j + 1) r κ b τ tag ≤
      ∑' d, ∑ k : I, ∑ p : I, W d k p := by
    have hplace := X.ordinaryWickMarkMassAtArity_le_completePlacement Y F (j + 1) r κ b τ
      tag hh hg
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
      exact ⟨fun hf => funext fun i => funext fun hi => hf i hi,
        fun he i hi => congrFun (congrFun he i) hi⟩
    let n := d.external
    let q := d.pairs
    let t := infraredScale D.shell (j + 2)
    let pin : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.nonconstant⟩
    let g := (X.paired (j + 1)).value
    let H' : Hist (j + 1) := fun i => Y.history i.val
    let Z (h : ChannelIx d.family) (v : (i : I) → i ∈ (Finset.univ : Finset I) → Item5InputComponent)
        (k : I) :=
      ∑' u : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
        let z := u.val
        let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
        let x := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
        let addr : Item5CenteredAddress d.family [] :=
          ⟨fun k => k.elim0, h, z ∘ Fin.castAdd n, v, .inl k⟩
        (ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
          ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))) *
          (addr.addressChildren (D := D) H H' (X.source (j + 1)) (Y.source (j + 1)) d.mask
            g g l x (X.addressRemainder (j + 1)) (Y.addressRemainder (j + 1))
            (X.addressRemainderChange Y (j + 1))).cutoffMass
              F (Item5AddressFamily.allSegmentsWeight D τ tag)
    change (∑ h : ChannelIx d.family,
      ∑ v ∈ Finset.univ.pi (fun _ : I => ({.regular} : Finset Item5InputComponent)),
        ∑ k : I, Z h v k) ≤ _
    rw [hpi]
    simp only [Finset.sum_singleton]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro k _
    exact item5_ordinaryInheritedTaylorBranch_tagged_color_le_of_mass X Y hD hh d k F tags
      hκ hτ (zero_lt_one.trans_le hb) hΓ S hζ (hfin k)
  let E₀ := ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) *
    ((2 : ℝ) ^ (r + 2))⁻¹)
  have hA (k p i : I) : wickSineLabelActivity b s (L k p i) = B k p i :=
    Item5OrdinaryRow.regularActivitySlice_mass (A k p i) (zero_lt_one.trans_le hb) S.scale_pos (hfin k p i)
  refine hcanon.trans (?_ : _ ≤ E₀ * _)
  refine le_trans ?_ (mul_le_mul_right hProducts E₀)
  simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  apply Finset.sum_le_sum
  intro p _
  have hc₁ : 0 < c₁ := pos_of_mul_pos_right S.line_pos (norm_nonneg _)
  have h := sineBranch_count_le_of_labelActivities (r := r + 2) (by omega) a θ lam b s
    (by unfold a; positivity) (by unfold θ; positivity) (div_nonneg hc₁.le hΓ.le)
    (zero_lt_one.trans_le hb) S.scale_pos hreserve (L k p)
    (fun i => item5_inheritedTaylorLabelSlice_nonneg X Y (j + 1) F κ τ (keep p i) k i)
    (fun i => (hA k p i).symm ▸ hfin k p i)
  simpa only [W, E₀, hA, show r + 2 - 1 = r + 1 by omega, one_div, inv_pow] using h

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
