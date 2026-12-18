-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceArity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceArrayBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceSeries

import Mathlib.Tactic

/-! # Sum ordinary covariance births on the original branching cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyChildLabelMass)

/-- The covariance part of the ordinary branching mass is summable
over arities on the same cutoff. The bound uses the budget of the new
one-sided predecessor, with the tag retained on an unchanged child. -/
theorem ordinaryWickMarkMass_branch_le_child_add_covariance_of_predecessor
    {D : KernelChart} {b cΓ B M : ℝ} (hb : 1 ≤ b) (hΓ : 0 < cΓ) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P Q : Item5PrescribedExpansion D) (j : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool)
      {κ τ c₁ d δ q activity : ℝ}, 0 ≤ κ → 0 ≤ τ → 0 ≤ c₁ → 0 ≤ d →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q →
      let L := (95 / 96 : ℝ)
      let U := (97 / 96 : ℝ)
      let x := (B + D.item5OrdinaryBranchLocalConstant b M) * δ
      x ≤ 1 → c₁ / cΓ * x ≤ 1 →
      let rate := (κ + τ) * Real.sqrt (Real.sqrt 2)
      D.item5ShellControl (j + 1) (P.oldPair (j + 1)) rate c₁ cΓ M →
      D.item5ShellControl (j + 1) (Q.oldPair (j + 1)) rate c₁ cΓ M →
      P.RelativePairing Q (j + 1) rate c₁ cΓ M d →
      ‖1 + (P.history (j + 1)).2‖ ≤ U →
      L ≤ ‖1 + (P.history (j + 1)).2‖ →
      ‖1 + (Q.history (j + 1)).2‖ ≤ U →
      L ≤ ‖1 + (Q.history (j + 1)).2‖ →
      ‖(Q.history (j + 1)).1‖ ≤ δ → ‖(Q.history (j + 1)).2‖ ≤ δ →
      (some (j + 1) ∈ tags → ‖(Q.history (j + 1)).1‖ ≤ q ∧ ‖(Q.history (j + 1)).2‖ ≤ q) →
      ‖1 + (Q.history (j + 1)).2‖ * d +
        ‖(Q.history (j + 1)).2 - (P.history (j + 1)).2‖ ≤ activity →
      let old := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
      let new := P.toPrimitive.replaceBefore Q.toPrimitive (j + 2)
      let s := infraredScale D.shell (j + 1)
      let select (t : Bool) (ts : List (Option ℕ)) := t = true → ∃ u ∈ ts, u ∈ tags
      (∀ t : Bool, Item5OrdinaryRow.mass
        (fun u => (new.addressRemainder (j + 1) u.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ (select t))) κ b s s ≤
        ENNReal.ofReal (B * (if t then q else δ))) →
      old.ordinaryWickMarkMass new F (j + 1) false κ b τ (select tag) ≤
        (∑' r, P.ordinaryBirthSelectedPlacementMass Q j r F κ τ b (select tag)) +
          ENNReal.ofReal (C * (if tag then q else δ) * activity) := by
  have hb₀ := zero_lt_one.trans_le hb
  obtain ⟨C₀, hC₀, hcount⟩ := item5_ordinaryCovariance_series_le_of_massSlices hb₀ hΓ hdegree
  let C₁ := D.item5OrdinaryBranchLocalConstant b M
  have hC₁ := D.item5OrdinaryBranchLocalConstant_nonneg b M
  have hBC : 0 ≤ B + C₁ := add_nonneg hB hC₁
  refine ⟨C₀ * (B + C₁), by positivity, ?_⟩
  intro P Q j F tags tag κ τ c₁ d δ q activity hκ hτ hc₁ hd hδ hδ₁ hq L U x hx₁ hsmall rate
    hP hQ hPQ hUP hLP hUQ hLQ hc hz htag hact old new s select hPred
  let hsel (r : ℕ) (p i : Fin (r + 2)) (ts : List (Option ℕ)) := i = p → select tag ts
  let A (r : ℕ) (p i : Fin (r + 2)) (n : ℕ) (l : Fin (n + 2) → JetLeg) :=
    ∑ v ∈ Item5CenteredState.selection D (j + 1) [],
      emptyChildLabelMass new new j F κ τ b (M * s) (hsel r p i) (i + 1) i v n l
  let act := if tag then q else δ
  let e (r : ℕ) (p i : Fin (r + 2)) := if i = p then act else δ
  have hact₀ : 0 ≤ activity := (add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)).trans hact
  have hnew : new.history (j + 1) = Q.history (j + 1) := ite_eq_left (Nat.lt_succ_self _)
  have hArray (r : ℕ) (p i : Fin (r + 2)) :
      Item5OrdinaryRow.mass (new.inheritedOrdinaryRegularRows new (j + 1) F τ
        (hsel r p i) (i + 1) i) κ b s s < ⊤ ∧
      (∑' n, ∑ l, A r p i n l) ≤ ENNReal.ofReal ((B + C₁) * e r p i) := by
    let flag := if i = p then tag else false
    have hflag : hsel r p i = select flag := by
      funext ts
      by_cases hi : i = p <;> simp [hsel, select, flag, hi]
    have he : e r p i = if flag then q else δ := by
      by_cases hi : i = p <;> simp [e, act, flag, hi]
    have he₀ : 0 ≤ e r p i := by rw [he]; split <;> assumption
    have hp : Item5OrdinaryRow.mass
        (fun u => (new.addressRemainder (j + 1) u.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ (hsel r p i))) κ b s s ≤
        ENNReal.ofReal (B * e r p i) := by
      rw [hflag, he]
      exact hPred flag
    have hζ : ‖1 + (new.history (j + 1)).2‖ ≤ 2 := by rw [hnew]; exact hUQ.trans (by norm_num [U])
    have hl (hk : hsel r p i [some (j + 1)]) :
        ∃ v : ℝ, v ≤ 1 ∧ v ≤ e r p i ∧ ‖(new.history (j + 1)).1‖ ≤ v ∧
          ‖(new.history (j + 1)).2‖ ≤ v := by
      rw [hflag] at hk
      rw [hnew, he]
      by_cases ht : flag = true
      · rw [ite_eq_left ht]
        obtain ⟨u, hu, hmem⟩ := hk ht
        have hq' := htag (List.mem_singleton.mp hu ▸ hmem)
        exact ⟨min δ q, (min_le_left ..).trans hδ₁, min_le_right ..,
          le_min hc hq'.1, le_min hz hq'.2⟩
      · rw [ite_eq_right ht]
        exact ⟨δ, hδ₁, le_rfl, hc, hz⟩
    have ha := new.ordinaryCovarianceArray_le_of_predecessor j r F hb hM he₀
      (mul_nonneg hB he₀) i (hsel r p i) hζ hl hp
    rw [add_mul]
    exact ha
  have hζP : 1 + (P.history (j + 1)).2 ≠ 0 :=
    norm_pos_iff.mp ((by norm_num [L] : 0 < L).trans_le hLP)
  have hζQ : 1 + (Q.history (j + 1)).2 ≠ 0 :=
    norm_pos_iff.mp ((by norm_num [L] : 0 < L).trans_le hLQ)
  let Wgt (r : ℕ) (W : JetKernelOneStepColorDatum (r + 2)) : ENNReal :=
    if r + 1 ≤ W.pairs then ENNReal.ofReal
      (activity * ((r + 1 + (W.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) *
        sineBranchWeight W (1 / Real.sqrt (2 * L))
          (Real.sqrt (U / L) * (Real.sqrt cΓ / b)) (c₁ / cΓ)) *
      ∑ p, ∏ i, ∑ l, if jetKernelOneStepWordColorMask (W.color i) l then
        A r p i (W.degree i) l else 0
    else 0
  have hsum (r : ℕ) :
      old.ordinaryWickMarkMassAtArity new F (j + 1) r κ b τ (select tag) ≤
        P.ordinaryBirthSelectedPlacementMass Q j r F κ τ b (select tag) + ∑' W, Wgt r W := by
    have h := P.ordinaryWickMarkMassAtArity_le_child_add_covariance_of_shell Q j r hκ hτ hb₀
      hP hQ hPQ hζP hζQ hd hc₁ hΓ hM (by norm_num [U]) (by norm_num [L]) (by norm_num [U])
      hUP hUQ hLQ hact F tags tag (fun p i => (hArray r p i).1)
    with_reducible exact h
  have hcs := hcount s c₁ x ((B + C₁) * act) activity
    (div_pos D.shell.dStar.property (by positivity)) hc₁ (mul_nonneg hBC hδ)
    hx₁ hsmall (mul_nonneg hBC (by cases tag <;> assumption)) hact₀ A (by
      intro r p i
      refine (hArray r p i).2.trans_eq ?_
      unfold e x
      split_ifs <;> rfl)
  have hcov : (∑' r, ∑' W, Wgt r W) ≤ ENNReal.ofReal (C₀ * (B + C₁) * act * activity) := by
    rw [show C₀ * (B + C₁) * act * activity = C₀ * ((B + C₁) * act) * activity by ring]
    exact hcs
  rw [old.ordinaryWickMarkMass_branch_eq_tsum_arity new F (j + 1) κ b τ (select tag)]
  exact (ENNReal.tsum_le_tsum hsum).trans (ENNReal.tsum_add.trans_le (add_le_add le_rfl hcov))

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
