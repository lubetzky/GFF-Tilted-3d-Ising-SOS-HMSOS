-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCovarianceCount
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCovarianceSlices

import Mathlib.Tactic

/-! # The actual positive-shell vacuum covariance rows at a fixed allocation -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel

/-- Count both covariance mark kinds at one actual source allocation and
component tuple. The cutoff data are those of the ordinary and positive
predecessors on the new side. -/
theorem sum_weightedVacuumCovariance_allColors_le_of_predecessors :
    ∃ L : ℝ, 0 < L ∧ ∀ {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrescribedExpansion D) (j : ℕ)
    (e : SourceWord) (he : e.length = m + 1)
    (owner : Fin (m + 1) → Fin (r + 1))
    (c : Fin (r + 1) → Item5InputComponent)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
    {κ τ b c₁ cΓ M changeCost U activity : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hX : D.item5ShellControl (j + 1) (X.oldPair (j + 1)) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hY : D.item5ShellControl (j + 1) (Y.oldPair (j + 1)) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hXY : X.RelativePairing Y (j + 1) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M changeCost)
    (hζX : 1 + (X.history (j + 1)).2 ≠ 0) (hζY : 1 + (Y.history (j + 1)).2 ≠ 0)
    (hd : 0 ≤ changeCost) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hU : 1 ≤ U)
    (hUX : ‖1 + (X.history (j + 1)).2‖ ≤ U) (hUY : ‖1 + (Y.history (j + 1)).2‖ ≤ U)
    (hact : ‖1 + (Y.history (j + 1)).2‖ * changeCost + ‖(Y.history (j + 1)).2 - (X.history (j + 1)).2‖ ≤ activity)
    (C : ℝ) (pred : Bool → Fin (r + 1) → ENNReal),
    let J := j + 1
    let old := X.toPrimitive.replaceBefore Y.toPrimitive J
    let new := X.toPrimitive.replaceBefore Y.toPrimitive (J + 1)
    let s := infraredScale D.shell J
    let t := infraredScale D.shell (J + 1)
    let ζ := 1 + (Y.history J).2
    let θ := Real.sqrt ((U * cΓ) / ‖ζ‖) / b
    let keep (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
    let tol := ENNReal.ofReal (L * activity * ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r))
    let alloc := ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)⁻¹ *
      ∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ))
    let length i := (item5AllocationSlots owner i).length
    let R := M * s
    let cap flag i :=
      covarianceChildLabelCap new j F κ τ b R C (keep flag) (owner 0) i (c i) (length i) (pred flag i)
    let row (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family)
        (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
        (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
        (k : Fin h.1.val.toList.length ⊕
          (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length))) :=
      let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inr k⟩, z, x⟩
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      Item5Observation.weightedVacuumRow old new J F κ τ tag tags (item5VacuumPinnedWord out.1)
        ⟨⟨r, d⟩, out.2⟩
    4 * θ ≤ 1 / 4 →
    (∀ e v w, ‖Y.source J e v w‖ ≤ C) →
    (∀ flag i, cap flag i < ⊤) →
    (∀ flag i, length i = 0 → Item5OrdinaryRow.mass
      (new.inheritedOrdinaryRegularRows new J F τ (keep flag) (owner 0) i) κ b s s < ⊤) →
    (∀ flag i, length i = 0 → D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => new.inheritedTaylorChild new J F τ (keep flag) (owner 0) i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ flag i o, length i = o + 1 → Env (item5RelativeOccurrenceRow (new.addressRemainder J)
      (D.item5PositiveAddressTransport.remainder new J o) F
      (Item5AddressFamily.allSegmentsWeight D τ (keep flag)) κ b s s) (pred flag i)) →
    ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1))) *
      (∑' d : SourceRGVacuumColorDatum (r + 1), ∑ h : ChannelIx d.family,
        ∑' z, ∑' x, ∑ k, row d h z x k) ≤
      alloc * tol * (if tag then ∑ p, ∏ i, cap (i == p) i else ∏ i, cap false i) := by
  obtain ⟨L, hL, hcount⟩ := sum_weightedVacuumCovariance_allColors_le_of_labelSlices
  refine ⟨L, hL, ?_⟩
  intro D r m X Y j e he owner c F tags tag u κ τ b c₁ cΓ M changeCost U activity
    hκ hτ hb hX hY hXY hζX hζY hd h₁ hΓ hM hU hUX hUY hact C pred
    J old new s t ζ θ keep tol alloc length R cap row hreserve hC hfinite hreg hTaylor hpositive
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hhist : new.history J = Y.history J := ite_eq_left (Nat.lt_succ_self J)
  have hsrc : new.source J = Y.source J := ite_eq_left (Nat.lt_succ_self J)
  choose A hA hlabel using fun flag i =>
    covarianceChild_labelSlices_of_predecessors old new j owner c i F κ τ b R C hb
      (mul_nonneg hM hs.le) (by rw [hsrc]; exact hC) (keep flag) (pred flag i)
      (by rw [hhist]; exact hζY) (hreg flag i) (hTaylor flag i) (hpositive flag i)
  have hf flag i : (∑' n, ∑ l, A flag i n l) < ⊤ :=
    (hA flag i).trans_lt (hfinite flag i)
  have hbound := hcount X Y J e he owner c F tags tag u hκ hτ hb hX hY hXY hζX hζY
    hd h₁ hΓ hM hU hUX hUY hact A hreserve hf (fun d h flag i => by
      obtain ⟨E, B, hB, hpoint⟩ := hlabel flag i d h u
      refine ⟨E, B, ?_, hpoint⟩
      have hh' : new.history (j + 1) = Y.history J := hhist
      dsimp only at hB
      rw [hh'] at hB
      exact hB)
  refine hbound.trans ?_
  apply mul_le_mul_right
  have hcap flag i : (∑' n, ∑ l, A flag i n l) ≤ cap flag i :=
    hA flag i
  cases tag <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact Finset.prod_le_prod fun i _ => hcap false i
  · exact Finset.sum_le_sum fun p _ => Finset.prod_le_prod fun i _ => hcap (i == p) i

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
