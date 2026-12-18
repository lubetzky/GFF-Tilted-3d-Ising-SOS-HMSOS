-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumLineBirthParent

import TiltedIsing.Impl.RG.RouteBVacuumLineBirthRows
import TiltedIsing.Impl.RG.RouteBAllocatedTests
import Mathlib.Tactic

/-! # Sum over the tested pivots of a fresh scalar line mark -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- Sum an actual fresh vacuum line mark over its absolute source
positions and relative placements. The charged child majorants use
the original allocation, cutoff and filter. Only the nonroot sourced
pivots take the pointwise parent-line price. The activity belongs to the
selected line in either pivot class. -/
theorem packet9_vacuumLineBirth_testedSum_le_of_childMass
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent) (k : Fin h.1.val.toList.length)
    (F : Item5Cutoff) (keep : Fin (r + 1) → List (Option ℕ) → Prop)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ κWide c₁ cΓ M delta θ : ℝ} (hκ : 0 ≤ κ + τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hδ : 0 ≤ delta)
    (hP : D.item5ShellControl j (P.oldPair j) κWide c₁ cΓ M)
    (hScaledP : D.item5ShellControl j (P.toPrimitive.paired j) κWide c₁ cΓ M)
    (hScaledQ : D.item5ShellControl j (Q.toPrimitive.paired j) κWide c₁ cΓ M)
    (hPQ : P.RelativePairing Q j κWide c₁ cΓ M delta) :
    let X := P.toPrimitive.replaceBefore Q.toPrimitive j
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let I i := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i
    let Space := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let V (z : ∀ i, I i) (x : Space) : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inr (.inl k)⟩, z, x⟩
    let s := infraredScale D.shell j
    let activity t :=
      if t = k then ‖1 + (Q.history j).2‖ * delta + ‖(Q.history j).2 - (P.history j).2‖ else 1
    let L z := Item5VacuumRootedLabel.parentOrientations X j d owner z c
    let charge (z : ∀ i, I i) i := ENNReal.ofReal ((L z i).elim 1 (fun _ => M * s) *
      s ^ jetWordOrder (Prod.fst ∘ (z i).1.val))
    ∀ (B : ∀ i, Pt → I i → ENNReal) (ordinary : ∀ i, I i → ENNReal) (cap : Fin (r + 1) → ENNReal),
    let T (i : Fin (r + 1)) x (z : I i) := B i x z *
      ∏ b : Fin (item5AllocationSlots owner i).length, ‖A (item5AllocationSlotsEquiv owner i b).val
        (item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i b)))‖ₑ
    (∀ (z : ∀ i, I i) i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ (u : Pt) (z : ∀ i, I i) (x : Space) i, charge z i * Item5VacuumRootedLabel.childMass X Y j d u (V z x) F κ τ i (keep i) ≤
      B i (item5BranchAbsolutePivot u z x i) (z i)) →
    (∀ i ∉ Set.range owner, ∀ x z, T i x z ≤ ordinary i z) →
    (∀ i ∉ Set.range owner, (∑' z, ordinary i z) ≤ cap i) →
    (∀ i ∈ Set.range owner, (∑' x, ∑' z, T i x z) ≤ cap i) →
    (∑' (u : Pt) (z : ∀ i, I i) (x : Space),
      let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
      Item5VacuumRootedLabel.parentMass X Y j d u (V z x) (κ + τ) *
        (∏ i, Item5VacuumRootedLabel.childMass X Y j d u (V z x) F κ τ i (keep i)) *
        ∏ a, ‖A a (p.2.val a)‖ₑ) ≤
      (‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
        ENNReal.ofReal ((cΓ * s) ^ (vacuumPairs d - h.1.val.toList.length))) *
      ((∏ i, cap i) *
        (ENNReal.ofReal (activity k) *
          (ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∈ Set.range owner},
              (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
            ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∉ Set.range owner},
              c₁ / s)))) := by
  intro X Y I Space V s activity L charge B ordinary cap T hc hdom hfree hfreeSum hpinSum
  let K := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
  let rate := (κ + τ) * Real.sqrt (Real.sqrt 2)
  let row (z : ∀ i, I i) (t : Fin h.1.val.toList.length) (x : Pt) :=
    let b := jetKernelOneStepParentBlackSlot d.family h (owner 0) (K.symm t)
    let w := jetKernelOneStepParentWhiteSlot d.family h (owner 0) (K.symm t)
    let α := wickSineAxis (L z) b
    let β := wickSineAxis (L z) w
    let y := fun i => (z i).1
    let p := item5CenteredLegCost (M * s) s α (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot y b).1
    let q := item5CenteredLegCost (M * s) s β (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot y w).1
    let E := jetKernelOneStepParentEndpoints d.family h (owner 0) d.vacuumPivot y (K.symm t) x
    let f := sineWickCovariance (P.toPrimitive.paired j).value α β E.1 E.2
    let g := sineWickCovariance (Q.toPrimitive.paired j).value α β E.1 E.2
    (‖(if t = k then g - f else if t < k then g else f)‖ *
      jetKernelOneStepLineWeight rate s (E.1.2 - E.2.2)) / (p * q)
  let point t := activity t * ((cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ)
  let total t := activity t * (c₁ / s)
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
    (fun e : ForestPair (Fin (r + 1)) => e.val.2) h.1.val
  let C := ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
    ENNReal.ofReal ((cΓ * s) ^ (vacuumPairs d - h.1.val.toList.length))
  let costs (z : ∀ i, I i) (x : Space) := ENNReal.ofReal (∏ v,
    row z (K v) (x.val v.val - x.val (renormalizedAnchorParent G
      (wickSpanningTrees_isTree h.1.property).connected (owner 0) v)))
  let test (u : Pt) (z : ∀ i, I i) (x : Space) :=
    ∏ a, ‖A a (((item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)).2.val a)‖ₑ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hprice z (v : {v : Fin (r + 1) // v ≠ owner 0}) :=
    packet9_vacuumLineBirth_relativeRows_removeLegCosts P Q j hRate hWide hθ hθ'
      h₁ hΓ hM hδ hP hScaledP hScaledQ hPQ d owner h z c k (hc z) v
  have hrow₀ z t x : 0 ≤ row z t x := by
    simpa only [row, rate, L, X, K, Equiv.apply_symm_apply] using ((hprice z (K.symm t)).1 x).1
  have hact t : 0 ≤ activity t := by unfold activity; split <;> positivity
  have hpoint₀ t : 0 ≤ point t := by
    have ht := hact t
    unfold point
    positivity
  have hfixed z (v : {v : Fin (r + 1) // v ≠ owner 0}) :
      ∀ x, row z (K v) x ≤ point (K v) := by
    intro x
    simpa only [point, row, rate, L, X, activity, Equiv.symm_apply_apply] using (hprice z v).2.2 x
  have hline z (v : {v : Fin (r + 1) // v ≠ owner 0}) :
      Summable (row z (K v)) ∧ (∑' x, row z (K v) x) ≤ total (K v) := by
    simpa only [total, row, rate, L, X, activity, Equiv.symm_apply_apply] using (hprice z v).2.1
  have hcharged (u : Pt) (z : ∀ i, I i) (x : Space) :
      Item5VacuumRootedLabel.parentMass X Y j d u (V z x) (κ + τ) *
        (∏ i, Item5VacuumRootedLabel.childMass X Y j d u (V z x) F κ τ i (keep i)) *
        test u z x ≤ C * (((∏ i, B i (item5BranchAbsolutePivot u z x i) (z i)) *
          test u z x) * costs z x) := by
    have hparent := packet9_vacuumLineBirth_parent_le_testedPivotRows P Q j d owner h z c k
      (hc z) u x hκ hRate hWide hθ hθ' h₁ hΓ hM hδ hP hScaledP hScaledQ hPQ
    have hjets i : 0 ≤ (L z i).elim 1 (fun _ => M * s) *
        s ^ jetWordOrder (Prod.fst ∘ (z i).1.val) := by
      cases L z i <;> simp only [Option.elim_none, Option.elim_some] <;> positivity
    have hgram : 0 ≤ (cΓ * s) ^ (vacuumPairs d - h.1.val.toList.length) := by positivity
    have hweights : 0 ≤ ∏ i, (L z i).elim 1 (fun _ => M * s) *
        s ^ jetWordOrder (Prod.fst ∘ (z i).1.val) :=
      Finset.prod_nonneg fun i _ => hjets i
    let gram := (cΓ * s) ^ (vacuumPairs d - h.1.val.toList.length)
    let jet := ∏ i, (L z i).elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)
    let lines := ∏ v, row z (K v) (x.val v.val - x.val (renormalizedAnchorParent G
      (wickSpanningTrees_isTree h.1.property).connected (owner 0) v))
    have hlines : costs z x = ENNReal.ofReal lines := rfl
    have hraw : Item5VacuumRootedLabel.parentMass X Y j d u (V z x) (κ + τ) ≤
        ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ * ENNReal.ofReal (gram * jet * lines) := by
      simpa only [lines, row, rate, L, X, Y, V, Equiv.symm_apply_apply] using hparent
    have hjet : ENNReal.ofReal jet = ∏ i, charge z i :=
      ENNReal.ofReal_prod_of_nonneg (fun i _ => hjets i)
    rw [mul_assoc gram, ENNReal.ofReal_mul hgram, ENNReal.ofReal_mul hweights, hjet,
      ← hlines, ← mul_assoc] at hraw
    let M i := Item5VacuumRootedLabel.childMass X Y j d u (V z x) F κ τ i (keep i)
    let N i := B i (item5BranchAbsolutePivot u z x i) (z i)
    change _ ≤ C * ((∏ i, charge z i) * costs z x) at hraw
    calc
      _ ≤ (C * ((∏ i, charge z i) * costs z x)) * (∏ i, M i) * test u z x := by
        gcongr
      _ = C * ((((∏ i, charge z i) * ∏ i, M i) * test u z x) * costs z x) := by ac_rfl
      _ = C * (((∏ i, charge z i * M i) * test u z x) * costs z x) := by
        rw [Finset.prod_mul_distrib]
      _ ≤ C * (((∏ i, N i) * test u z x) * costs z x) := by
        gcongr with i
        exact hdom u z x i
  have hsum := packet9_pinnedWickChildren_parentMass_le d.family d.vacuumPivot owner
    h.1.val h.1.property row point total hrow₀ hpoint₀
    B A ordinary cap (fun z v _ => hfixed z v) (fun z v _ => hline z v)
    hfree hfreeSum hpinSum
  refine (ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun z =>
    ENNReal.tsum_le_tsum fun x => hcharged u z x).trans ?_
  simp only [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right hsum C).trans_eq ?_
  let V := {v : Fin (r + 1) // v ≠ owner 0}
  let pin (v : V) := v.val ∈ Set.range owner
  have hAct : (∏ v : {v : V // pin v}, activity (K v.val)) *
      (∏ v : {v : V // ¬pin v}, activity (K v.val)) = activity k := by
    rw [Fintype.prod_subtype_mul_prod_subtype pin (fun v => activity (K v)), K.prod_comp activity]
    simp [activity]
  have hPin₀ : 0 ≤ ∏ v : {v : V // pin v}, activity (K v.val) :=
    Finset.prod_nonneg fun v _ => hact (K v.val)
  have hFree₀ : 0 ≤ ∏ v : {v : V // ¬pin v}, activity (K v.val) :=
    Finset.prod_nonneg fun v _ => hact (K v.val)
  apply congrArg (fun w => C * ((∏ i, cap i) * w))
  change ENNReal.ofReal (∏ v : {v : V // pin v}, point (K v.val)) *
      ENNReal.ofReal (∏ v : {v : V // ¬pin v}, total (K v.val)) = _
  simp only [point, total, Finset.prod_mul_distrib, ENNReal.ofReal_mul hPin₀, ENNReal.ofReal_mul hFree₀]
  rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul hPin₀, hAct]

end TiltedIsing.Impl.RG.Weak51
end
