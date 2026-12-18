-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumCofactorParent

import TiltedIsing.Impl.RG.RouteBAllocatedTests
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCovarianceChild
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedChannelSum
import Mathlib.Tactic

/-! # Sum the final scalar cofactor over the original tested placements -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- At a fixed scalar channel, sum the cofactor indices and the tested
placements. The covariance difference is paid in the residual Gram
bound, and the surviving parent lines use the new covariance. -/
theorem packet9_vacuumCofactorBirth_testedSum_le_of_childMass
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent)
    {k : ℕ} (hr : k + 1 = vacuumPairs d - h.1.val.toList.length)
    (F : Item5Cutoff) (keep : Fin (r + 1) → List (Option ℕ) → Prop)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ κWide c₁ cΓ M δ θ : ℝ}
    (hκ : 0 ≤ κ + τ) (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hP : D.item5ShellControl j (P.oldPair j) κWide c₁ cΓ M)
    (hQ : D.item5ShellControl j (Q.oldPair j) κWide c₁ cΓ M)
    (hScaledQ : D.item5ShellControl j (Q.toPrimitive.paired j) κWide c₁ cΓ M)
    (hPQ : P.RelativePairing Q j κWide c₁ cΓ M δ)
    (hζP : 1 + (P.history j).2 ≠ 0) (hζQ : 1 + (Q.history j).2 ≠ 0) :
    let X := P.toPrimitive.replaceBefore Q.toPrimitive j
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let I i := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i
    let Space := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let V (z : ∀ i, I i) (x : Space) (a b : Fin (k + 1)) : Item5VacuumRootedLabel d m :=
      ⟨owner, ⟨h, c, .inr (.inr (finCongr hr a, finCongr hr b))⟩, z, x⟩
    let s := infraredScale D.shell j
    let L z := Item5VacuumRootedLabel.parentOrientations X j d owner z c
    let charge (z : ∀ i, I i) i := ENNReal.ofReal ((L z i).elim 1 (fun _ => M * s) *
      s ^ jetWordOrder (Prod.fst ∘ (z i).1.val))
    ∀ (B : ∀ i, Pt → I i → ENNReal) (ordinary : ∀ i, I i → ENNReal) (cap : Fin (r + 1) → ENNReal),
    let T (i : Fin (r + 1)) x (z : I i) := B i x z *
      ∏ p : Fin (item5AllocationSlots owner i).length, ‖A (item5AllocationSlotsEquiv owner i p).val
        (item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i p)))‖ₑ
    (∀ (z : ∀ i, I i) i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ (u : Pt) (z : ∀ i, I i) (x : Space) i, charge z i *
      Item5VacuumRootedLabel.childMass X Y j d u (V z x 0 0) F κ τ i (keep i) ≤
      B i (item5BranchAbsolutePivot u z x i) (z i)) →
    (∀ i ∉ Set.range owner, ∀ x z, T i x z ≤ ordinary i z) →
    (∀ i ∉ Set.range owner, (∑' z, ordinary i z) ≤ cap i) →
    (∀ i ∈ Set.range owner, (∑' x, ∑' z, T i x z) ≤ cap i) →
    let ζ := max ‖1 + (P.history j).2‖ ‖1 + (Q.history j).2‖
    let rate := ‖1 + (Q.history j).2‖ * δ + ‖(Q.history j).2 - (P.history j).2‖
    (∑' (u : Pt) (z : ∀ i, I i) (x : Space),
      let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
      ∑ a, ∑ b, Item5VacuumRootedLabel.parentMass X Y j d u (V z x a b) (κ + τ) *
        (∏ i, Item5VacuumRootedLabel.childMass X Y j d u (V z x a b) F κ τ i (keep i)) *
        ∏ q, ‖A q (p.2.val q)‖ₑ) ≤
      (‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
        ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ 2 * (rate * (cΓ * s) * (ζ * cΓ * s) ^ k))) *
      ((∏ i, cap i) *
        (ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∈ Set.range owner},
              (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
          ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∉ Set.range owner}, c₁ / s))) := by
  intro X Y I Space V s L charge B ordinary cap T hc hdom hfree hfreeSum hpinSum ζ rate
  let K := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
  let Parent := {v : Fin (r + 1) // v ≠ owner 0}
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
    (fun e : ForestPair (Fin (r + 1)) => e.val.2) h.1.val
  let endpoints (z : ∀ i, I i) (v : Parent) t :=
    jetKernelOneStepParentEndpoints d.family h (owner 0) d.vacuumPivot (fun i => (z i).1) v t
  let row (z : ∀ i, I i) (v : Parent) t :=
    let b := jetKernelOneStepParentBlackSlot d.family h (owner 0) v
    let w := jetKernelOneStepParentWhiteSlot d.family h (owner 0) v
    let α := wickSineAxis (L z) b
    let β := wickSineAxis (L z) w
    let y := fun i => (z i).1
    let p := item5CenteredLegCost (M * s) s α (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot y b).1
    let q := item5CenteredLegCost (M * s) s β (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot y w).1
    let E := endpoints z v t
    (‖sineWickCovariance (Q.toPrimitive.paired j).value α β E.1 E.2‖ *
      jetKernelOneStepLineWeight ((κ + τ) * Real.sqrt (Real.sqrt 2)) s (E.1.2 - E.2.2)) / (p * q)
  let point (_ : Fin h.1.val.toList.length) := (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ
  let total (_ : Fin h.1.val.toList.length) := c₁ / s
  let price := ((k + 1 : ℕ) : ℝ) ^ 2 * (rate * (cΓ * s) * (ζ * cΓ * s) ^ k)
  let C := ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ * ENNReal.ofReal price
  let rel (x : Space) (v : Parent) := x.val v.val - x.val (renormalizedAnchorParent G
    (wickSpanningTrees_isTree h.1.property).connected (owner 0) v)
  let test (u : Pt) (z : ∀ i, I i) (x : Space) :=
    ∏ a, ‖A a (((item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)).2.val a)‖ₑ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hprice (z : ∀ i, I i) (v : Parent) :
      (∀ t, 0 ≤ row z v t) ∧
      (Summable (row z v) ∧ (∑' t, row z v t) ≤ total (K v)) ∧
      (∀ t, row z v t ≤ point (K v)) := by
    let b := jetKernelOneStepParentBlackSlot d.family h (owner 0) v
    let w := jetKernelOneStepParentWhiteSlot d.family h (owner 0) v
    let α := wickSineAxis (L z) b
    let β := wickSineAxis (L z) w
    have haxes : D.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none :=
      (Item5VacuumRootedLabel.parentOrientations_none_of_selected X j d owner z c (hc z)).imp_right
        (fun hnone => by
          change wickSineAxis (L z) b = none ∧ wickSineAxis (L z) w = none
          simp only [wickSineAxis, show ∀ i, L z i = none from hnone, Option.bind_none, and_self])
    have H := packet9_relativeParentRow_removeLegCosts j hRate hWide hθ hθ' h₁ hΓ hM hScaledQ
      d.family h (owner 0) d.vacuumPivot (fun i => (z i).1) v α β haxes
    exact ⟨fun t => (H.1 t).1, H.2⟩
  have hpoint₀ t : 0 ≤ point t := by unfold point; positivity
  let M₀ (u : Pt) (z : ∀ i, I i) (x : Space) i :=
    Item5VacuumRootedLabel.childMass X Y j d u (V z x 0 0) F κ τ i (keep i)
  have hchild (u : Pt) (z : ∀ i, I i) (x : Space) (a b : Fin (k+1)) i :
      Item5VacuumRootedLabel.childMass X Y j d u (V z x a b) F κ τ i (keep i) = M₀ u z x i := by
    unfold V M₀
    rw [Item5VacuumRootedLabel.childMass_covariance_eq_new,
      Item5VacuumRootedLabel.childMass_covariance_eq_new]
  have hsum (u : Pt) (z : ∀ i, I i) (x : Space) :
      (∑ a, ∑ b, Item5VacuumRootedLabel.parentMass X Y j d u (V z x a b) (κ + τ) *
        (∏ i, Item5VacuumRootedLabel.childMass X Y j d u (V z x a b) F κ τ i (keep i)) *
        test u z x) ≤
      C * (((∏ i, B i (item5BranchAbsolutePivot u z x i) (z i)) * test u z x) *
        ENNReal.ofReal (∏ v, row z v (rel x v))) := by
    have hp := packet9_vacuumCofactorBirth_parent_le_testedPivotRows P Q j d owner h z c
      hr (hc z) u x hκ hRate hWide hθ hθ' h₁ hΓ hM hδ hP hQ hScaledQ hPQ hζP hζQ
    let cost i := (L z i).elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)
    have hcost i : 0 ≤ cost i := by
      unfold cost
      cases L z i <;> simp only [Option.elim_none, Option.elim_some] <;> positivity
    have hprice₀ : 0 ≤ price := by unfold price rate ζ; positivity
    have hjet : ENNReal.ofReal (∏ i, cost i) = ∏ i, charge z i :=
      ENNReal.ofReal_prod_of_nonneg (fun i _ => hcost i)
    change (∑ a, ∑ b, Item5VacuumRootedLabel.parentMass X Y j d u
      (V z x a b) (κ + τ)) ≤
      ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
        ENNReal.ofReal (price * (∏ i, cost i) * ∏ v, row z v (rel x v)) at hp
    rw [mul_assoc price, ENNReal.ofReal_mul hprice₀,
      ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hcost i), hjet, ← mul_assoc] at hp
    simp only [hchild, ← Finset.sum_mul]
    calc
      _ ≤ (C * ((∏ i, charge z i) * ENNReal.ofReal (∏ v, row z v (rel x v)))) *
          (∏ i, M₀ u z x i) * test u z x := by gcongr
      _ = C * (((∏ i, charge z i * M₀ u z x i) * test u z x) *
          ENNReal.ofReal (∏ v, row z v (rel x v))) := by
        rw [Finset.prod_mul_distrib]
        ac_rfl
      _ ≤ _ := by
        gcongr with i
        exact hdom u z x i
  let line (z : ∀ i, I i) (t : Fin h.1.val.toList.length) := row z (K.symm t)
  have hline (z : ∀ i, I i) (v : Parent) : line z (K v) = row z v := by
    dsimp only [line]
    rw [Equiv.symm_apply_apply]
  have H := packet9_pinnedWickChildren_parentMass_le d.family d.vacuumPivot owner
    h.1.val h.1.property line point total
    (fun z t x => (hprice z (K.symm t)).1 x) hpoint₀ B A ordinary cap
    (fun z v _ => by
      change ∀ t, line z (K v) t ≤ point (K v)
      rw [hline]
      exact (hprice z v).2.2)
    (fun z v _ => by
      change Summable (line z (K v)) ∧ (∑' t, line z (K v) t) ≤ total (K v)
      rw [hline]
      exact (hprice z v).2.1)
    hfree hfreeSum hpinSum
  refine (ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun z =>
    ENNReal.tsum_le_tsum fun x => hsum u z x).trans ?_
  simp only [ENNReal.tsum_mul_left]
  refine mul_le_mul_right (le_trans ?_ H) C
  apply le_of_eq
  refine tsum_congr fun u => tsum_congr fun z => tsum_congr fun x => ?_
  change ((∏ i, B i (item5BranchAbsolutePivot u z x i) (z i)) * test u z x) *
    ENNReal.ofReal (∏ v, row z v (rel x v)) =
    ((∏ i, B i (item5BranchAbsolutePivot u z x i) (z i)) * test u z x) *
      ENNReal.ofReal (∏ v, line z (K v) (rel x v))
  simp only [hline]
  rfl

end TiltedIsing.Impl.RG.Weak51
end
