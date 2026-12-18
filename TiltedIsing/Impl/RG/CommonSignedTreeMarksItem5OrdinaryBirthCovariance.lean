-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceChannel
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthRequests

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchChannel
import Mathlib.Tactic

/-! # Sum the ordinary covariance marks at a retained field pin -/

public section

open Classical MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- Sum all tree-line and residual-entry births on a fixed ordinary
Wick history, with the field pivot of the root kept at zero. Each
factor uses the original centered Wick coefficient on the mixed
cursors. The complete displacement sums enter before the modulus. -/
theorem ordinaryBirthCovariance_factor_tsum_le_of_shell
    {D : KernelChart} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    {κ τ c₁ cΓ M d U activity : ℝ} (hκ : 0 ≤ κ + τ)
    (hP : D.item5ShellControl j (P.oldPair j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hQ : D.item5ShellControl j (Q.oldPair j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hPQ : P.RelativePairing Q j ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M d)
    (hζP : 1 + (P.history j).2 ≠ 0) (hζQ : 1 + (Q.history j).2 ≠ 0)
    (hd : 0 ≤ d) (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hU : 1 ≤ U)
    (hUP : ‖1 + (P.history j).2‖ ≤ U) (hUQ : ‖1 + (Q.history j).2‖ ≤ U)
    (hact : ‖1 + (Q.history j).2‖ * d + ‖(Q.history j).2 - (P.history j).2‖ ≤ activity)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (h : ChannelIx a) (root : Fin (r + 1)) (pivot : ∀ i, Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (c : Fin (r + 1) → Item5InputComponent)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j []) :
    let old := P.toPrimitive.replaceBefore Q.toPrimitive j
    let new := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let H : Hist j := fun i => old.history i.val
    let K : Hist j := fun i => new.history i.val
    let s := infraredScale D.shell j
    let k := h.1.val.toList.length
    let I := Fin k ⊕ (Fin (q - k) × Fin (q - k))
    let X := {x : Fin (r + 1) → Pt // x root = 0}
    let z (x : X) := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    let α i := (jetKernelOneStepRelativeOccurrence a pivot y i).1
    let L i := (item5CenteredChild a mask ((Item5CenteredState.localState D).component H
      (old.source j) [] (c i)) i (fun i => (α i, 0))).1
    let B (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let W (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
    let value (x : X) (mark : I) :=
      let addr : Item5CenteredAddress a [] :=
        ⟨fun u => u.elim0, h, z x ∘ Fin.castAdd n, fun i _ => c i, .inr mark⟩
      let l := Prod.fst ∘ z x ∘ Fin.natAdd (q + q)
      let p := Prod.snd ∘ z x ∘ Fin.natAdd (q + q)
      ‖addr.wickFactor (D := D) H K (old.source j) (new.source j) mask
        (old.paired j).value (new.paired j).value l p‖ₑ *
        ∏ i, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
          (wickLineSites h.2.val (Prod.snd ∘ z x) i).1
          (wickLineSites h.2.val (Prod.snd ∘ z x) i).2))
    (∑' x, ∑ mark, value x mark) ≤
      ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ₑ *
        ENNReal.ofReal (activity * ((r : ℝ) + (q - r : ℕ) ^ 2) *
          ((U * (c₁ / s)) ^ r * (U * (cΓ * s)) ^ (q - r)) *
          ((∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (B i)) (α (B i))) *
            ∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (W i)) (α (W i)))) := by
  intro old new H K s k I X z α L B W value
  let N := ((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a
  let axesB := wickSineAxis L ∘ B
  let axesW := wickSineAxis L ∘ W
  have haxes : D.loc = .sine ∧ 0 < j ∨
      (∀ i, axesB i = none) ∧ (∀ i, axesW i = none) := by
    by_cases hor : D.loc = .sine ∧ 0 < j
    · exact Or.inl hor
    · have hreg (i : Fin (r + 1)) : c i = .regular := by
        cases hD : D.loc with
        | taylor => simpa [Item5CenteredState.selection, hD] using hc i
        | sine =>
          have hj : j = 0 := Nat.eq_zero_of_not_pos (fun hp => hor ⟨hD, hp⟩)
          simpa [Item5CenteredState.selection, hj] using hc i
      have hn (i : Fin (r + 1)) : L i = none := by
        unfold L
        rw [hreg i]
        rfl
      have hz (p : Fin (q + q + n)) : wickSineAxis L p = none := by
        unfold wickSineAxis
        dsimp only
        rw [hn]
        rfl
      exact Or.inr ⟨fun i => hz (B i), fun i => hz (W i)⟩
  let G (Z : Item5PrescribedExpansion D) (x : X) : Matrix (Fin q) (Fin q) ℂ := fun i v =>
    sineWickCovariance (Z.toPrimitive.paired j).value (axesB i) (axesW v)
      (α (B i), (z x (B i)).2) (α (W v), (z x (W v)).2)
  let weight (x : X) := ∏ i, Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
    (wickLineSites h.2.val (Prod.snd ∘ z x) i).1 (wickLineSites h.2.val (Prod.snd ∘ z x) i).2)
  let row (x : X) (mark : I) := ENNReal.ofReal
    (‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor a h t (G P x) (G Q x) (.inr mark)‖ * weight x)
  have hsum := P.integratedCovarianceBirth_rooted_tsum_le_of_shell Q j hκ hP hQ hPQ hζP hζQ
    hd h₁ hΓ hM hU hUP hUQ hact a h root pivot y axesB axesW (α ∘ B) (α ∘ W) haxes
  have hOld : old.paired j = P.toPrimitive.paired j := ite_eq_right (Nat.lt_irrefl j)
  have hNew : new.paired j = Q.toPrimitive.paired j := ite_eq_left (Nat.lt_succ_self j)
  have hlabel (x : X) (i : Fin (q + q + n)) : (z x i).1 = α i := by
    have hp := jetKernelOneStepSpatialEquiv_symm_occurrence a root pivot y x i
    have hl := congrArg (fun v : JetLeg × Pt => v.1) hp
    exact hl
  have hG (Z : Item5PrescribedExpansion D) (x : X) :
      item5CenteredCovariance (Z.toPrimitive.paired j).value L (z x) = G Z x := by
    funext i v
    change sineWickCovariance (Z.toPrimitive.paired j).value (axesB i) (axesW v)
      (z x (B i)) (z x (W v)) = _
    unfold G
    rw [← hlabel x (B i), ← hlabel x (W v)]
  have hp (x : X) (mark : I) : value x mark = ‖N‖ₑ * row x mark := by
    let addr : Item5CenteredAddress a [] :=
      ⟨fun u => u.elim0, h, z x ∘ Fin.castAdd n, fun i _ => c i, .inr mark⟩
    let l := Prod.fst ∘ z x ∘ Fin.natAdd (q + q)
    let p := Prod.snd ∘ z x ∘ Fin.natAdd (q + q)
    have hpos : jetKernelOneStepOccurrences addr.2.2.1 l p = z x := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [jetKernelOneStepOccurrences, Fin.append_left, addr, Function.comp_apply]
      · simp only [jetKernelOneStepOccurrences, Fin.append_right, l, p, Function.comp_apply]
    let V := Item5CenteredState.localState D
    have hL (i : Fin (r + 1)) : (item5CenteredChild a mask
        (V.component H (old.source j) [] (c i)) i (z x)).1 = L i := by
      unfold L
      exact item5_centeredChild_orientation_of_labels_eq a mask
        (V.component H (old.source j) [] (c i)) i (z x) (fun i => (α i, 0)) (funext (hlabel x))
    have hw := addr.norm_wickFactor_eq_integratedMark (D := D) H K (old.source j) (new.source j)
      mask (old.paired j).value (new.paired j).value l p
    dsimp only at hw
    rw [hpos] at hw
    simp only [subword, List.length_nil, List.ofFn_zero, List.filterMap_nil, Nat.factorial_zero,
      Nat.cast_one, inv_one, Finset.prod_const_one, mul_one, one_mul, addr, hOld, hNew] at hw
    let Lz (i : Fin (r + 1)) :=
      (item5CenteredChild a mask (V.component H (old.source j) [] (c i)) i (z x)).1
    have hLz : Lz = L := funext hL
    change ‖addr.wickFactor (D := D) H K (old.source j) (new.source j) mask
      (P.toPrimitive.paired j).value (Q.toPrimitive.paired j).value l p‖ =
      ‖N‖ * ‖∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor a h u
          (item5CenteredCovariance (P.toPrimitive.paired j).value Lz (z x))
          (item5CenteredCovariance (Q.toPrimitive.paired j).value Lz (z x)) (.inr mark)‖ at hw
    rw [hLz, hG P x, hG Q x] at hw
    let atom := ∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor a h u (G P x) (G Q x) (.inr mark)
    have hW : ‖addr.wickFactor (D := D) H K (old.source j) (new.source j) mask
        (old.paired j).value (new.paired j).value l p‖ₑ = ‖N‖ₑ * ‖atom‖ₑ := by
      have he := congrArg ENNReal.ofReal hw
      rw [ENNReal.ofReal_mul (norm_nonneg N), ofReal_norm, ofReal_norm, ofReal_norm] at he
      rw [hOld, hNew]
      exact he
    change ‖addr.wickFactor (D := D) H K (old.source j) (new.source j) mask
      (old.paired j).value (new.paired j).value l p‖ₑ * _ = _
    rw [hW, mul_assoc]
    apply congrArg (‖N‖ₑ * ·)
    rw [← ofReal_norm, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
    exact (ENNReal.ofReal_mul (norm_nonneg atom)).symm
  simp_rw [hp, ← Finset.mul_sum, ENNReal.tsum_mul_left]
  exact mul_le_mul_right hsum _

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
