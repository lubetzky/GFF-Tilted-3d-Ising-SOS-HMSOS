-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedFactor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceChannel
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedChannelSum

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchChannel
import Mathlib.Tactic

/-! # Integrating complete marked vacuum histories over the free child pivots -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

variable {D : KernelChart}

namespace Item5VacuumRootedLabel

/-- The modulus of the original parent channel with its line weights,
evaluated after restoring the entire centered vacuum row. -/
@[expose] noncomputable def parentMass {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (u : Pt) (v : Item5VacuumRootedLabel d m) (κ : ℝ) : ENNReal :=
  let out := (item5VacuumRootedLabelEquiv d u).symm v
  let l (i : _) : JetLeg := (Fin.cast d.vacuum i).elim0
  let x (i : _) : Pt := (Fin.cast d.vacuum i).elim0
  let pos := jetKernelOneStepOccurrences out.2.2.2.1 l x
  let h := v.2.1.1
  ENNReal.ofReal (‖out.2.wickFactor (D := D) (j := j) (fun i => X.history i.val) (fun i => Y.history i.val)
      (X.source j) (Y.source j) d.mask (X.paired j).value (Y.paired j).value l x‖ *
    ∏ i, Real.exp (κ * conditionalRGScaledEdgeLength (infraredScale D.shell j)
      (wickLineSites h.2.val (Prod.snd ∘ pos) i).1 (wickLineSites h.2.val (Prod.snd ∘ pos) i).2))

/-- Scaling from the actual ordered allocation and the original Wick datum. -/
@[expose] noncomputable def parentNormalizer {r m : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1)) : ℂ :=
  ((m + 1).factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization d.family * ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)

/-- The relative jet labels determine the signed displacement orientations
for the entire sum over pivots at a fixed allocation and component tuple. -/
@[expose] noncomputable def parentOrientations {r m : ℕ}
    (X : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1))
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1)) :
    Option (WickSineLeaf d.family i) :=
  (item5CenteredChild d.family d.mask ((Item5CenteredState.localState D).component
    (fun k : Fin (j + 1) => X.history k.val) (X.source j)
    ((item5AllocationSlots owner i).map (z i).2) (c i)) i
    (fun k => ((jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) k).1, 0))).1

private theorem parentOrientations_none_of_selected {r m : ℕ}
    (X : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1))
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (c : Fin (r + 1) → Item5InputComponent)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2)) :
    D.loc = .sine ∧ 0 < j ∨ ∀ i, parentOrientations X j d owner z c i = none := by
  by_cases h : D.loc = .sine ∧ 0 < j
  · exact Or.inl h
  · refine Or.inr fun i => ?_
    have hn : ¬ (D.loc = .sine ∧ j ≠ 0 ∧ ((item5AllocationSlots owner i).map (z i).2) = []) :=
      fun hp => h ⟨hp.1, Nat.pos_of_ne_zero hp.2.1⟩
    have hi : c i = .regular := by
      simpa only [Item5CenteredState.selection, ite_eq_right hn, Finset.mem_singleton] using hc i
    unfold parentOrientations
    rw [hi]
    rfl

/-- The integrated parent factor on the rooted positions has the same
normalizer as the original scalar row. This identity works for the
selected child, line and cofactor on the same label carrier. -/
theorem parentMass_eq_integrated {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (u : Pt) (v : Item5VacuumRootedLabel d m) (κ : ℝ) :
    let a := d.family
    let q := vacuumPairs d
    let h := v.2.1.1
    let s := infraredScale D.shell j
    let L := parentOrientations X j d v.1 v.2.2.1 v.2.1.2.1
    let y := fun i => (v.2.2.1 i).1
    let pos := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (v.1 0) d.vacuumPivot).symm
      (y, v.2.2.2)).val
    let α i := (jetKernelOneStepRelativeOccurrence a d.vacuumPivot y i).1
    let B (i : Fin q) := Fin.castAdd _ (Fin.castAdd q i)
    let W (i : Fin q) := Fin.castAdd _ (Fin.natAdd q i)
    let Cov (g : JetKernelOneStepPairingData D.p) : Matrix (Fin q) (Fin q) ℂ := fun i k =>
      sineWickCovariance g.value (wickSineAxis L (B i)) (wickSineAxis L (W k))
        (α (B i), (pos (B i)).2) (α (W k), (pos (W k)).2)
    let channel := ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor a h t (Cov (X.paired j)) (Cov (Y.paired j)) v.2.1.2.2
    parentMass X Y j d u v κ = ‖parentNormalizer d v.1‖ₑ *
      ENNReal.ofReal (‖channel‖ * ∏ i, Real.exp (κ * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (Prod.snd ∘ pos) i).1 (wickLineSites h.2.val (Prod.snd ∘ pos) i).2)) := by
  intro a q h s L y pos α B W Cov channel
  have hl : Prod.fst ∘ pos = α := by
    funext i
    have he := jetKernelOneStepSpatialEquiv_symm_occurrence a (v.1 0) d.vacuumPivot y v.2.2.2 i
    have hp := congrArg (fun p : JetLeg × Pt => p.1) he
    exact hp
  let O i := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component
    (fun k : Fin (j + 1) => X.history k.val) (X.source j)
    ((item5AllocationSlots v.1 i).map (v.2.2.1 i).2) (v.2.1.2.1 i)) i pos).1
  have hO : O = L := by
    funext i
    exact item5_centeredChild_orientation_of_labels_eq a d.mask _ i _ _ hl
  have hcov (g : JetKernelOneStepPairingData D.p) : item5CenteredCovariance g.value O pos = Cov g := by
    rw [hO]
    funext i k
    change sineWickCovariance g.value (wickSineAxis L (B i)) (wickSineAxis L (W k))
      (pos (B i)) (pos (W k)) = _
    have hB : (pos (B i)).1 = α (B i) := congrFun hl (B i)
    have hW : (pos (W k)).1 = α (W k) := congrFun hl (W k)
    unfold Cov
    rw [← hB, ← hW]
  have hf := item5VacuumRootedLabelEquiv_symm_norm_wickFactor_mul_weight_eq (j := j)
    d u v (fun i => X.history i.val) (fun i => Y.history i.val) (X.source j) (Y.source j)
    (X.paired j) (Y.paired j) κ s
  let out := (item5VacuumRootedLabelEquiv d u).symm v
  let l (i : _) : JetLeg := (Fin.cast d.vacuum i).elim0
  let x (i : _) : Pt := (Fin.cast d.vacuum i).elim0
  let n := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i k => jetKernelOneStepColorRepresentative (d.color i k))) .external
  let weight (p : Fin (q + q + n) → JetLeg × Pt) :=
    ∏ i, Real.exp (κ * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (Prod.snd ∘ p) i).1 (wickLineSites h.2.val (Prod.snd ∘ p) i).2)
  change ‖out.2.wickFactor (D := D) (j := j) (fun i => X.history i.val) (fun i => Y.history i.val)
      (X.source j) (Y.source j) d.mask (X.paired j).value (Y.paired j).value l x‖ *
      weight (jetKernelOneStepOccurrences out.2.2.2.1 l x) =
    ‖parentNormalizer d v.1‖ * (‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor a h t (item5CenteredCovariance (X.paired j).value O pos)
        (item5CenteredCovariance (Y.paired j).value O pos) v.2.1.2.2‖ * weight pos) at hf
  rw [hcov, hcov] at hf
  change ENNReal.ofReal (_ * weight (jetKernelOneStepOccurrences out.2.2.2.1 l x)) =
    ‖parentNormalizer d v.1‖ₑ * ENNReal.ofReal (‖channel‖ * weight pos)
  rw [hf, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]

/-- At an actual chronological shell switch, sum both types of fresh
covariance marks on the complete vacuum history over all free pivots.
The line and entry differences are paid from the same relative budget. -/
theorem parentMass_covariance_tsum_le_of_shell {r m : ℕ}
    (X Y : Item5PrescribedExpansion D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (c : Fin (r + 1) → Item5InputComponent)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2))
    {κ c₁ cΓ M changeCost U activity : ℝ} (hκ : 0 ≤ κ)
    (hX : D.item5ShellControl j (X.oldPair j) (κ * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) (κ * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hXY : X.RelativePairing Y j (κ * Real.sqrt (Real.sqrt 2)) c₁ cΓ M changeCost)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hd : 0 ≤ changeCost) (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hU : 1 ≤ U)
    (hUX : ‖1 + (X.history j).2‖ ≤ U) (hUY : ‖1 + (Y.history j).2‖ ≤ U)
    (hact : ‖1 + (Y.history j).2‖ * changeCost + ‖(Y.history j).2 - (X.history j).2‖ ≤ activity)
    (u : Pt) :
    let old := X.toPrimitive.replaceBefore Y.toPrimitive j
    let new := X.toPrimitive.replaceBefore Y.toPrimitive (j + 1)
    let P := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let q := vacuumPairs d
    let s := infraredScale D.shell j
    let L := parentOrientations old j d owner z c
    let α i := (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) i).1
    let B (i : Fin q) := Fin.castAdd _ (Fin.castAdd q i)
    let W (i : Fin q) := Fin.castAdd _ (Fin.natAdd q i)
    let Mark := Fin h.1.val.toList.length ⊕
      (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length))
    (∑' x : P, ∑ k : Mark,
      parentMass old new j d u ⟨owner, ⟨h, c, .inr k⟩, z, x⟩ κ) ≤
      ‖parentNormalizer d owner‖ₑ *
      ENNReal.ofReal (activity * ((r : ℝ) + (q - r : ℕ) ^ 2) *
        ((U * (c₁ / s)) ^ r * (U * (cΓ * s)) ^ (q - r)) *
        ((∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (B i)) (α (B i))) *
          ∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (W i)) (α (W i)))) := by
  intro old new P q s L α B W Mark
  have haxes : D.loc = .sine ∧ 0 < j ∨
      (∀ i : Fin q, (wickSineAxis L ∘ B) i = none) ∧
      (∀ i : Fin q, (wickSineAxis L ∘ W) i = none) := by
    refine (parentOrientations_none_of_selected old j d owner z c hc).imp_right fun hn => ?_
    have hL (i) : L i = none := hn i
    exact ⟨fun i => by simp only [Function.comp_apply, wickSineAxis, hL, Option.bind_none],
      fun i => by simp only [Function.comp_apply, wickSineAxis, hL, Option.bind_none]⟩
  have hsum := X.integratedCovarianceBirth_rooted_tsum_le_of_shell Y j hκ hX hY hXY
    hζX hζY hd h₁ hΓ hM hU hUX hUY hact d.family h (owner 0) d.vacuumPivot
    (fun i => (z i).1) (wickSineAxis L ∘ B) (wickSineAxis L ∘ W) (α ∘ B) (α ∘ W) haxes
  have hOld : old.paired j = X.toPrimitive.paired j := ite_eq_right (Nat.lt_irrefl j)
  have hNew : new.paired j = Y.toPrimitive.paired j := ite_eq_left (Nat.lt_succ_self j)
  let pos (x : P) := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt)
    d.family (owner 0) d.vacuumPivot).symm (fun i => (z i).1, x)).val
  let Cov (g : JetKernelOneStepPairingData D.p) (x : P) : Matrix (Fin q) (Fin q) ℂ :=
    fun i k => sineWickCovariance g.value (wickSineAxis L (B i)) (wickSineAxis L (W k))
      (α (B i), (pos x (B i)).2) (α (W k), (pos x (W k)).2)
  let price (x : P) := ∏ i, Real.exp (κ * conditionalRGScaledEdgeLength s
    (wickLineSites h.2.val (Prod.snd ∘ pos x) i).1 (wickLineSites h.2.val (Prod.snd ∘ pos x) i).2)
  let row (x : P) (k : Mark) := ENNReal.ofReal
    (‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor d.family h t (Cov (X.toPrimitive.paired j) x)
        (Cov (Y.toPrimitive.paired j) x) (.inr k)‖ * price x)
  have hpoint (x : P) (k : Mark) :
      parentMass old new j d u ⟨owner, ⟨h, c, .inr k⟩, z, x⟩ κ =
        ‖parentNormalizer d owner‖ₑ * row x k := by
    have hrow := parentMass_eq_integrated old new j d u ⟨owner, ⟨h, c, .inr k⟩, z, x⟩ κ
    change _ = ‖parentNormalizer d owner‖ₑ * ENNReal.ofReal
      (‖∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor d.family h t (Cov (old.paired j) x)
          (Cov (new.paired j) x) (.inr k)‖ * price x) at hrow
    rw [hOld, hNew] at hrow
    exact hrow
  change (∑' x : P, ∑ k : Mark, row x k) ≤ _ at hsum
  simp_rw [hpoint, ← Finset.mul_sum, ENNReal.tsum_mul_left]
  exact mul_le_mul_right hsum _

end Item5VacuumRootedLabel

end TiltedIsing.Impl.RG.Packet3
