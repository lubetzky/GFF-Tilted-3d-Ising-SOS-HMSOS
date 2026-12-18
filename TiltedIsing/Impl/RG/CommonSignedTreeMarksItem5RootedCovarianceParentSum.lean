-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceParent
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceChannel

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentGate
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredBirth
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredFibreIdentity

/-! # Joint tree-line and cofactor price on the chronological birth columns -/

public section

open Classical MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- Sum the actual parent factors over all covariance marks and all
relative child placements. The two cursors retain their own recursive
children. This estimate uses only their current-shell paired tables
and the ordinary shell controls of the two prescribed expansions. -/
theorem rootedBirthFactor_tsum_le_of_selected
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (z : (i : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2))
    {κ τ b t c₁ cΓ M relativeChange U activity : ℝ} (hκ : 0 ≤ κ + τ)
    (hX : D.item5ShellControl j (X.oldPair j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hXY : X.RelativePairing Y j ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M relativeChange)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hd : 0 ≤ relativeChange) (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hU : 1 ≤ U)
    (hUX : ‖1 + (X.history j).2‖ ≤ U) (hUY : ‖1 + (Y.history j).2‖ ≤ U)
    (hact : ‖1 + (Y.history j).2‖ * relativeChange + ‖(Y.history j).2 - (X.history j).2‖ ≤ activity) :
    let old := X.toPrimitive.replaceBefore Y.toPrimitive j
    let new := X.toPrimitive.replaceBefore Y.toPrimitive (j + 1)
    let s := infraredScale D.shell j
    let P := {x : Fin (r + 2) → Pt // x (owner 0) = 0}
    let Mark := Fin h.1.val.toList.length ⊕
      (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length))
    let a := d.family
    let α i := (jetKernelOneStepRelativeOccurrence a pivot (fun i => (z i).1) i).1
    let L i := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component
      (fun k : Fin (j + 1) => X.history k.val) (X.source j)
      ((item5AllocationSlots owner i).map (z i).2) (c i)) i (fun i => (α i, 0))).1
    let B : Fin d.pairs → Fin (d.pairs + d.pairs + d.external) :=
      fun i => Fin.castAdd d.external (Fin.castAdd d.pairs i)
    let W : Fin d.pairs → Fin (d.pairs + d.pairs + d.external) :=
      fun i => Fin.castAdd d.external (Fin.natAdd d.pairs i)
    let A : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a *
      ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let E := ENNReal.ofReal (b ^ d.external / d.external.factorial *
      t ^ (-engineeringDimension d.external (m + 1)) *
      t ^ jetWordOrder (α ∘ Fin.natAdd (d.pairs + d.pairs)))
    ∀ u : Pt, (∑' x : P, ∑ k : Mark,
        rootedBranchFactor old new j d pivot ⟨π, owner, h, ⟨c, .inr k⟩, z, x⟩ κ b t τ u) ≤
      ((d.external.factorial : ENNReal)⁻¹ * E * ‖A‖ₑ) *
        ENNReal.ofReal (activity * (((r + 1 : ℕ) : ℝ) + (d.pairs - (r + 1) : ℕ) ^ 2) *
          ((U * (c₁ / s)) ^ (r + 1) * (U * (cΓ * s)) ^ (d.pairs - (r + 1))) *
          ((∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (B i)) (α (B i))) *
            ∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (W i)) (α (W i)))) := by
  intro old new s P Mark a α L B W A E u
  let y := fun i => (z i).1
  let p (x : P) := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (owner 0) pivot).symm
    (y, x)).val
  let G (Z : Item5PrescribedExpansion D) (x : P) : Matrix (Fin d.pairs) (Fin d.pairs) ℂ :=
    fun i k => sineWickCovariance (Z.toPrimitive.paired j).value
      (wickSineAxis L (B i)) (wickSineAxis L (W k)) (α (B i), (p x (B i)).2) (α (W k), (p x (W k)).2)
  let weight (x : P) := ∏ i, Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
    (wickLineSites h.2.val (Prod.snd ∘ p x) i).1 (wickLineSites h.2.val (Prod.snd ∘ p x) i).2)
  let row (x : P) (k : Mark) := ENNReal.ofReal
    (‖∫ v in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor a h v (G X x) (G Y x) (.inr k)‖ * weight x)
  have haxes := inheritedComponent_axes_of_selected d pivot owner c z
    (fun k : Fin (j + 1) => X.history k.val) (X.source j) α hc
  have hnone (hi : ∀ i, L i = none) (l : Fin (d.pairs + d.pairs + d.external)) :
      @wickSineAxis (r + 1) d.pairs d.external a L l = none := by
    let slot := a.wordSlotsEquiv.symm l
    change (L slot.1).bind _ = none
    rw [hi slot.1]
    rfl
  have haxes' : D.loc = .sine ∧ 0 < j ∨
      (∀ i : Fin d.pairs, (wickSineAxis L ∘ B) i = none) ∧
      (∀ i : Fin d.pairs, (wickSineAxis L ∘ W) i = none) :=
    haxes.imp_right fun hi => ⟨fun i => hnone hi (B i), fun i => hnone hi (W i)⟩
  have hsum := X.integratedCovarianceBirth_rooted_tsum_le_of_shell Y j hκ hX hY hXY
    hζX hζY hd h₁ hΓ hM hU hUX hUY hact a h (owner 0) pivot y
    (wickSineAxis L ∘ B) (wickSineAxis L ∘ W) (α ∘ B) (α ∘ W) haxes'
  let H : Hist j := fun k => old.history k.val
  let L₀ i := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
    (old.source j) ((item5AllocationSlots owner i).map (z i).2) (c i)) i (fun i => (α i, 0))).1
  have hL : L₀ = L := by
    funext i
    exact item5_centeredChild_orientation_congr a d.mask _ _ i _
      (Item5CenteredState.component_slopeTag_eq _ _ _ _ _ _ _ _)
  have hOld : old.paired j = X.toPrimitive.paired j := ite_eq_right (Nat.lt_irrefl j)
  have hNew : new.paired j = Y.toPrimitive.paired j := ite_eq_left (Nat.lt_succ_self j)
  have hG (Z : Item5PrescribedExpansion D) (x : P) :
      item5CenteredCovariance (Z.toPrimitive.paired j).value L₀ (p x) = G Z x := by
    rw [hL]
    have hlabel (i : Fin (d.pairs + d.pairs + d.external)) : (p x i).1 = α i := by
      have hh := congrArg (fun l : JetLeg × Pt => l.1)
        (jetKernelOneStepSpatialEquiv_symm_occurrence a (owner 0) pivot y x i)
      exact hh
    funext i k
    change sineWickCovariance (Z.toPrimitive.paired j).value (wickSineAxis L (B i))
      (wickSineAxis L (W k)) (p x (B i)) (p x (W k)) = _
    unfold G
    rw [← hlabel (B i), ← hlabel (W k)]
  let K := (d.external.factorial : ENNReal)⁻¹ * E * ‖A‖ₑ
  have hpoint (x : P) (k : Mark) :
      rootedBranchFactor old new j d pivot ⟨π, owner, h, ⟨c, .inr k⟩, z, x⟩ κ b t τ u =
        K * row x k := by
    have hc := rootedBranchFactor_eq_integratedCovariance old new j d pivot π owner h c k z x κ τ b t u
    dsimp only at hc
    change rootedBranchFactor old new j d pivot ⟨π, owner, h, ⟨c, .inr k⟩, z, x⟩ κ b t τ u =
      K * ENNReal.ofReal (‖∫ v in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor a h v (item5CenteredCovariance (old.paired j).value L₀ (p x))
          (item5CenteredCovariance (new.paired j).value L₀ (p x)) (.inr k)‖ * weight x) at hc
    rw [hOld, hNew, hG, hG] at hc
    exact hc
  simp_rw [hpoint, ← Finset.mul_sum, ENNReal.tsum_mul_left]
  exact mul_le_mul_right hsum K

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
