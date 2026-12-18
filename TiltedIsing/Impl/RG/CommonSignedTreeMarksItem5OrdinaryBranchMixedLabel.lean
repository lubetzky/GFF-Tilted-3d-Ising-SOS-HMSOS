-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchLabelPlacement
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchChildActivity

import Mathlib.Tactic

/-! # The actual inherited mixed sine cutoff at a complete label -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The position sum of an actual inherited row in each fixed color
label is bounded by the selected regular predecessor and the actual
local or regular siblings. The tag remains at its supplied location. -/
theorem item5_ordinaryInheritedSineBranch_tagged_labelPlacement_le_of_regularMass
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) {r q n j : ℕ}
    (hD : D.loc = .sine) (hh : X.history (j + 1) = Y.history (j + 1))
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k root : Fin (r + 1))
    (hdegree : ∀ i, 2 ≤ (a.words i).length)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) (pin : Fin n)
    (hp : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ c₁ cΓ M b : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (S : SineBranchShellControl (X.paired (j + 1)) (κ + τ) (infraredScale D.shell (j + 1)) c₁ cΓ M)
    (α : Fin (q + q + n) → JetLeg) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let H : Hist (j + 1) := fun i => X.history i.val
    let H' : Hist (j + 1) := fun i => Y.history i.val
    let g := (X.paired (j + 1)).value
    let ζ := 1 + KernelChart.z H
    let keep (p i : Fin (r + 1)) (ts : List (Option ℕ)) := i = p → ∃ u ∈ ts, u ∈ tags
    let A p i :=
      X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep p i) k i
    let B (p i : Fin (r + 1)) :=
      let l := α ∘ (a.words i).get
      if mask i l then X.inheritedSineLabelSlice Y j F κ τ S.radius (keep p i) k i (c i) _ l else 0
    ζ ≠ 0 →
    (∀ p i, Item5OrdinaryRow.mass (A p i) κ b s s < ⊤) →
      (∑' u : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
        let z := u.val
        let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
        let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
        let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z
        if Prod.fst ∘ z = α then
          ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
            (addr.addressChildren (D := D) H H' (X.source (j + 1)) (Y.source (j + 1)) mask g g l v
              (X.addressRemainder (j + 1)) (Y.addressRemainder (j + 1)) (X.addressRemainderChange Y (j + 1))).cutoffMass
                F (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags))
        else 0) ≤
      ∑ p, ENNReal.ofReal
        (‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
          ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r) *
          ∏ i, ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ * B p i) := by
  intro s t H H' g ζ keep A B hζ hA
  let L i := (item5CenteredChild a mask
    ((Item5CenteredState.localState D).component H (X.source (j + 1)) [] (c i))
    i (fun u => (α u, 0))).1
  let P := wickSinePivot L pivot
  let V (p i : Fin (r + 1))
      (y : {y : Fin (a.words i).length → JetLeg × Pt // (y (P i)).2 = 0}) :=
    (if Prod.fst ∘ y.val = α ∘ (a.words i).get then
      X.ordinaryPinnedBranchInput Y (j + 1) F κ τ (keep p i) a mask c k i α y.val else 0).toReal
  let cost i := (L i).elim 1 (fun _ => S.radius)
  let N i := ‖ζ⁻¹ ^ ((a.words i).length / 2)‖
  have hchild (p i : Fin (r + 1)) :
      Summable (V p i) ∧ cost i * (∑' y, V p i y) ≤ N i * B p i := by
    exact X.ordinaryPinnedBranchInput_sine_activity_of_regularMass Y j hD
      F κ τ b S.radius hb S.radius_nonneg (keep p i) a mask c k i (hdegree i) pivot α hh hζ (hA p i)
  have hpos (i : Fin (r + 1)) : 0 ≤ cost i := by
    unfold cost
    cases L i <;> simp [S.radius_nonneg]
  let G := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
    ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r)
  have hG : 0 ≤ G := by unfold G; positivity [S.shell.gram_pos, S.shell.line_pos, S.shell.scale_pos]
  have hout := item5_ordinaryInheritedBranch_tagged_labelPlacement_le_of_summable
    X Y (Nat.succ_ne_zero j) hh a h mask c k root pivot pin hp F tags hκ hτ S α
      (fun p i => (hchild p i).1)
  refine hout.trans ?_
  change (∑ p, ENNReal.ofReal (G * ∏ i, cost i * (∑' y, V p i y))) ≤
    ∑ p, ENNReal.ofReal (G * ∏ i, N i * B p i)
  apply Finset.sum_le_sum
  intro p _
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hG
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hpos i) (tsum_nonneg (fun _ => ENNReal.toReal_nonneg)))
    (fun i _ => (hchild p i).2)

end TiltedIsing.Impl.RG.Packet3
