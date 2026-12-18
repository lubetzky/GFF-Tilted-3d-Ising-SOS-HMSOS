-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchJetWeight
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryArityPlacement

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponentRows
import Mathlib.Tactic

/-! # Reindexing the actual ordinary branch at each complete label -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private noncomputable def item5WickAnchorEquiv {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (p : Fin n) (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hp : (a.words root).get (pivot root) = Fin.natAdd (q + q) p) :
    {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) p)).2 = 0} ≃
      JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot ×
        {x : Fin (r + 1) → Pt // x root = 0} :=
  (Equiv.subtypeEquivRight (p := fun z : Fin (q + q + n) → JetLeg × Pt =>
    (z (Fin.natAdd (q + q) p)).2 = 0) (q := fun z =>
    (z ((a.words root).get (pivot root))).2 = 0) (fun z => by rw [hp])).trans
      (jetKernelOneStepSpatialEquiv a root pivot)

/-- At a fixed complete label the cut row in the arity sum uses the
retained pivot of its color datum. A moved child uses its fixed slot
as the relative pivot and leaves the retained pin unchanged. -/
theorem item5_ordinaryInheritedBranch_tagged_labelPlacement_le_of_summable
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) {r q n j : ℕ}
    (hj : j ≠ 0) (hh : X.history j = Y.history j)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) (pin : Fin n)
    (hp : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (S : SineBranchShellControl (X.paired j) (κ + τ) (infraredScale D.shell j) c₁ cΓ M)
    (α : Fin (q + q + n) → JetLeg) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let H : Hist j := fun i => X.history i.val
    let H' : Hist j := fun i => Y.history i.val
    let g := (X.paired j).value
    let L i := (item5CenteredChild a mask
      ((Item5CenteredState.localState D).component H (X.source j) [] (c i)) i (fun j => (α j, 0))).1
    let P := wickSinePivot L pivot
    let A (p i : Fin (r + 1))
        (y : {y : Fin (a.words i).length → JetLeg × Pt // (y (P i)).2 = 0}) :=
      (if Prod.fst ∘ y.val = α ∘ (a.words i).get then
        X.ordinaryPinnedBranchInput Y j F κ τ (fun ts => i = p → ∃ u ∈ ts, u ∈ tags)
          a mask c k i α y.val else 0).toReal
    (∀ p i, Summable (A p i)) →
      (∑' u : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
        let z := u.val
        let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
        let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
        let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z
        if Prod.fst ∘ z = α then
          ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
            (addr.addressChildren (D := D) H H' (X.source j) (Y.source j) mask g g l v
              (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass
                F (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags))
        else 0) ≤
      ∑ p, ENNReal.ofReal
        (‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
          ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r) *
          ∏ i, (L i).elim 1 (fun _ => S.radius) * (∑' y, A p i y)) := by
  intro s t H H' g L P A hA
  let ep := item5WickAnchorEquiv a pin root P (wickSinePivot_get_of_retained a L pivot root pin hp)
  rw [← ep.symm.tsum_eq]
  exact item5_ordinaryInheritedBranch_tagged_outputJet_le_of_summable
    X Y hj hh a h mask c k root P F tags hκ hτ S α hA

end TiltedIsing.Impl.RG.Packet3
