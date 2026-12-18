-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedUnaryPinned
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedBranch

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedPlacement
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponentBudget
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import Mathlib.Tactic

/-! # Whole ordinary unary estimate on the unchanged cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

private theorem ordinaryUnchangedUnaryColor_pretrim_le {D : KernelChart} (X : Item5PrimitivePrefix D)
    (j : ℕ) (hj : j ≠ 0) (F : Item5Cutoff) {κ c₁ cΓ : ℝ} (hκ : 0 ≤ κ)
    (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (hζ : 1 + (X.history j).2 ≠ 0)
    (S : JetKernelTreeShellControl (X.paired j) κ (infraredScale D.shell j) c₁ cΓ)
    (d : JetKernelOneStepCanonicalSelfIndex) (pin : Fin d.datum.external) :
    let s := infraredScale D.shell j
    let R (r : Item5OrdinaryRow) := X.ordinaryUnchangedUnaryInput j F τ keep (r.1 + 1) r.2.1 r.2.2.val
    (∑' l : Fin d.datum.external → JetLeg,
      ∑' x : {x : Fin d.datum.external → Pt // x pin = 0},
        ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) *
          X.ordinaryUnchangedUnaryColorRow F j τ keep d l x.val) ≤
      ENNReal.ofReal (‖jetKernelOneStepDatumNormalization d.datum.family‖ *
        (cΓ * s) ^ d.datum.pairs * ‖(1 + (X.history j).2)⁻¹ ^ ((d.1 + 2) / 2)‖) *
          ∑' l : Fin (d.1 + 2) → JetLeg,
            if d.datum.mask 0 (l ∘ Fin.cast (d.datum.length 0)) then
              Item5OrdinaryRow.slice R κ s (n := d.1 + 1) l else 0 := by
  intro s R
  let a := d.datum
  let H : Hist j := fun i => X.history i.val
  let g := (X.paired j).value
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let W (l : Fin a.external → JetLeg) (x : Fin a.external → Pt) :=
    ENNReal.ofReal ((s / 2) ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))
  have hplace := sum_ordinaryUnchanged_le_placement (D := D) H (X.source j) a.mask g pin
    (X.addressRemainder j) (fun x => (F.1.lattice j).internalAt x a.pairs)
    (Item5CenteredState.selection D j) F w W
  refine hplace.trans ?_
  let I := ChannelIx a.family
  by_cases hExists : Nonempty I
  · obtain ⟨h⟩ := hExists
    have hI := unaryChannel_subsingleton a.family
    rw [Finset.sum_eq_single h]
    · let E := {z : Fin (a.pairs + a.pairs + a.external) → JetLeg × Pt //
          (z (Fin.natAdd (a.pairs + a.pairs) pin)).2 = 0}
      let Cs := Finset.univ.pi (fun _ : Fin 1 => Item5CenteredState.selection D j [])
      let f (z : E) (c : (i : Fin 1) → i ∈ Finset.univ → Item5InputComponent) :=
        let l := Prod.fst ∘ z.val ∘ Fin.natAdd (a.pairs + a.pairs)
        let x := Prod.snd ∘ z.val ∘ Fin.natAdd (a.pairs + a.pairs)
        let addr : Item5CenteredUnmarkedAddress a.family [] :=
          ⟨fun u => u.elim0, h, z.val ∘ Fin.castAdd a.external, c⟩
        (addr.addressChildren (D := D) H (X.source j) a.mask g l x
          (X.addressRemainder j)).cutoffMass F w
      let G (z : E) := W (Prod.fst ∘ z.val ∘ Fin.natAdd (a.pairs + a.pairs))
        (Prod.snd ∘ z.val ∘ Fin.natAdd (a.pairs + a.pairs))
      change (∑ c ∈ Cs, ∑' z : E, G z * f z c) ≤ _
      have hdeg : 2 < (a.family.words 0).length := by
        have ht := a.total_degree
        simp only [Fin.sum_univ_one] at ht
        rw [a.length]
        have hq : 0 < a.pairs := d.pairs_pos
        have hn : 2 ≤ a.external := a.nonconstant
        omega
      calc
        _ = ∑' z : E, G z * ∑ c ∈ Cs, f z c := by
          simp only [Finset.mul_sum]
          exact (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
        _ ≤ _ := X.ordinaryUnchangedUnary_completePlacement_le j hj F hκ τ keep
          a.family (a.length 0) hdeg h pin a.mask hζ S
    · intro h' _ hn
      exact (hn (hI.allEq _ _)).elim
    · simp
  · let empty : IsEmpty I := not_nonempty_iff.mp hExists
    rw [Finset.sum_of_isEmpty]
    exact bot_le

/-- The full unchanged unary term on the original cutoff is controlled
by the earlier ordinary mass and the selected prescribed local input.
The color count uses the unmodified incoming normalizer. -/
theorem ordinaryUnchangedWickMassAtArity_zero_le_of_shellControl
    {D : KernelChart} (X : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ) (hj : j ≠ 0)
    {κ b c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (τ : ℝ)
    (keep : List (Option ℕ) → Prop)
    (g : JetKernelOneStepPairingData D.p)
    (S : JetKernelTreeShellControl g κ (infraredScale D.shell j) c₁ cΓ)
    (hp : X.paired j = rescalePairing g (1 + (X.history j).2))
    (hζ : 1 + (X.history j).2 ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖1 + (X.history j).2‖) + Real.sqrt cΓ / b ≤ 4 / 5) :
    let s := infraredScale D.shell j
    let H : Hist j := fun i => X.history i.val
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let R (r : Item5OrdinaryRow) := (X.addressRemainder j r.slot).cutoffMass F w
    X.ordinaryUnchangedWickMassAtArity F j 0 κ b τ keep ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) *
        (Item5OrdinaryRow.mass R κ b s s +
          if keep [some j] then wickJoinedNormAt (D.item5OrdinaryUnaryOldLocal H) κ b s else 0) := by
  intro s H w R
  let ζ := 1 + (X.history j).2
  let A (r : Item5OrdinaryRow) := X.ordinaryUnchangedUnaryInput j F τ keep (r.1 + 1) r.2.1 r.2.2.val
  have S' : JetKernelTreeShellControl (X.paired j) κ s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) :=
    hp.symm ▸ rescalePairing_shellControl S ζ ‖ζ‖ (norm_pos_iff.mpr hζ) le_rfl
  refine (X.ordinaryUnchangedWickMassAtArity_zero_le_of_pinnedMass F j hb S.gram_pos τ keep ζ hζ hreserve
    A (X.ordinaryUnchangedUnaryColor_pretrim_le j hj F hκ τ keep hζ S')).trans_eq ?_
  congr 1
  let L (v : Item5OrdinaryRow) := if keep [some j] then ‖v.read (D.item5OrdinaryUnaryOldLocal H)‖ₑ else 0
  have he : Item5OrdinaryRow.mass A κ b s s = Item5OrdinaryRow.mass R κ b s s +
      Item5OrdinaryRow.mass L κ b s s :=
    Item5OrdinaryRow.mass_add R L κ b s s
  refine he.trans (congrArg (fun l => Item5OrdinaryRow.mass R κ b s s + l) ?_)
  by_cases h : keep [some j]
  · simpa only [L, h, ite_true] using
      Item5OrdinaryRow.mass_read D.p (D.item5OrdinaryUnaryOldLocal H) κ b s
  · simp [L, h, Item5OrdinaryRow.mass]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
