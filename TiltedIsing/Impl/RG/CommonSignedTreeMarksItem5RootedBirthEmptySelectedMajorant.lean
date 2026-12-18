-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptyLabelBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthLocalSlice

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedInitialPath

/-! # Recenter the empty selected birth onto its fixed child word -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The local difference and old-predecessor ratio request on the
relative field word of an empty allocation. All segment weights belong
to the actual predecessor. -/
noncomputable def emptyBirthRelativeMass {D : KernelChart} {j r q n : ℕ}
    (X : Item5PrimitivePrefix D) (H K : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (i : Fin (r + 1)) (kind : Item5InputComponent)
    (α : Fin (q + q + n) → JetLeg) (x : Fin (a.words i).length → Pt)
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) : ENNReal :=
  let t := (a.words i).length
  let l := α ∘ (a.words i).get
  let s := infraredScale D.shell j
  let V := Item5CenteredState.localState D
  let z := item5CentresForChild a i α (fun k => (l k, x k))
  let L := if keep [] then
    ‖(item5CenteredChild a mask (V.component K Γ' [] kind) i z).2 -
      (item5CenteredChild a mask (V.component H Γ [] kind) i z).2‖ₑ else 0
  let ζ := 1 + KernelChart.z H
  let R := ENNReal.ofReal (18 * ‖KernelChart.z K - KernelChart.z H‖) *
    ENNReal.ofReal ((17 / 16 : ℝ) ^ t) * ‖ζ⁻¹ ^ (t / 2)‖ₑ
  let A := (X.addressRemainder j ⟨[], t, l, x⟩).cutoffMass F
    (Item5AddressFamily.allSegmentsWeight D τ keep)
  ENNReal.ofReal (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
    (L + if kind = .regular ∧ mask i l then R * A else 0)

/-- Replace the positions of the actual empty selected request by their
relative configuration at the allocated field pivot. The sheaf of other
child labels is irrelevant for this comparison. -/
theorem rootedRequestMass_emptyBirthSelected_env_of_relativeMass
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hi : item5AllocationSlots v.2.1 k = [])
    (α : Fin (d.pairs + d.pairs + d.external) → JetLeg)
    (hα : α ∘ (d.family.words k).get = Prod.fst ∘ (v.2.2.2.2.1 k).1.val)
    (F : Item5Cutoff) (κ τ g : ℝ) (hg : 0 ≤ g) (keep : List (Option ℕ) → Prop) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun i => Y.history i.val
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let s := infraredScale D.shell j
    let l := α ∘ (d.family.words k).get
    let e := ENNReal.ofReal (g * s ^ jetWordOrder l)
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    Env (fun u p => e * rootedRequestMass X Y j d pivot v F κ τ k keep u p)
      (ENNReal.ofReal g * emptyBirthRelativeMass X H K (X.source j) (Y.source j)
        d.family d.mask k (v.2.2.2.1.1 k) α (Prod.snd ∘ (v.2.2.2.2.1 k).1.val) F κ τ keep) := by
  intro X Y H K ζ ξ s l e hζ hξ hmax
  refine (rootedRequestMass_emptyBirthSelected_env_of_ratioBounds P Q j d pivot v k hk hi
    F κ τ keep e hζ hξ hmax).of_le (fun _ _ => le_rfl) ?_
  let a := d.family
  let c := v.2.2.2.1.1 k
  let y := (v.2.2.2.2.1 k).1.val
  let x := Prod.snd ∘ y
  let t := (a.words k).length
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let S := rootedChildSlot d pivot v k 0
  let A : Item5RemainderSlot := ⟨[], t, l, x⟩
  let p := (item5PinnedBranchEquiv a pivot v.2.1 0).symm v.2.2.2.2
  let base := item5BranchAbsolutePivot 0 v.2.2.2.2.1 v.2.2.2.2.2 k
  let z := item5CentresForChild a k α (fun h => (l h, x h))
  have hS : S = A.translateSources base := by
    change item5RootedBranchChildRequest a pivot v.2.1 0 v.2.2.2.2.1 v.2.2.2.2.2 k =
      A.translateSources base
    unfold item5RootedBranchChildRequest
    rw [hi, List.map_nil]
    change (Item5RemainderSlot.mk [] t (Prod.fst ∘ y) x).translateSources base = _
    exact congrArg (fun l' : Fin t → JetLeg =>
      (Item5RemainderSlot.mk [] t l' x).translateSources base) hα.symm
  have hword : S.word = [] := by rw [hS]; rfl
  have hlegs : S.legs = l := by
    change Prod.fst ∘ y = l
    exact hα.symm
  have hrec : (X.addressRemainder j S).cutoffMass F w =
      (X.addressRemainder j A).cutoffMass F w := by
    rw [hS]
    exact X.addressRemainder_ordinary_recenter j F τ keep l x base
  have hcover : wickSpatialLength (wickSpatialSites s S.endpointPositions) =
      wickSpatialLength (wickSpatialSites s x) := by
    rw [hS]
    change wickSpatialLength (wickSpatialSites s
      (Item5RemainderSlot.mk [] t l (fun h => x h + base)).endpointPositions) = _
    rw [Item5RemainderSlot.endpointPositions_nil]
    exact wickSpatialLength_sites_translate s x base
  have hz : p.1 ∘ (a.words k).get =
      (fun h => ((z h).1, (z h).2 + base)) ∘ (a.words k).get := by
    funext h
    change p.1 ((a.words k).get h) = ((z ((a.words k).get h)).1, (z ((a.words k).get h)).2 + base)
    rw [item5PinnedBranchEquiv_symm_word]
    change ((y h).1, (y h).2 + base) = ((z ((a.words k).get h)).1, (z ((a.words k).get h)).2 + base)
    apply Prod.ext (congrFun hα h).symm
    have hpos : (z ((a.words k).get h)).2 = x h :=
      @item5CentresForChild_word (r + 1) d.pairs d.external a k α (fun h => (l h, x h)) h
    exact congrArg (fun p : Pt => p + base) hpos.symm
  let V := Item5CenteredState.localState D
  let value (J : Hist j) Γ (q : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt) :=
    (item5CenteredChild a d.mask (V.component J Γ [] c) k q).2
  have hv (J : Hist j) Γ :
      rootedSiblingLocal D J Γ d pivot v k 0 = value J Γ (fun h => ((z h).1, (z h).2 + base)) := by
    change (item5CenteredChild a d.mask (V.component J Γ S.word c) k p.1).2 = _
    rw [hword]
    exact congrArg Prod.snd (item5CenteredChild_eq_of_wordSlots a d.mask _ k hz)
  change e * ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions))) *
    ((if keep [] then ‖rootedSiblingLocal D K (Y.source j) d pivot v k 0 -
       rootedSiblingLocal D H (X.source j) d pivot v k 0‖ₑ else 0) +
      if c = .regular ∧ d.mask k S.legs then
        ENNReal.ofReal (18 * ‖ξ - ζ‖) * ENNReal.ofReal ((17 / 16 : ℝ) ^ t) * ‖ζ⁻¹ ^ (t / 2)‖ₑ *
          (X.addressRemainder j S).cutoffMass F w else 0) ≤ _
  rw [hv K (Y.source j), hv H (X.source j)]
  have hloc :
      ‖value K (Y.source j) (fun h => ((z h).1, (z h).2 + base)) -
        value H (X.source j) (fun h => ((z h).1, (z h).2 + base))‖ₑ =
      ‖value K (Y.source j) z - value H (X.source j) z‖ₑ :=
    item5_ordinaryLocalChild_sub_enorm_translate a d.mask H K (X.source j) (Y.source j) c k z base
  rw [hloc, hrec, hcover, hlegs]
  have hratio : ξ - ζ = KernelChart.z K - KernelChart.z H := by dsimp [ξ, ζ]; ring
  rw [hratio]
  unfold emptyBirthRelativeMass e
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hweight : ENNReal.ofReal (s ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) =
      ENNReal.ofReal (s ^ jetWordOrder l) *
        ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) :=
    ENNReal.ofReal_mul (pow_nonneg hs.le _)
  rw [ENNReal.ofReal_mul hg]
  refine le_of_eq ?_
  let B := (if keep [] then ‖value K (Y.source j) z - value H (X.source j) z‖ₑ else 0) +
    if c = .regular ∧ d.mask k l then
      ENNReal.ofReal (18 * ‖KernelChart.z K - KernelChart.z H‖) *
        ENNReal.ofReal ((17 / 16 : ℝ) ^ t) * ‖ζ⁻¹ ^ (t / 2)‖ₑ * (X.addressRemainder j A).cutoffMass F w
    else 0
  change ENNReal.ofReal g * ENNReal.ofReal (s ^ jetWordOrder l) *
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) * B =
    ENNReal.ofReal g * (ENNReal.ofReal (s ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) * B)
  rw [hweight]
  ac_rfl

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
