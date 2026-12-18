-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceEmptyChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRelativeBranch

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchSiblingMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRelativeChild

/-! # Recenter the local ordinary request of a rooted covariance birth -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- On either covariance birth, an empty allocation's local request
uses the new history and the original complete labels. Recenter at
the child's field pivot and retain its interaction tag at positive
shells. The result is independent of the common cutoff. -/
theorem item5_rootedBranch_covarianceEmptyLocal_eq_recentered
    {D : KernelChart} {r q n m j : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1))
    (hi : item5AllocationSlots owner i = [])
    (k : Fin h.1.val.toList.length ⊕
      (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length)))
    (H' : Hist j) (Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let v := item5BranchAddressAt owner p h c (.inr k)
    let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (q + q)
    let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (q + q)
    let S := item5RootedBranchChildRequest a pivot owner u z x i
    let L := (Item5CenteredState.localState D).childPart H' Γ' S.word (c i) a mask i
      (jetKernelOneStepOccurrences v.2.2.1 l y) (.inr ())
    let site := if j = 0 then none else some j
    let relative := item5CentresForChild a i (Prod.fst ∘ p.1) (z i).1.val
    let U := (Item5CenteredState.localState D).component H' Γ' [] (c i)
    (Item5ChildRequest.addressFamily old new marked site (.localTerm L)).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep) =
        if keep (if j = 0 then [] else [some j]) then
          ‖(item5CenteredChild a mask U i relative).2‖ₑ else 0 := by
  classical
  intro p v l y S L site relative U
  have hS : S.word = [] := by
    unfold S item5RootedBranchChildRequest Item5RemainderSlot.translateSources
    rw [hi, List.map_nil, List.map_nil]
  have hlabel : jetKernelOneStepOccurrences v.2.2.1 l y = p.1 := by
    funext k
    refine Fin.addCases (fun b => ?_) (fun b => ?_) k
    · exact Fin.append_left _ _ b
    · exact (Fin.append_right _ _ b).trans Prod.mk.eta
  have hsite : site.elim [] (fun t => [some t]) = if j = 0 then [] else [some j] := by
    by_cases hj : j = 0 <;> simp [site, hj]
  let base := item5BranchAbsolutePivot u z x i
  let center (k : Fin (q + q + n)) := ((p.1 k).1, (p.1 k).2 - base)
  have hcenter : (fun k => ((center k).1, (center k).2 + base)) = p.1 :=
    funext fun k => Prod.ext rfl (sub_add_cancel _ _)
  have hlocal : ‖L‖ₑ = ‖(item5CenteredChild a mask U i center).2‖ₑ := by
    unfold L
    rw [hS, hlabel]
    change ‖(item5CenteredChild a mask U i p.1).2‖ₑ = _
    rw [← hcenter]
    exact item5_ordinaryLocalChild_enorm_translate (D := D) a mask H' Γ' (c i) i center base
  have hpos : Prod.snd ∘ center ∘ (a.words i).get =
      Prod.snd ∘ relative ∘ (a.words i).get := by
    funext t
    have ht := item5PinnedBranchEquiv_symm_word a pivot owner u z x i t
    change (p.1 ((a.words i).get t)).2 - base = (relative ((a.words i).get t)).2
    rw [ht, item5CentresForChild_word]
    exact add_sub_cancel_right _ _
  have hrelative : (item5CenteredChild a mask U i center).2 =
      (item5CenteredChild a mask U i relative).2 :=
    item5_centeredChild_snd_congr a mask U i rfl hpos
  rw [Item5CenteredAddress.cutoffMass_localRequest_eq (D := D) old new marked site L F τ keep,
    hsite, hlocal, hrelative]

/-- On positive sine shells the empty regular child of either
covariance birth has only its recursive contribution. Its original
cutoff therefore admits the ordinary predecessor envelope, including
when the cap of the tag restriction is zero. -/
theorem item5_rootedBranch_covarianceEmptyRegular_envelope_of_mass
    {D : KernelChart} {r q n m j : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1))
    (hi : item5AllocationSlots owner i = []) (hdegree : 2 ≤ (a.words i).length)
    (hD : D.loc = .sine) (hj : j ≠ 0) (hc : c i = .regular)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (τ : ℝ)
    (keep : List (Option ℕ) → Prop) (κ b : ℝ) {cap : ENNReal} :
    let s := infraredScale D.shell j
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let new := Y.addressRemainder j
    let N := ‖(1 + KernelChart.z H')⁻¹ ^ ((a.words i).length / 2)‖ₑ
    Item5OrdinaryRow.mass (fun p => (new p.slot).cutoffMass F w) κ b s s ≤ cap →
    ∃ B : Item5ChildAllocation (L := JetLeg) a pivot owner i → ENNReal,
      (∑' y, B y) ≤ N * cap ∧
      ∀ (u : Pt) (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
        (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
        (k : Fin h.1.val.toList.length ⊕
          (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length))),
        let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
        let v := item5BranchAddressAt owner p h c (.inr k)
        let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (q + q)
        let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (q + q)
        let S := item5RootedBranchChildRequest a pivot owner u z x i
        let site := if j = 0 then none else some j
        let A := Item5ChildRequest.addressList (X.addressRemainder j) new
          (X.addressRemainderChange Y j) site (v.childRequests (D := D) H H' Γ Γ' mask l y i)
        let engineering := ENNReal.ofReal (b ^ S.degree / S.degree.factorial *
          s ^ (-engineeringDimension S.degree S.word.length) * s ^ jetWordOrder S.legs)
        let cover := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
          (item5ChildSites a s (Prod.snd ∘ p.1) (anchor ∘ (List.ofFn p.2.val).get) v.1 i)))
        engineering * (cover * A.cutoffMass F w) ≤ B (z i) := by
  classical
  intro s w new N hmass
  obtain ⟨B, hsum, hB⟩ := item5_rootedBranch_covarianceEmptyChild_le_of_mass
    pivot owner h c i hi hdegree H H' Γ Γ' mask X Y F τ keep κ b hmass
  refine ⟨B, hsum, ?_⟩
  intro u z x k p v l y S site A engineering cover
  have hlocal := item5_rootedBranch_covarianceEmptyLocal_eq_recentered (D := D)
    pivot owner u z x h c i hi k H' Γ' mask (X.addressRemainder j) new
    (X.addressRemainderChange Y j) F τ keep
  dsimp only at hlocal
  have hz (y : Fin (q + q + n) → JetLeg × Pt) :
      (item5CenteredChild a mask ((Item5CenteredState.localState D).component H' Γ' [] (c i))
        i y).2 = 0 := by
    unfold item5CenteredChild
    simp only [hc, Item5CenteredState.component, hD, and_true, true_and, ite_eq_left hj,
      Item5CenteredState.localState, JetKernel.normalize, JetKernel.zero, mul_zero, ite_self]
  rw [hz, enorm_zero, ite_self] at hlocal
  have he := hB u z x k
  dsimp only at he
  rwa [hlocal, mul_zero, mul_zero, zero_add] at he

end TiltedIsing.Impl.RG.Packet3
