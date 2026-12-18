-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceRequest
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptySibling
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceLocal
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyRequestEnvelope

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptySibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryOccurrence
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRelativeChild

/-! # Restore empty covariance birth requests on the original cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest
open Item5RemainderSlot (trimOccurrenceMass)

/-- Every empty allocation in a covariance birth has the same
ordinary occurrence mass after restoring the parent anchor. The
local contribution carries its original interaction site tag. -/
theorem emptyCovariance_trimOccurrenceMass_eq_zeroAnchor
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (i : Fin (r + 2))
    (mark : Fin v.2.2.1.1.val.toList.length ⊕
      (Fin (d.pairs - v.2.2.1.1.val.toList.length) × Fin (d.pairs - v.2.2.1.1.val.toList.length)))
    (hm : v.2.2.2.1.2 = .inr mark)
    (hi : item5AllocationSlots v.2.1 i = [])
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) (W : ENNReal) (u : Pt)
    (a : (rootedRequestFamily X Y j d pivot v 0 i).Ix) :
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    trimOccurrenceMass (rootedRequestFamily X Y j d pivot v u i) F w W
      (rootedRequestEquiv X Y j d pivot v u i a) =
        trimOccurrenceMass (rootedRequestFamily X Y j d pivot v 0 i) F w W a := by
  intro w
  let old := X.addressRemainder j
  let new := Y.addressRemainder j
  let changed := X.addressRemainderChange Y j
  let P := new
  let Q t := (item5PinnedBranchEquiv d.family pivot v.2.1 t).symm v.2.2.2.2
  let R t := rootedRequest X Y j d pivot v t i
  let S := rootedChildSlot d pivot v i
  let H : Hist j := fun k => Y.history k.val
  let L := rootedSiblingLocal D H (Y.source j) d pivot v i
  let ζ := rootedSiblingFactor H d pivot v i
  let site := if j ≠ 0 then some j else none
  have hs (t : Pt) : (S t).word = [] := by
    change ((item5AllocationSlots v.2.1 i).map (v.2.2.2.2.1 i).2).map _ = []
    rw [hi, List.map_nil, List.map_nil]
  have hslot : (S 0).translateSources u = S u :=
    item5RootedBranchChildRequest_restore d.family pivot v.2.1 v.2.2.2.2.1 v.2.2.2.2.2 i u
  have ht (t : Pt) : R t = (site, siblingRequests true (S t) (L t) (ζ t)) := by
    have h := rootedRequest_eq_covariance X Y j d pivot v t i mark hm
    refine h.trans ?_
    have hsite : (if j ≠ 0 ∧ (S t).word = [] then some j else none) = site := by
      unfold site
      by_cases hj : j ≠ 0
      · exact (ite_eq_left ⟨hj, hs t⟩).trans (ite_eq_left hj).symm
      · exact (ite_eq_right (fun h => hj h.1)).trans (ite_eq_right hj).symm
    exact congrArg (fun tag => (tag, siblingRequests true (S t) (L t) (ζ t))) hsite
  let T := siblingSlotTransport (X.translateRemainder u j) (Y.translateRemainder u j) true
  let E := (T (S 0)).trans (Equiv.cast (congrArg (fun q => (P q).Ix) hslot))
  let e t := siblingTableEquiv old new changed site true (S t) (L t) (ζ t) (ht t)
  obtain ⟨a, rfl⟩ := (e 0).surjective a
  have hE b : HEq (T (S 0) b) (E b) :=
    (cast_heq (congrArg (fun q => (P q).Ix) hslot) (T (S 0) b)).symm
  have hmap : rootedRequestEquiv X Y j d pivot v u i (e 0 a) = e u (a.map id E) := by
    have he : a.map id id = a := by cases a <;> rfl
    have h := translateAddressList_siblingTableEquiv (X.translateRemainder u j) (Y.translateRemainder u j)
      (X.translateRemainderChange Y u j) site site true hslot (L 0) (L u) (ζ 0) (ζ u)
      (ht 0) (ht u) (rootedRequest_translated X Y j d pivot v u i) id E hE a
    rw [he] at h
    exact h
  rw [hmap]
  refine (trimOccurrenceMass_siblingTableEquiv old new changed site true (S u) (L u) (ζ u)
    (ht u) F w W (a.map id E)).trans ?_
  refine Eq.trans ?_ (trimOccurrenceMass_siblingTableEquiv old new changed site true (S 0) (L 0) (ζ 0)
    (ht 0) F w W a).symm
  cases a with
  | inl a =>
    have hQ : (Q u).1 = fun k => (((Q 0).1 k).1, ((Q 0).1 k).2 + u) :=
      funext (item5PinnedBranchEquiv_symm_translate d.family pivot v.2.1 v.2.2.2.2.1
        v.2.2.2.2.2 u).1
    have hL : ‖L u‖ₑ = ‖L 0‖ₑ := by
      unfold L rootedSiblingLocal Item5CenteredState.childPart
      rw [hs u, hs 0]
      change ‖(item5CenteredChild d.family d.mask
          ((Item5CenteredState.localState D).component H (Y.source j) [] (v.2.2.2.1.1 i)) i (Q u).1).2‖ₑ =
        ‖(item5CenteredChild d.family d.mask
          ((Item5CenteredState.localState D).component H (Y.source j) [] (v.2.2.2.1.1 i)) i (Q 0).1).2‖ₑ
      rw [hQ]
      exact item5_ordinaryLocalChild_enorm_translate (D := D) d.family d.mask H (Y.source j)
        (v.2.2.2.1.1 i) i (Q 0).1 u
    change W * (addressFamily old new changed site (.localTerm (L u))).cutoffMass F w =
      W * (addressFamily old new changed site (.localTerm (L 0))).cutoffMass F w
    unfold site
    split <;> simp only [addressFamily, Item5AddressFamily.cutoffMass, Item5AddressFamily.single,
      Item5AddressFamily.atOrdinaryEndpoint, Fintype.sum_unique, hL]
  | inr a =>
    have hζ : ζ u = ζ 0 := rootedSiblingFactor_eq_zeroAnchor H d pivot v i u
    have ha := siblingSlotTransport_empty_mass X Y j true (hs 0) u F τ keep W a
    have hcast := Item5CenteredAddress.occurrenceMass_cast (congrArg P hslot) F w W (T (S 0) a)
    change ‖ζ u‖ₑ * trimOccurrenceMass (P (S u)) F w W (E a) =
      ‖ζ 0‖ₑ * trimOccurrenceMass (P (S 0)) F w W a
    rw [hζ]
    exact congrArg (‖ζ 0‖ₑ * ·) (hcast.symm.trans ha)

/-- The complete empty-child factor can be read at anchor zero on the
same cutoff, including the spatial cover. -/
theorem rootedRequestMass_emptyCovariance_eq_zeroAnchor
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (i : Fin (r + 2))
    (mark : Fin v.2.2.1.1.val.toList.length ⊕
      (Fin (d.pairs - v.2.2.1.1.val.toList.length) × Fin (d.pairs - v.2.2.1.1.val.toList.length)))
    (hm : v.2.2.2.1.2 = .inr mark)
    (hi : item5AllocationSlots v.2.1 i = [])
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) (u : Pt)
    (a : (rootedRequestFamily X Y j d pivot v 0 i).Ix) :
    rootedRequestMass X Y j d pivot v F κ τ i keep u a =
      rootedRequestMass X Y j d pivot v F κ τ i keep 0 a := by
  apply rootedRequestMass_eq_zeroAnchor_of_empty X Y j d pivot v i hi F κ τ keep u a
  exact (emptyCovariance_trimOccurrenceMass_eq_zeroAnchor X Y j d pivot v i mark hm hi F τ keep 1 u a).trans
    (emptyCovariance_trimOccurrenceMass_eq_zeroAnchor X Y j d pivot v i mark hm hi F τ keep 1 0 a).symm

/-- An empty regular child on a positive sine shell has a normalized
occurrence envelope obtained from the ordinary new-side predecessor.
The majorant stays uniform over the restored anchor for each occurrence. -/
theorem rootedRequestMass_emptyRegularCovariance_env_of_mass
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (hi : item5AllocationSlots owner i = []) (hc : c i = .regular)
    (hD : D.loc = .sine) (hj : j ≠ 0)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (κ b : ℝ) {cap : ENNReal} :
    let H : Hist j := fun k => Y.history k.val
    let s := infraredScale D.shell j
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let n := (d.family.words i).length
    Item5OrdinaryRow.mass (fun p => (Y.addressRemainder j p.slot).cutoffMass F w) κ b s s ≤ cap →
    ∃ B : Item5ChildAllocation (L := JetLeg) d.family pivot owner i → ENNReal,
      (∑' y, B y) ≤ ‖(1 + KernelChart.z H)⁻¹ ^ (n / 2)‖ₑ * cap ∧
      ∀ (π : Equiv.Perm (Fin d.external))
        (z : (l : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family pivot owner l)
        (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
        (k : Fin h.1.val.toList.length ⊕
          (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length))),
        let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inr k⟩, z, x⟩
        let S := rootedChildSlot d pivot v i 0
        let e := ENNReal.ofReal (b ^ n / n.factorial *
          s ^ (-engineeringDimension n 0) * s ^ jetWordOrder S.legs)
        Env (fun u a => e * rootedRequestMass X Y j d pivot v F κ τ i keep u a) (B (z i)) := by
  intro H s w n hmass
  let K : Hist j := fun k => X.history k.val
  have hn : 2 ≤ (d.family.words i).length := by rw [d.length]; exact Nat.le_add_left 2 _
  obtain ⟨B, hB, hp⟩ := item5_rootedBranch_covarianceEmptyRegular_envelope_of_mass pivot owner
    h c i hi hn hD hj hc K H (X.source j) (Y.source j) d.mask X Y F τ keep κ b hmass
  refine ⟨B, hB, ?_⟩
  intro π z x k v S e
  refine ⟨fun a => e * rootedRequestMass X Y j d pivot v F κ τ i keep 0 a, fun u a => ?_, ?_⟩
  · exact (congrArg (e * ·) (rootedRequestMass_emptyCovariance_eq_zeroAnchor X Y j d pivot
      v i k rfl hi F κ τ keep u a)).le
  · let p := (item5PinnedBranchEquiv d.family pivot owner 0).symm (z, x)
    let addr := item5BranchAddressAt owner p h c (.inr k)
    let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
    let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
    let req := addr.childRequests (D := D) K H (X.source j) (Y.source j) d.mask l y i
    have hw : S.word = [] := by
      change ((item5AllocationSlots owner i).map (z i).2).map _ = []
      rw [hi, List.map_nil, List.map_nil]
    have hword : subword (List.ofFn p.2.val) addr.1 i = [] := by
      have hslot := (item5BranchAddressAt_childSlot owner p h c (.inr k) i).trans
        (item5PinnedBranchEquiv_symm_childSlot d.family pivot owner 0 z x i)
      exact (congrArg Item5RemainderSlot.word hslot).trans hw
    have hreq : rootedRequestFamily X Y j d pivot v 0 i =
        addressList (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)
          (if j = 0 then none else some j) req := by
      unfold rootedRequestFamily rootedRequest childRequestTable
      dsimp only
      have htag : (if j ≠ 0 ∧ subword (List.ofFn p.2.val) addr.1 i = [] ∧ false = false
          then some j else none) = (if j = 0 then none else some j) := by
        by_cases h : j = 0 <;> simp [h, hword]
      exact congrArg (fun tag => addressList (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) tag req) htag
    rw [ENNReal.tsum_mul_left, rootedRequestMass_tsum_eq_cutoffMass, hreq]
    have he := hp 0 z x k
    have heq : ENNReal.ofReal (b ^ S.degree / S.degree.factorial *
        s ^ (-engineeringDimension S.degree S.word.length) * s ^ jetWordOrder S.legs) = e := by
      simp only [hw, List.length_nil, e]
      rfl
    have finish {a b c d : ENNReal} (h : a * b ≤ c) (he : a = d) : d * b ≤ c := he ▸ h
    with_reducible exact finish he heq

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
