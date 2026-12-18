-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPrefixRecenter
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedBranchPreparedMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRelativeChild
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedSiblingOccurrence

/-! # Inherited request masses in the rooted mixed branch -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5RemainderSlot (trimOccurrenceMass)

/-- The marked positive request contributes exactly the relative predecessor
sum. The zero-mass requests are removed after the original cutoff and tag
weight have been applied. -/
theorem item5_rootedBranch_inheritedSource_cutoffMass_eq_relative
    {r q n m o f j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent) (k : Fin (r + 1))
    (ho : (item5AllocationSlots owner k).length = o + 1)
    (hn : (a.words k).length = f + 2)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (T : Item5RelativeOccurrenceTransport marked) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let v := item5BranchAddressAt owner p h c (.inl k)
    let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (q + q)
    let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (q + q)
    let S := item5RootedBranchChildRequest a pivot owner u z x k
    let ζ := if c k = .regular ∧ mask k S.legs then (1 + KernelChart.z H)⁻¹ ^ (S.degree / 2) else 0
    let req := v.childRequests (D := D) H H Γ Γ mask l y k
    let V := item5BranchChildSourceSlot a pivot owner k ho hn (z k)
    let anchor := item5BranchChildSourceAnchor owner k ho (z k).2 (item5BranchAbsolutePivot u z x k)
    let W := V.weight κ b s t anchor
    W * (Item5ChildRequest.addressList old new marked none req).cutoffMass F w =
      ‖ζ‖ₑ * ∑' i : (marked (V.atAnchor 0)).Ix,
        item5RelativeOccurrenceRow marked (T o) F w κ b s t anchor ⟨V, i⟩ := by
  intro p v l y S ζ req V anchor W
  let A := Item5ChildRequest.addressList old new marked none req
  let E := item5RootedBranchInheritedSourceEquiv a pivot owner k ho hn marked T u z x
  obtain ⟨embed, hmass, hzero⟩ :=
    item5_rootedBranch_inheritedSourceOccurrence_embed pivot owner u z x h c k ho hn H Γ
      mask old new marked T F w W
  let f := trimOccurrenceMass A F w W
  have hf : Function.support f ⊆ Set.range embed :=
    fun v hv => Classical.byContradiction fun hn => hv (hzero v hn)
  calc
    W * A.cutoffMass F w = ∑' i : A.Ix, f i :=
      (tsum_trimOccurrenceMass_eq A F w W).symm
    _ = ∑' i, f (embed i) := (embed.injective.tsum_eq hf).symm
    _ = ∑' i, ‖ζ‖ₑ * item5RelativeOccurrenceRow marked (T o) F w κ b s t anchor ⟨V, i⟩ := by
      refine tsum_congr fun i => (hmass i).trans ?_
      exact congrArg (‖ζ‖ₑ * ·)
        (item5RootedBranchInheritedSourceEquiv_mass_eq a pivot owner k ho hn marked T
          u z x F w κ b s t i)
    _ = _ := ENNReal.tsum_mul_left

/-- An untouched positive sibling supplies its actual local request and
the sum of its relative recursive occurrences. The recursive family is
the one selected by the ordered telescope, and both summands retain the
original cutoff and tag restriction. -/
theorem item5_rootedBranch_inheritedSibling_cutoffMass_eq_relative
    {r q n m o f j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (hik : i ≠ k) (ho : (item5AllocationSlots owner i).length = o + 1)
    (hn : (a.words i).length = f + 2)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (T : Item5RelativeOccurrenceTransport (if i < k then new else old)) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let v := item5BranchAddressAt owner p h c (.inl k)
    let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (q + q)
    let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (q + q)
    let S := item5RootedBranchChildRequest a pivot owner u z x i
    let ζ := if c i = .regular ∧ mask i S.legs then (1 + KernelChart.z H)⁻¹ ^ (S.degree / 2) else 0
    let L := (Item5CenteredState.localState D).childPart H Γ S.word (c i) a mask i
      (jetKernelOneStepOccurrences v.2.2.1 l y) (.inr ())
    let req := v.childRequests (D := D) H H Γ Γ mask l y i
    let P := if i < k then new else old
    let V := item5BranchChildSourceSlot a pivot owner i ho hn (z i)
    let anchor := item5BranchChildSourceAnchor owner i ho (z i).2 (item5BranchAbsolutePivot u z x i)
    let W := V.weight κ b s t anchor
    W * (Item5ChildRequest.addressList old new marked none req).cutoffMass F w =
      W * (Item5AddressFamily.single L).cutoffMass F w +
        ‖ζ‖ₑ * ∑' v : (P (V.atAnchor 0)).Ix,
          item5RelativeOccurrenceRow P (T o) F w κ b s t anchor ⟨V, v⟩ := by
  intro p v l y S ζ L req P V anchor W
  let A := Item5ChildRequest.addressList old new marked none req
  obtain ⟨E, hE⟩ := item5_rootedBranch_inheritedSiblingOccurrence_equiv pivot owner u z x
    h c k i hik ho hn H Γ mask old new marked T
  let f := trimOccurrenceMass A F w W
  let ell := trimOccurrenceMass (Item5AddressFamily.single L) F w W
  let R (v : (P (V.atAnchor 0)).Ix) := item5RelativeOccurrenceRow P (T o) F w κ b s t anchor ⟨V, v⟩
  have hterm (v : Unit ⊕ (P (V.atAnchor 0)).Ix) : f (E v) = v.elim ell (fun i => ‖ζ‖ₑ * R i) := by
    refine (hE F w W v).trans ?_
    cases v with
    | inl => rfl
    | inr v =>
      exact congrArg (‖ζ‖ₑ * ·)
        (item5RootedBranchInheritedSourceEquiv_mass_eq a pivot owner i ho hn P T
          u z x F w κ b s t v)
  calc
    W * A.cutoffMass F w = ∑' i : A.Ix, f i := (tsum_trimOccurrenceMass_eq A F w W).symm
    _ = ∑' v : Unit ⊕ (P (V.atAnchor 0)).Ix, f (E v) := (E.tsum_eq f).symm
    _ = ∑' v : Unit ⊕ (P (V.atAnchor 0)).Ix, v.elim ell (fun i => ‖ζ‖ₑ * R i) := tsum_congr hterm
    _ = (∑' i, ell i) + ∑' i, ‖ζ‖ₑ * R i :=
      ENNReal.summable.tsum_sum ENNReal.summable
    _ = _ := by rw [tsum_trimOccurrenceMass_eq, ENNReal.tsum_mul_left]

/-- For an empty allocation the rooted query has no source anchor.
Its recursive cutoff mass is the ordinary field-pinned mass at the
chosen Wick pivot, for either side or the chronological difference. -/
theorem item5_rootedBranch_emptyRemainder_cutoffMass_eq
    {r N m : ℕ} {D : KernelChart}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin r) (u : Pt)
    (z : (i : Fin r) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin r → Pt // x (owner 0) = 0}) (i : Fin r)
    (hi : item5AllocationSlots owner i = []) (F : Item5Cutoff) (τ : ℝ)
    (keep : List (Option ℕ) → Prop) (X Y : Item5PrimitivePrefix D) (j : ℕ) :
    let S := item5RootedBranchChildRequest a pivot owner u z x i
    let S₀ : Item5RemainderSlot := ⟨[], (a.words i).length,
      fun k => ((z i).1.val k).1, fun k => ((z i).1.val k).2⟩
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    (X.addressRemainder j S).cutoffMass F w = (X.addressRemainder j S₀).cutoffMass F w ∧
    (Y.addressRemainder j S).cutoffMass F w = (Y.addressRemainder j S₀).cutoffMass F w ∧
    (X.addressRemainderChange Y j S).cutoffMass F w =
      (X.addressRemainderChange Y j S₀).cutoffMass F w := by
  intro S S₀ w
  let base := item5BranchAbsolutePivot u z x i
  have hS : S = S₀.translateSources base := by
    unfold S item5RootedBranchChildRequest S₀
    rw [hi, List.map_nil]
  rw [hS]
  exact ⟨X.addressRemainder_ordinary_recenter j F τ keep S₀.legs S₀.positions base,
    Y.addressRemainder_ordinary_recenter j F τ keep S₀.legs S₀.positions base,
    X.addressRemainderChange_ordinary_recenter Y j F τ keep S₀.legs S₀.positions base⟩

/-- The empty-word factor in the mixed inherited branch uses the field
pivot for its recursive mass. An untouched local request uses the
original complete leg labels and its own relative positions, with a
current-shell tag exactly at a positive shell. -/
theorem item5_rootedBranch_emptyChild_cutoffMass_eq
    {r q n m j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (hi : item5AllocationSlots owner i = [])
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (τ : ℝ)
    (keep : List (Option ℕ) → Prop) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let v := item5BranchAddressAt owner p h c (.inl k)
    let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (q + q)
    let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (q + q)
    let A := X.addressRemainder j
    let B := Y.addressRemainder j
    let C := X.addressRemainderChange Y j
    let W := Item5AddressFamily.allSegmentsWeight D τ keep
    let S₀ : Item5RemainderSlot := ⟨[], (a.words i).length,
      fun k => ((z i).1.val k).1, fun k => ((z i).1.val k).2⟩
    let center (k : Fin (q + q + n)) :=
      ((p.1 k).1, (p.1 k).2 - item5BranchAbsolutePivot u z x i)
    let U := (Item5CenteredState.localState D).component H Γ [] (c i)
    let L := if keep (if j = 0 then [] else [some j]) then
      ‖(item5CenteredChild a mask U i center).2‖ₑ else 0
    let R := if c i = .regular ∧ mask i S₀.legs then
      ‖(1 + KernelChart.z H)⁻¹ ^ (S₀.degree / 2)‖ₑ else 0
    (Item5ChildRequest.addressList A B C (Item5CenteredAddress.inheritedLocalSite j v k i)
      (v.childRequests (D := D) H H Γ Γ mask l y i)).cutoffMass F W =
      if i = k then R * (C S₀).cutoffMass F W
      else L + R * ((if i < k then B else A) S₀).cutoffMass F W := by
  intro p v l y A B C W S₀ center U L R
  let S := item5RootedBranchChildRequest a pivot owner u z x i
  let base := item5BranchAbsolutePivot u z x i
  have hS : S = S₀.translateSources base := by
    unfold S item5RootedBranchChildRequest S₀
    rw [hi, List.map_nil]
  have hv : v.childSlot l y i = S :=
    (item5BranchAddressAt_childSlot owner p h c (.inl k) i).trans
      (item5PinnedBranchEquiv_symm_childSlot a pivot owner u z x i)
  have hs : v.childSlot l y i = S₀.translateSources base := hv.trans hS
  have he : subword (List.ofFn p.2.val) v.1 i = [] :=
    (congrArg Item5RemainderSlot.word hs).trans rfl
  have hlabel : jetKernelOneStepOccurrences v.2.2.1 l y = p.1 := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · exact Fin.append_left _ _ i
    · exact (Fin.append_right _ _ i).trans Prod.mk.eta
  have hcenter : (fun k => ((center k).1, (center k).2 + base)) = p.1 := by
    funext k
    exact Prod.ext rfl (sub_add_cancel _ _)
  have hlocal :
      ‖(item5CenteredChild a mask U i p.1).2‖ₑ =
        ‖(item5CenteredChild a mask U i center).2‖ₑ := by
    rw [← hcenter]
    exact item5_ordinaryLocalChild_enorm_translate (D := D) a mask H Γ (c i) i center base
  obtain ⟨hA, hB, hC⟩ :=
    item5_rootedBranch_emptyRemainder_cutoffMass_eq a pivot owner u z x i hi F τ keep X Y j
  have hk : v.2.2.2.2 = .inl k := rfl
  rw [Item5CenteredAddress.cutoffMass_inheritedRequests_eq (D := D) v H Γ mask l y k i hk A B C F τ keep]
  have hcut (P : Item5RemainderSlot → Item5AddressFamily) :
      (P (v.childSlot l y i)).cutoffMass F W = (P S).cutoffMass F W :=
    congrArg (fun q => (P q).cutoffMass F W) hv
  have hA' := (hcut A).trans hA
  have hB' := (hcut B).trans hB
  have hC' := (hcut C).trans hC
  have legs_heq {s t : Item5RemainderSlot} (hst : s = t) : HEq s.legs t.legs := by
    subst t
    rfl
  have hlegs' : HEq (v.childSlot l y i).legs (S₀.translateSources base).legs := legs_heq hs
  have hlegs : (v.childSlot l y i).legs = S₀.legs := eq_of_heq hlegs'
  let P := c i = .regular ∧ mask i S₀.legs
  let Z := ‖(1 + KernelChart.z H)⁻¹ ^ (S₀.degree / 2)‖ₑ
  have hR : R = if P then Z else 0 := rfl
  dsimp only [Item5CenteredAddress.inheritedPreparedMass]
  rw [hlabel, hlegs]
  by_cases hik : i = k
  · simp only [ite_eq_left hik]
    change (if P then Z * (C (v.childSlot l y i)).cutoffMass F W else 0) =
      R * (C S₀).cutoffMass F W
    rw [hR, hC']
    by_cases hp : P
    · rw [ite_eq_left hp, ite_eq_left hp]
    · simp only [ite_eq_right hp, zero_mul]
  · simp only [ite_eq_right hik]
    have hsite : (Item5CenteredAddress.inheritedLocalSite j v k i).elim [] (fun t => [some t]) =
        if j = 0 then [] else [some j] := by
      by_cases hj : j = 0 <;>
        simp [Item5CenteredAddress.inheritedLocalSite, he, hik, hj]
    have hw : (v.childSlot l y i).word = [] := he
    rw [hsite, hw]
    change (if keep _ then ‖(item5CenteredChild a mask U i p.1).2‖ₑ else 0) + _ = _
    rw [hlocal]
    change L + (if P then Z * ((if i < k then B else A) (v.childSlot l y i)).cutoffMass F W else 0) =
      L + R * ((if i < k then B else A) S₀).cutoffMass F W
    rw [hR]
    by_cases hp : P
    · simp only [ite_eq_left hp]
      by_cases hlt : i < k
      · rw [ite_eq_left hlt, hB']
      · rw [ite_eq_right hlt, hA']
    · simp only [ite_eq_right hp, zero_mul]

end TiltedIsing.Impl.RG.Packet3
