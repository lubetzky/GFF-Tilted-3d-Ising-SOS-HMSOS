-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedCutoff

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialMass
import Mathlib.Algebra.BigOperators.Fin

/-! # Shell-zero requests on the complete marked vacuum carrier -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Select the incoming shell-zero family for any complete Wick mark.
A child mark uses the endpoint difference at the selected occurrence and
the ordered side at each sibling. Both covariance marks use the new side. -/
@[expose] noncomputable def Item5WickMark.initialRequestFamily {D : KernelChart} {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {h : ChannelIx a}
    (mark : Item5WickMark h) (X Y : Item5PrimitivePrefix D) (i : Fin (r + 1)) :
    Item5RemainderSlot → Item5AddressFamily :=
  match mark with
  | .inl k => if i = k then X.addressRemainderChange Y 0
      else (if i < k then Y else X).addressRemainder 0
  | .inr _ => Y.addressRemainder 0

namespace Item5CenteredAddress

/-- At zero incoming ratio the regular shell-zero request list has just
one contributing family. Its original mask and segment selector are retained.
The formula holds for every allocation, retained degree, and Wick mark. -/
theorem cutoffMass_childRequests_zero {D : KernelChart} {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (X Y : Item5PrimitivePrefix D)
    (hX : (X.history 0).2 = 0) (hY : (Y.history 0).2 = 0)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1))
    (hc : addr.2.2.2.1 i (Finset.mem_univ i) = .regular)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let H : Hist 0 := fun t => X.history t.val
    let H' : Hist 0 := fun t => Y.history t.val
    let S := addr.childSlot l x i
    (Item5ChildRequest.addressList (X.addressRemainder 0) (Y.addressRemainder 0)
      (X.addressRemainderChange Y 0) none
      (addr.childRequests (D := D) H H' (X.source 0) (Y.source 0) mask l x i)).cutoffMass F w =
      if mask i S.legs then
        ((addr.2.2.2.2.initialRequestFamily X Y i) S).cutoffMass F w else 0 := by
  intro H H' S
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  let factor : ℂ := if mask i S.legs then 1 else 0
  have hH : KernelChart.z H = 0 := hX
  have hH' : KernelChart.z H' = 0 := hY
  have hlocal (G : Hist 0) (hG : KernelChart.z G = 0) Γ :
      (Item5CenteredState.localState D).childPart G Γ S.word .regular a mask i z (.inr ()) = 0 :=
    item5_localChild_zero D G hG Γ a mask i z S.word
  have hsingle : (Item5AddressFamily.single 0).cutoffMass F w = 0 := by
    simp only [Item5AddressFamily.cutoffMass, Item5AddressFamily.single,
      enorm_zero, zero_mul, Finset.sum_const_zero]
  have hscale (A : Item5AddressFamily) :
      (A.scale factor).cutoffMass F w = if mask i S.legs then A.cutoffMass F w else 0 := by
    rw [Item5AddressFamily.cutoffMass_scale]
    unfold factor
    split_ifs <;> simp
  let old := X.addressRemainder 0
  let new := Y.addressRemainder 0
  let marked := X.addressRemainderChange Y 0
  let cut (req : List Item5ChildRequest) :=
    (Item5ChildRequest.addressList old new marked none req).cutoffMass F w
  have hsecond (A : Item5ChildRequest) (B : Item5AddressFamily)
      (hA : Item5ChildRequest.addressFamily old new marked none A = B.scale factor) :
      cut [.localTerm 0, A] = if mask i S.legs then B.cutoffMass F w else 0 := by
    dsimp only [cut]
    rw [Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
    change (∑ t : Fin 2, (Item5ChildRequest.addressFamily old new marked none
      (([.localTerm 0, A] : List Item5ChildRequest).get t)).cutoffMass F w) = _
    rw [Fin.sum_univ_two]
    change (Item5AddressFamily.single 0).cutoffMass F w +
      (Item5ChildRequest.addressFamily old new marked none A).cutoffMass F w = _
    rw [hsingle, hA, zero_add, hscale]
  change cut (addr.childRequests (D := D) H H' (X.source 0) (Y.source 0) mask l x i) = _
  unfold childRequests
  dsimp only
  simp only [hc, true_and, show jetKernelOneStepOccurrences addr.2.2.1 l x = z from rfl,
    show addr.childSlot l x i = S from rfl, hlocal H hH, hlocal H' hH',
    hH, hH', add_zero, inv_one, one_pow, sub_self]
  rcases hm : addr.2.2.2.2 with k | k
  · by_cases hi : i = k
    · simp only [hi, ite_true, Item5WickMark.initialRequestFamily]
      dsimp only [cut]
      rw [Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
      change (∑ t : Fin 3, (Item5ChildRequest.addressFamily old new marked none
        (([.localTerm 0, .oldRemainder S 0, .markedRemainder S factor] :
          List Item5ChildRequest).get t)).cutoffMass F w) = _
      rw [Fin.sum_univ_three]
      change (Item5AddressFamily.single 0).cutoffMass F w + ((old S).scale 0).cutoffMass F w +
        ((marked S).scale factor).cutoffMass F w = _
      simp only [hsingle, Item5AddressFamily.cutoffMass_scale (old S) F w 0, enorm_zero,
        zero_mul, add_zero, zero_add, hscale, marked]
    · by_cases hik : i < k
      · simp only [hi, hik, ite_false, ite_true, Item5WickMark.initialRequestFamily]
        exact hsecond (.newRemainder S factor) (new S) rfl
      · simp only [hi, hik, ite_false, Item5WickMark.initialRequestFamily]
        exact hsecond (.oldRemainder S factor) (old S) rfl
  · exact hsecond (.newRemainder S factor) (new S) rfl

end Item5CenteredAddress

namespace Item5VacuumRootedLabel

/-- Restore an arbitrary vacuum placement and read its original child
cutoff as a single masked endpoint request. The same formula serves the
endpoint switch and the line and cofactor births. -/
theorem childMass_zero_eq_initialRequest {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (hX : (X.history 0).2 = 0) (hY : (Y.history 0).2 = 0)
    (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt) (v : Item5VacuumRootedLabel d m)
    (i : Fin (r + 1)) (hc : v.2.1.2.1 i = .regular)
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot v.1 u v.2.2.1 v.2.2.2 i
    let E := v.2.1.2.2.initialRequestFamily X Y i
    let s := infraredScale D.shell 0
    childMass X Y 0 d u v F κ τ i keep =
      ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions))) *
        (if d.mask i S.legs then (E S).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep)
          else 0) := by
  intro S E s
  let out := (item5VacuumRootedLabelEquiv d u).symm v
  let l (k : _) : JetLeg := (Fin.cast d.vacuum k).elim0
  let x (k : _) : Pt := (Fin.cast d.vacuum k).elim0
  let e := (item5VacuumPinnedWord out.1).1 :: (item5VacuumPinnedWord out.1).2
  let pos := jetKernelOneStepOccurrences out.2.2.2.1 l x
  let Q := out.2.childSlot l x i
  let weight := Item5AddressFamily.allSegmentsWeight D τ keep
  have hslot : Q = S := item5VacuumRootedLabelEquiv_symm_childSlot d u v i
  have hcomponent : out.2.2.2.2.1 i (Finset.mem_univ i) = .regular := hc
  have hmark : out.2.2.2.2.2 = v.2.1.2.2 := rfl
  have hsites : item5ChildSites d.family s (Prod.snd ∘ pos) (anchor ∘ e.get) out.2.1 i =
      wickSpatialSites s Q.endpointPositions :=
    item5_childSites_eq_subword d.family s (Prod.snd ∘ pos) e out.2.1 i
  have hreq := out.2.cutoffMass_childRequests_zero X Y hX hY d.mask l x i hcomponent F weight
  dsimp only at hreq
  unfold childMass
  simp only [ne_eq, not_true_eq_false, false_and, ite_false]
  change ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (item5ChildSites d.family s (Prod.snd ∘ pos) (anchor ∘ e.get) out.2.1 i))) * _ = _
  rw [hsites, hreq, hmark]
  change _ * (if d.mask i Q.legs then (E Q).cutoffMass F weight else 0) = _
  have legsHEq {R T : Item5RemainderSlot} (he : R = T) : HEq R.legs T.legs :=
    he ▸ HEq.rfl
  have hlegs : Q.legs = S.legs := eq_of_heq (legsHEq hslot)
  rw [congrArg (fun R : Item5RemainderSlot => wickSpatialSites s R.endpointPositions) hslot,
    congrArg (fun R => (E R).cutoffMass F weight) hslot, hlegs]

end Item5VacuumRootedLabel

end TiltedIsing.Impl.RG.Packet3
