-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeWickOccurrenceMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickExteriorRestored
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickProbeRestored
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnarySum

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimGeometry
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCanonicalLabel

/-! # Read the original positive Wick occurrence at its relative probe -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

private theorem relativeWickOccurrenceRow_eq_translatedMass_of_slot
    (X Y : Item5PrimitivePrefix D) (j m : ℕ) (unary : Bool)
    (r : Item5RelativeSourceSlot m) (s : Item5RemainderSlot) (hs : r.atAnchor 0 = s)
    (u : Pt) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b a t : ℝ) (i : (X.sourceWickAddresses Y j unary s).Ix) :
    let A := X.sourceWickAddresses Y j unary
    let v := Equiv.cast (congrArg (fun q => (A q).Ix) hs.symm) i
    item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick X Y j unary m)
        F w κ b a t u ⟨r, v⟩ =
      trimOccurrenceMass (A (s.translateSources u)) F w (r.weight κ b a t u)
        (X.translateSourceWickAddresses Y j unary u s i) := by
  subst s
  exact X.relativeWickOccurrenceRow_eq_translatedMass Y j m unary r u F w κ b a t i

/-- Present the original relative occurrence with its exterior permutation
and Wick child at the unshifted field coordinates. The slot equality
transports their full dependent carrier, so the translated mass can be
read without comparing the recursively expanded index types. -/
theorem relativeWickOccurrenceRow_eq_probe
    (X Y : Item5PrimitivePrefix D) (j m : ℕ) (unary : Bool)
    (r : Item5RelativeSourceSlot m) (u : Pt) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let A := X.sourceWickAddresses Y j unary
    let q : Item5RemainderSlot := ⟨r.posWord.1 :: r.posWord.2, r.1 + 2, r.2.2, r.2.1.1⟩
    ∀ (π : Equiv.Perm (Fin (r.1 + 2)))
      (i : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) (q.exteriorProbe D π).slot),
      let v := Equiv.cast (congrArg (fun p => (A p).Ix) r.atAnchor_zero.symm) ⟨π, i⟩
      let p := (q.exteriorProbe D π).slot
      let i' := translateFieldMarksFiber X Y j u p (X.translateRemainder u j)
        (Y.translateRemainder u j) (X.translateRemainderChange Y u j) i
      item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick X Y j unary m)
          F w κ b s t u ⟨r, v⟩ =
        ((q.translateSources u).degree.factorial : ENNReal)⁻¹ *
          X.sourceWickProbeMass Y F j unary (p.translateSources u) i' w (r.weight κ b s t u) := by
  intro A q π i
  dsimp only
  rw [X.relativeWickOccurrenceRow_eq_translatedMass_of_slot Y j m unary r q r.atAnchor_zero
    u F w κ b s t ⟨π, i⟩]
  rw [X.sourceWickAddresses_translated_slot_mass Y F j unary u r.posWord (r.1 + 2)
    r.2.2 r.2.1.1 π w (r.weight κ b s t u) i]

/-- An excluded complete label has no contribution at any restored
anchor. The predicate is tested with the same common lattice cutoff
on the normalized relative probe. -/
theorem relativeWickOccurrenceRow_eq_zero_of_probe_not_mem
    (X Y : Item5PrimitivePrefix D) (j m : ℕ) (unary : Bool)
    (r : Item5RelativeSourceSlot m) (u : Pt) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let A := X.sourceWickAddresses Y j unary
    let q : Item5RemainderSlot := ⟨r.posWord.1 :: r.posWord.2, r.1 + 2, r.2.2, r.2.1.1⟩
    ∀ (π : Equiv.Perm (Fin (r.1 + 2)))
      (i : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) (q.exteriorProbe D π).slot),
      let v := Equiv.cast (congrArg (fun p => (A p).Ix) r.atAnchor_zero.symm) ⟨π, i⟩
      i.1 ∉ (Item5FieldRootAddress.window D j (F.1.lattice j) (q.exteriorProbe D π).slot.positions).filter
        (fun d => decide (d.1.siblings = 0) = unary) →
      item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick X Y j unary m)
        F w κ b s t u ⟨r, v⟩ = 0 := by
  intro A q π i
  dsimp only
  intro h
  rw [X.relativeWickOccurrenceRow_eq_probe Y j m unary r u F w κ b s t π i]
  rw [X.sourceWickProbeMass_translate_eq_zero_of_not_mem Y F j unary u (q.exteriorProbe D π).slot
    i h w (r.weight κ b s t u), mul_zero]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

namespace TiltedIsing.Impl.RG.Packet3.Item5FieldRootAddress

/-- The actual selected inherited positive unary label is a self color,
its complete channel, and its original center. The ordered source
allocation and the component tuple are fixed by the unary selection. -/
theorem exists_canonicalUnary_of_selected_inherited
    {D : KernelChart} {j n : ℕ} {e : SourceWord} (he : e ≠ [])
    (F : LatticeWindow) (x : Fin n → Pt) (a : Item5FieldRootAddress n e)
    (ha : a ∈ (window D j F x).filter (fun i => decide (i.1.siblings = 0) = true))
    (hm : ∃ k, a.2.2.2.2.2 = .inl k) :
    ∃ (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = n)
      (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt),
      a = ⟨.inl ⟨d, hd⟩, Item5CenteredAddress.sourceUnaryAt h e z⟩ := by
  obtain ⟨hwindow, hsel⟩ := Finset.mem_filter.mp ha
  rcases a with ⟨c, v⟩
  cases c with
  | inr d =>
    have hs : (Item5FieldColor.siblings (.inr d : Item5FieldColor n)) = 0 :=
      of_decide_eq_true hsel
    exact (Nat.succ_ne_zero d.1 hs).elim
  | inl d =>
    let Z := F.internalAt (fun i : Fin d.val.datum.external => x (Fin.cast d.property i))
      d.val.datum.pairs
    have hv : v ∈ Item5CenteredAddress.window Z (Item5CenteredState.selection D j) :=
      (Finset.mem_sigma.mp hwindow).2
    obtain ⟨k, hk⟩ := hm
    have hk0 : k = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance k 0
    have hk' : v.2.2.2.2 = .inl (0 : Fin 1) := hk.trans (congrArg Sum.inl hk0)
    have h := v.eq_sourceUnaryAt_of_mem_window he Z hv hk' v.2.1
    exact ⟨d.val, d.property, v.2.1, v.2.2.1,
      congrArg (fun w => (⟨.inl d, w⟩ : Item5FieldRootAddress n e)) h⟩

end TiltedIsing.Impl.RG.Packet3.Item5FieldRootAddress
