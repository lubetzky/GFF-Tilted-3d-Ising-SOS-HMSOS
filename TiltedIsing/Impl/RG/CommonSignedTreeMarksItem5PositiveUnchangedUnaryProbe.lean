-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedArity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProbeSlot

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeWickOccurrenceMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickExteriorFactor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickProbeMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickCanonicalRow
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickExteriorProjection
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeWindows

/-! # The original untouched unary row at its complete exterior probe -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5RemainderSlot

variable {D : KernelChart}

/-- The recursive child family of one untouched Wick label. -/
noncomputable abbrev untouchedChildren (X : Item5PrimitivePrefix D) (j : ℕ) (p : Item5RemainderSlot)
    (a : Item5UnmarkedFieldAddress p.degree p.word) : Item5AddressFamily :=
  a.2.addressChildren (D := D) (fun k : Fin (j + 1) => X.history k.val) (X.source j)
    a.1.datum.mask (X.paired j).value (fun i => p.legs (Fin.cast a.1.external_eq i))
    (fun i => p.positions (Fin.cast a.1.external_eq i)) (X.addressRemainder j)

/-- The untouched unary restriction of the original complete-label window. -/
noncomputable def untouchedWindow (D : KernelChart) (j : ℕ)
    (p : Item5RemainderSlot) (F : Item5Cutoff) : Finset (Item5UnmarkedFieldAddress p.degree p.word) :=
  (Item5UnmarkedFieldAddress.window D j (F.1.lattice j) p.positions).filter
    (fun i => decide (i.1.siblings = 0) = true)

/-- The original complete-label gate and the recursive occurrence mass. -/
noncomputable def untouchedProbe (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) (v : fieldRowsIx X j (X.addressRemainder j) p)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) : ENNReal :=
  trimOccurrenceMass (.bind (untouchedWindow D j p) (X.untouchedChildren j p)) F w W v

private theorem untouchedProbe_eq (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) (v : fieldRowsIx X j (X.addressRemainder j) p)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    X.untouchedProbe j p v F w W =
      if v.1 ∈ untouchedWindow D j p F then
        trimOccurrenceMass (X.untouchedChildren j p v.1) F w W v.2 else 0 := by
  have h := trimOccurrenceMass_bind (untouchedWindow D j p) (X.untouchedChildren j p) F w W v
  by_cases hv : v.1 ∈ untouchedWindow D j p F
  · rw [ite_eq_left hv] at h ⊢
    exact h
  · rw [ite_eq_right hv] at h ⊢
    exact h

private theorem untouched_mass_exterior (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) (hp : p.word ≠ [])
    (π : Equiv.Perm (Fin p.degree))
    (v : fieldRowsIx X j (X.addressRemainder j) (p.exteriorProbe D π).slot)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    trimOccurrenceMass (X.unchangedWickAddresses j true p) F w W ⟨π, v⟩ =
      (p.degree.factorial : ENNReal)⁻¹ * X.untouchedProbe j (p.exteriorProbe D π).slot v F w W := by
  let B (σ : Equiv.Perm (Fin p.degree)) :=
    let q := (p.exteriorProbe D σ).slot
    Item5AddressFamily.bind (untouchedWindow D j q) (X.untouchedChildren j q)
  let L (σ : Equiv.Perm (Fin p.degree)) := (B σ).scale (p.exteriorProbe D σ).weight
  have h := trimOccurrenceMass_bind (fun _ => Finset.univ) L F w W ⟨π, v⟩
  rw [ite_eq_left (Finset.mem_univ π)] at h
  exact h.trans ((trimOccurrenceMass_scale (B π) (p.exteriorProbe D π).weight F w W v).trans
    (congrArg (fun x : ENNReal => x * X.untouchedProbe j (p.exteriorProbe D π).slot v F w W)
      (exteriorProbe_enorm_of_nonempty p hp π)))

private theorem untouched_transport_exterior (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) (hp : p.word ≠ []) (u : Pt) (π : Equiv.Perm (Fin p.degree))
    (v : fieldRowsIx X j (X.addressRemainder j) (p.exteriorProbe D π).slot) :
    let R := X.addressRemainder j
    let q := (p.exteriorProbe D π).slot
    let moved := translateFieldRowsFiber X j u q (X.translateRemainder u j) v
    X.translateFieldRows j u (X.translateRemainder u j) p ⟨π, v⟩ =
      ⟨π, Equiv.cast (congrArg (fieldRowsIx X j R)
        (p.exteriorProbe_slot_translate_pos D hp u π).symm) moved⟩ := by
  intro R q moved
  let I (σ : Equiv.Perm (Fin p.degree)) := fieldRowsIx X j R (p.exteriorProbe D σ).slot
  let J (σ : Equiv.Perm (Fin p.degree)) := fieldRowsIx X j R ((p.translateSources u).exteriorProbe D σ).slot
  let K (σ : Equiv.Perm (Fin p.degree)) := fieldRowsIx X j R ((p.exteriorProbe D σ).slot.translateSources u)
  let left (h : p.word = []) (σ : Equiv.Perm (Fin p.degree)) : I σ ≃ J σ :=
    Equiv.cast (congrArg (fieldRowsIx X j R) (p.exteriorProbe_slot_translate_empty D h u σ).symm)
  let move (σ : Equiv.Perm (Fin p.degree)) : I σ ≃ K σ :=
    translateFieldRowsFiber X j u (p.exteriorProbe D σ).slot (X.translateRemainder u j)
  let align (h : p.word ≠ []) (σ : Equiv.Perm (Fin p.degree)) : K σ = J σ :=
    congrArg (fieldRowsIx X j R) (p.exteriorProbe_slot_translate_pos D h u σ).symm
  have hv := @sigmaRightChildDite _ I J K _ _ left move align hp π v
  have hab : HEq (move π v) (Equiv.cast (align hp π) (move π v)) := (cast_heq _ _).symm
  unfold translateFieldRows
  exact Sigma.ext rfl (hv.trans hab)

private theorem relativeRow_on_slotMove {m : ℕ} (A : Item5RemainderSlot → Item5AddressFamily)
    (move : ∀ u p, (A p).Ix ≃ (A (p.translateSources u)).Ix)
    (r : Item5RelativeSourceSlot m) (u : Pt) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (v : (A (r.atAnchor 0)).Ix) :
    let T (u : Pt) (r : Item5RelativeSourceSlot m) := (move u (r.atAnchor 0)).trans
      (Equiv.cast (congrArg (fun p => (A p).Ix) (r.atAnchor_eq_translate_zero u).symm))
    item5RelativeOccurrenceRow A T F w κ b s t u ⟨r, v⟩ =
      trimOccurrenceMass (A ((r.atAnchor 0).translateSources u)) F w (r.weight κ b s t u)
        (move u (r.atAnchor 0) v) := by
  intro T
  exact trimOccurrenceMass_cast_slot A (r.atAnchor_eq_translate_zero u).symm
    F w (r.weight κ b s t u) (move u (r.atAnchor 0) v)

private theorem relativeUnchangedUnaryRow_translatedMass (X : Item5PrimitivePrefix D) (j m : ℕ)
    (r : Item5RelativeSourceSlot m) (u : Pt) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let A := X.unchangedWickAddresses j true
    let q := r.atAnchor 0
    ∀ v : (A q).Ix,
      item5RelativeOccurrenceRow A (X.unchangedWickTransport j m) F w κ b s t u ⟨r, v⟩ =
        trimOccurrenceMass (A (q.translateSources u)) F w (r.weight κ b s t u)
          (X.translateFieldRows j u (X.translateRemainder u j) q v) := by
  intro A q v
  let move (u : Pt) (p : Item5RemainderSlot) : (A p).Ix ≃ (A (p.translateSources u)).Ix :=
    X.translateFieldRows j u (X.translateRemainder u j) p
  let T (u : Pt) (r : Item5RelativeSourceSlot m) := (move u (r.atAnchor 0)).trans
    (Equiv.cast (congrArg (fun p => (A p).Ix) (r.atAnchor_eq_translate_zero u).symm))
  change item5RelativeOccurrenceRow A T F w κ b s t u ⟨r, v⟩ = _
  exact relativeRow_on_slotMove A move r u F w κ b s t v

private theorem untouched_translated_exterior (X : Item5PrimitivePrefix D) (j : ℕ)
    (q : Item5RemainderSlot) (hq : q.word ≠ []) (u : Pt)
    (π : Equiv.Perm (Fin q.degree))
    (v : fieldRowsIx X j (X.addressRemainder j) (q.exteriorProbe D π).slot)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    let A := X.unchangedWickAddresses j true
    let p := (q.exteriorProbe D π).slot
    let v' := translateFieldRowsFiber X j u p (X.translateRemainder u j) v
    trimOccurrenceMass (A (q.translateSources u)) F w W
      (X.translateFieldRows j u (X.translateRemainder u j) q ⟨π, v⟩) =
      (q.degree.factorial : ENNReal)⁻¹ * X.untouchedProbe j (p.translateSources u) v' F w W := by
  intro A p v'
  let R := X.addressRemainder j
  have hq' : (q.translateSources u).word ≠ [] := fun h => hq (List.map_eq_nil_iff.mp h)
  have hp := q.exteriorProbe_slot_translate_pos D hq u π
  let c := Equiv.cast (congrArg (fieldRowsIx X j R) hp.symm) v'
  have hi : X.translateFieldRows j u (X.translateRemainder u j) q ⟨π, v⟩ = ⟨π, c⟩ :=
    X.untouched_transport_exterior j q hq u π v
  have h₁ := X.untouched_mass_exterior j (q.translateSources u) hq' π c F w W
  have h₂ := probeMass_eq_of_heq (fun q a => X.untouchedProbe j q a F w W) hp c v'
    (cast_heq _ _)
  have h₀ := congrArg (trimOccurrenceMass (X.unchangedWickAddresses j true (q.translateSources u)) F w W) hi
  have hf : ((q.translateSources u).degree.factorial : ENNReal)⁻¹ = (q.degree.factorial : ENNReal)⁻¹ :=
    rfl
  calc
    _ = trimOccurrenceMass (X.unchangedWickAddresses j true (q.translateSources u)) F w W ⟨π, c⟩ := h₀
    _ = ((q.translateSources u).degree.factorial : ENNReal)⁻¹ *
        X.untouchedProbe j ((q.translateSources u).exteriorProbe D π).slot c F w W := h₁
    _ = _ := congrArg₂ (fun x y : ENNReal => x * y) hf h₂

private theorem relativeUnchangedUnaryRow_original_probe (X : Item5PrimitivePrefix D) (j m : ℕ)
    (r : Item5RelativeSourceSlot m) (u : Pt) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (π : Equiv.Perm (Fin (r.1 + 2))) :
    let R := X.addressRemainder j
    let q := r.atAnchor 0
    let p := (q.exteriorProbe D π).slot
    ∀ v : fieldRowsIx X j R p,
      let v' := translateFieldRowsFiber X j u p (X.translateRemainder u j) v
      item5RelativeOccurrenceRow (X.unchangedWickAddresses j true) (X.unchangedWickTransport j m)
        F w κ b s t u ⟨r, ⟨π, v⟩⟩ =
        (q.degree.factorial : ENNReal)⁻¹ *
          X.untouchedProbe j (p.translateSources u) v' F w (r.weight κ b s t u) := by
  intro R q p v v'
  have hq : q.word ≠ [] := by
    change (r.atAnchor 0).word ≠ []
    rw [r.atAnchor_zero]
    exact List.cons_ne_nil _ _
  have h₀ := X.relativeUnchangedUnaryRow_translatedMass j m r u F w κ b s t ⟨π, v⟩
  have h₁ := X.untouched_translated_exterior j q hq u π v F w (r.weight κ b s t u)
  exact h₀.trans h₁

/-- The original relative unary row evaluates the same complete label at
the restored anchor, with the exterior factorial outside its mass. -/
theorem relativeUnchangedUnaryRow_eq_probe (X : Item5PrimitivePrefix D) (j m : ℕ)
    (r : Item5RelativeSourceSlot m) (u : Pt) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (π : Equiv.Perm (Fin (r.1 + 2))) (p : Item5RemainderSlot)
    (hp : ((r.atAnchor 0).exteriorProbe D π).slot = p)
    (v : fieldRowsIx X j (X.addressRemainder j) p) :
    let R := X.addressRemainder j
    let v₀ := Equiv.cast (congrArg (fieldRowsIx X j R) hp.symm) v
    let v' := translateFieldRowsFiber X j u p (X.translateRemainder u j) v
    item5RelativeOccurrenceRow (X.unchangedWickAddresses j true) (X.unchangedWickTransport j m)
      F w κ b s t u ⟨r, ⟨π, v₀⟩⟩ =
      (((r.atAnchor 0).degree).factorial : ENNReal)⁻¹ *
        X.untouchedProbe j (p.translateSources u) v' F w (r.weight κ b s t u) := by
  subst p
  exact X.relativeUnchangedUnaryRow_original_probe j m r u F w κ b s t π v

/-- A label excluded at the original anchor is still excluded after
transport on the same common cutoff. -/
theorem untouchedProbe_translate_zero (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) (u : Pt) (v : fieldRowsIx X j (X.addressRemainder j) p)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (hv : v.1 ∉ untouchedWindow D j p F) :
    X.untouchedProbe j (p.translateSources u)
      (translateFieldRowsFiber X j u p (X.translateRemainder u j) v) F w W = 0 := by
  rcases v with ⟨a, c⟩
  let a' : Item5UnmarkedFieldAddress p.degree (p.translateSources u).word :=
    ⟨a.1, Item5CenteredUnmarkedAddress.translateWord u a.2⟩
  let v' := translateFieldRowsFiber X j u p (X.translateRemainder u j) ⟨a, c⟩
  have hl : v'.1 = a' := rfl
  have hm : a' ∉ untouchedWindow D j (p.translateSources u) F := by
    intro hm
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hm
    exact hv (Finset.mem_filter.mpr
      ⟨(Item5UnmarkedFieldAddress.translate_sources_mem_window D j (F.1.lattice j)
        p.positions u a).mp h₁, h₂⟩)
  have hm' : v'.1 ∉ untouchedWindow D j (p.translateSources u) F := fun h => hm (hl ▸ h)
  rw [X.untouchedProbe_eq]
  exact ite_eq_right hm'

/-- Forget the complete exterior label gate while retaining the
recursive cutoff, complete signed factor, and weights of the translated
child occurrence. -/
theorem untouchedProbe_translate_le_child (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) (u : Pt) (a : Item5UnmarkedFieldAddress p.degree p.word)
    (v : (X.untouchedChildren j p a).Ix)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    let a' : Item5UnmarkedFieldAddress p.degree (p.translateSources u).word :=
      ⟨a.1, Item5CenteredUnmarkedAddress.translateWord u a.2⟩
    let moved := a.2.translateChildAddresses (D := D) u (fun k : Fin (j + 1) => X.history k.val)
      (X.source j) a.1.datum.mask (X.paired j).value (fun i => p.legs (Fin.cast a.1.external_eq i))
      (fun i => p.positions (Fin.cast a.1.external_eq i)) (X.translateRemainder u j) v
    X.untouchedProbe j (p.translateSources u)
        (translateFieldRowsFiber X j u p (X.translateRemainder u j) ⟨a, v⟩) F w W ≤
      trimOccurrenceMass (X.untouchedChildren j (p.translateSources u) a') F w W moved := by
  intro a' moved
  let v' := translateFieldRowsFiber X j u p (X.translateRemainder u j) ⟨a, v⟩
  have hv : v' = ⟨a', moved⟩ := rfl
  change X.untouchedProbe j (p.translateSources u) v' F w W ≤ _
  rw [hv, X.untouchedProbe_eq]
  split
  · exact le_rfl
  · exact zero_le

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
