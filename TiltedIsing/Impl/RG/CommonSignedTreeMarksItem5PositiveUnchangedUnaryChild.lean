-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedArity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumnFibre

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceRequest
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedSourceChannel
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingUnaryProduction
import Mathlib.Tactic

/-! # The predecessor occurrence of the untouched unary child -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress

open Item5ChildRequest Item5RemainderSlot

variable {D : KernelChart} {j q n : ℕ}
  {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)} {e : SourceWord}

/-- The canonical untouched label keeps the whole ordered word and the
complete Wick channel. -/
noncomputable def unaryAt (h : ChannelIx a) (e : SourceWord) (z : Fin (q + q) → JetLeg × Pt) :
    Item5CenteredUnmarkedAddress a e :=
  ⟨fun _ => 0, h, z, fun _ _ => .regular⟩

/-- The untouched Wick factor is the complete inherited Wick factor at
identical current primitives. -/
theorem unaryAt_wickFactor (h : ChannelIx a) (z : Fin (q + q) → JetLeg × Pt)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (unaryAt h e z).wickFactor (D := D) H Γ mask g l x =
      (Item5CenteredAddress.sourceUnaryAt h e z).wickFactor (D := D) H H Γ Γ mask g g l x := by
  exact ((Item5CenteredAddress.sourceUnaryAt h e z).wickFactor_inherited_eq_channel
    (D := D) H H Γ Γ mask g g l x 0 rfl).symm

/-- The only possibly nonzero request is the old remainder, since the
positive contracted child has more than two legs. The local request
retains its original index. -/
theorem unaryAt_requests (he : e ≠ []) (d : JetKernelOneStepCanonicalSelfIndex)
    (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (l : Fin d.datum.external → JetLeg) (x : Fin d.datum.external → Pt) :
    let v := unaryAt h e z
    let s := v.childSlot l x 0
    let ζ := if d.datum.mask 0 s.legs then (1 + KernelChart.z H)⁻¹ ^ (s.degree / 2) else 0
    v.childRequests (D := D) H Γ d.datum.mask l x 0 = [.localTerm 0, .oldRemainder s ζ] := by
  intro v s ζ
  have hword : s.word = e := subword_fin_one _ _ _
  have hpos : s.word ≠ [] := fun hnil => he (hword.symm.trans hnil)
  have htot := d.datum.total_degree
  simp only [Fin.sum_univ_one] at htot
  change d.1 + 2 = d.datum.pairs + d.datum.pairs + d.datum.external at htot
  have hs : s.degree = d.1 + 2 := d.datum.length 0
  have hq := d.pairs_pos
  have hret : 2 ≤ d.datum.external := d.datum.nonconstant
  have hn : s.degree ≠ 2 := by omega
  let Z := jetKernelOneStepOccurrences z l x
  have hl := @Item5CenteredState.childPart_local_regular D j 0 d.datum.pairs
    d.datum.external H Γ s.word hpos d.datum.family d.datum.mask 0 Z
  have hl' : (Item5CenteredState.localState D).childPart H Γ s.word .regular
      d.datum.family d.datum.mask 0 Z (.inr ()) = 0 := by
    refine hl.trans ?_
    have hz := Item5CenteredAddress.localPrepared_eq_zero_at_contracted_degree
      (D := D) H Γ s.word hpos hn s.legs s.positions
    change (if d.datum.mask 0 s.legs then (Item5CenteredState.localState D).prepared
      H Γ s.word s.degree s.legs s.positions else 0) = 0
    rw [hz, ite_self]
  change [Item5ChildRequest.localTerm ((Item5CenteredState.localState D).childPart H Γ s.word
    .regular d.datum.family d.datum.mask 0 Z (.inr ())), .oldRemainder s
      (if Item5InputComponent.regular = Item5InputComponent.regular ∧ d.datum.mask 0 s.legs
        then (1 + KernelChart.z H)⁻¹ ^ (s.degree / 2) else 0)] = _
  simp only [hl', eq_self, true_and, ζ]

/-- The two requests of the untouched unary child in their original order. -/
noncomputable def unaryRequestFamily (A : Item5RemainderSlot → Item5AddressFamily)
    (s : Item5RemainderSlot) (localCoeff oldCoeff : ℂ) : Item5AddressFamily :=
  addressList A (fun _ => .single 0) (fun _ => .single 0) none
    [.localTerm localCoeff, .oldRemainder s oldCoeff]

private theorem unaryRequestMass_cases (A : Item5RemainderSlot → Item5AddressFamily)
    (s : Item5RemainderSlot) (ζ : ℂ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : (unaryRequestFamily A s 0 ζ).Ix) :
    trimOccurrenceMass (unaryRequestFamily A s 0 ζ) F w W v = 0 ∨
      ∃ i : (A s).Ix, v = ⟨1, i⟩ ∧
        trimOccurrenceMass (unaryRequestFamily A s 0 ζ) F w W v =
          ‖ζ‖ₑ * trimOccurrenceMass (A s) F w W i := by
  let R : List Item5ChildRequest := [.localTerm 0, .oldRemainder s ζ]
  let B (k : Fin 2) := addressFamily A (fun _ => .single 0) (fun _ => .single 0) none (R.get k)
  rcases v with ⟨k, v⟩
  have he := Item5CenteredAddress.bindUniv_occurrenceMass B F w W ⟨k, v⟩
  fin_cases k
  · left
    exact he.trans (by simp [B, R, trimOccurrenceMass, addressFamily, Item5AddressFamily.single])
  · exact Or.inr ⟨v, rfl, he.trans
      (Item5CenteredAddress.scale_occurrenceMass (A s) ζ F w W v)⟩

/-- Reading the child indexed by 0 retains the ordered request index,
including the zero local term. -/
noncomputable def unaryAt_childEquiv (he : e ≠ []) (d : JetKernelOneStepCanonicalSelfIndex)
    (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin d.datum.external → JetLeg) (x : Fin d.datum.external → Pt)
    (A : Item5RemainderSlot → Item5AddressFamily) :
    let v := unaryAt h e z
    let s := v.childSlot l x 0
    let ζ := if d.datum.mask 0 s.legs then (1 + KernelChart.z H)⁻¹ ^ (s.degree / 2) else 0
    (v.addressChildren (D := D) H Γ d.datum.mask g l x A).Ix ≃
      (unaryRequestFamily A s 0 ζ).Ix := by
  intro v s ζ
  let B (i : Fin 1) := addressList A (fun _ => .single 0) (fun _ => .single 0)
    (if j ≠ 0 ∧ subword e v.1 i = [] then some j else none)
    (v.childRequests (D := D) H Γ d.datum.mask l x i)
  let U := unaryRequestFamily A s 0 ζ
  have hw : subword e v.1 0 = e := by simp [subword, v, unaryAt]
  have hs : subword e v.1 0 ≠ [] := fun hz => he (hw.symm.trans hz)
  have hB : B 0 = U := by
    dsimp only [B, U, unaryRequestFamily]
    rw [ite_eq_right (fun h => hs h.2), unaryAt_requests he d h z H Γ l x]
  exact (Equiv.piUnique fun i => (B i).Ix).trans (Equiv.cast (congrArg Item5AddressFamily.Ix hB))

/-- On an untouched positive unary row, only the original old request
can carry mass. The Wick factor is evaluated with all its signs first. -/
theorem unaryAt_childMass_cases (he : e ≠ []) (d : JetKernelOneStepCanonicalSelfIndex)
    (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin d.datum.external → JetLeg) (x : Fin d.datum.external → Pt)
    (A : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    let v := unaryAt h e z
    let s := v.childSlot l x 0
    let ζ := if d.datum.mask 0 s.legs then (1 + KernelChart.z H)⁻¹ ^ (s.degree / 2) else 0
    let B := v.addressChildren (D := D) H Γ d.datum.mask g l x A
    let E := unaryAt_childEquiv (D := D) he d h z H Γ g l x A
    ∀ i : B.Ix, trimOccurrenceMass B F w W i = 0 ∨
      ∃ k : (A s).Ix, E i = ⟨1, k⟩ ∧ trimOccurrenceMass B F w W i =
        ‖v.wickFactor (D := D) H Γ d.datum.mask g l x‖ₑ *
          (‖ζ‖ₑ * trimOccurrenceMass (A s) F w W k) := by
  intro v s ζ B E i
  let C (a : Fin 1) := addressList A (fun _ => .single 0) (fun _ => .single 0)
    (if j ≠ 0 ∧ subword e v.1 a = [] then some j else none)
    (v.childRequests (D := D) H Γ d.datum.mask l x a)
  let K := v.wickFactor (D := D) H Γ d.datum.mask g l x
  let links := item5WickLinks j v.2.1.2.val (Prod.snd ∘ jetKernelOneStepOccurrences z l x)
  have hnil : links = [] := List.length_eq_zero_iff.mp
    (List.length_ofFn.trans (renormalizedVertexBBF_residual_degree v.2.1.1.property v.2.1.2.val).1)
  have hw : subword e v.1 0 = e := by simp [subword, v, unaryAt]
  have hs : subword e v.1 0 ≠ [] := fun hz => he (hw.symm.trans hz)
  have hC : C 0 = unaryRequestFamily A s 0 ζ := by
    dsimp only [C, unaryRequestFamily]
    rw [ite_eq_right (fun h => hs h.2), unaryAt_requests he d h z H Γ l x]
  have hE : HEq (i 0) (E i) := by
    change HEq (i 0) (cast _ (i 0))
    exact (cast_heq _ _).symm
  have hmass := Item5CenteredAddress.unaryProductWithLinks_occurrenceMass_eq C K links hnil F w W i
  have h := Item5CenteredAddress.trimOccurrenceMass_eq_of_heq hC F w W hE
  have heq : trimOccurrenceMass B F w W i =
      ‖K‖ₑ * trimOccurrenceMass (unaryRequestFamily A s 0 ζ) F w W (E i) :=
    hmass.trans (congrArg (‖K‖ₑ * ·) h)
  rcases unaryRequestMass_cases A s ζ F w W (E i) with hz | ⟨k, hk, hw⟩
  · exact Or.inl (heq.trans (by rw [hz, mul_zero]))
  · exact Or.inr ⟨k, hk, heq.trans (congrArg (‖K‖ₑ * ·) hw)⟩

end TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress
