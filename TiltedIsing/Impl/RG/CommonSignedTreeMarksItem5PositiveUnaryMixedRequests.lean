-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryOccurrenceMap

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryOccurrenceMap
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryStep
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryChildTransport
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestLift

/-! # The third unary request with distinct predecessor histories -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

open Item5ChildRequest
open Item5RemainderSlot (trimOccurrenceMass)

/-- Equal current data give the same three unary requests even when
the two primitive cursors store different earlier history entries.
The normalized marked remainder is the only nonzero request. -/
theorem unaryRequests_eq_of_current {D : KernelChart} {j q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H K : Hist j)
    (hh : H (Fin.last j) = K (Fin.last j))
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hm : addr.2.2.2.2 = .inl 0) (hc : addr.2.2.2.1 0 (Finset.mem_univ 0) = .regular) :
    let s := addr.childSlot l x 0
    let ζ := if mask 0 s.legs then (1 + KernelChart.z H)⁻¹ ^ (s.degree / 2) else 0
    addr.childRequests (D := D) H K Γ Γ mask l x 0 = unaryInheritedRequests s ζ := by
  intro s ζ
  have hz : KernelChart.z K = KernelChart.z H := congrArg Prod.snd hh.symm
  have hlocal (w : SourceWord) (c : Item5InputComponent) :=
    localComponent_eq_last (D := D) H K hh Γ w c
  simp only [childRequests, Item5CenteredState.childPart, hlocal, hz, hm, hc, true_and,
    ite_true, sub_self, unaryInheritedRequests, s, ζ]

/-- Project the actual mixed unary child onto its third request. This
projection is chosen before the cutoff and keeps the exact mixed
history parameters on the original child carrier. -/
theorem exists_unaryOccurrenceProjection_mixed_of_requests
    {D : KernelChart} {j q n : ℕ} {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    {e : SourceWord} (addr : Item5CenteredAddress a e)
    (H K : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (hk : addr.2.2.2.2 = .inl 0) (s : Item5RemainderSlot) (ζ : ℂ)
    (ha : addr.childRequests (D := D) H K Γ Γ' mask l x 0 = unaryInheritedRequests s ζ) :
    let A := addr.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked
    ∃ out : A.Ix → Option (marked s).Ix,
      (∀ (v : A.Ix) (i : (marked s).Ix),
        out v = some i ↔ HEq (v 0) (unaryInheritedMarkedIndex old new marked s ζ i)) ∧
      ∀ (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
        (W : ENNReal) (v : A.Ix),
        trimOccurrenceMass A F w W v = (out v).elim 0
          (fun i => ‖addr.wickFactor (D := D) H K Γ Γ' mask g g' l x‖ₑ *
            (‖ζ‖ₑ * trimOccurrenceMass (marked s) F w W i)) := by
  let links := item5WickLinks j addr.2.1.2.val
    (Prod.snd ∘ jetKernelOneStepOccurrences addr.2.2.1 l x)
  have hnil : links = [] :=
    List.length_eq_zero_iff.mp
      (List.length_ofFn.trans
        (renormalizedVertexBBF_residual_degree addr.2.1.1.property addr.2.1.2.val).1)
  unfold addressChildren
  dsimp only
  refine exists_projection_of_unaryProduct _ _ links hnil old new marked s ζ ?_
  simp only [hk, decide_true, Bool.true_eq_false, and_false, ite_false, ha]

/-- The mixed unary projection retains one predecessor choice across
all translated anchors. The same original request position supplies the
mass at the restored anchor, where both earlier histories are still
attached to the actual child carrier. -/
theorem exists_unaryMovedOccurrenceProjection_mixed_of_requests
    {D : KernelChart} {j q n : ℕ} {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    {e : SourceWord} (addr : Item5CenteredAddress a e)
    (H K : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (hk : addr.2.2.2.2 = .inl 0) (s : Item5RemainderSlot) (ζ : ℂ)
    (ha : addr.childRequests (D := D) H K Γ Γ' mask l x 0 = unaryInheritedRequests s ζ) :
    let A := addr.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked
    ∃ out : A.Ix → Option (marked s).Ix,
      (∀ i, ∃! v, out v = some i) ∧
      ∀ (t : Pt) (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
        (hm : Item5SlotTransport marked t) (ζ' : ℂ),
        let addr' := (translateWord t) addr
        let x' := fun k => x k + t
        let B := addr'.addressChildren (D := D) H K Γ Γ' mask g g' l x' old new marked
        addr'.childRequests (D := D) H K Γ Γ' mask l x' 0 =
            unaryInheritedRequests (s.translateSources t) ζ' →
        ∀ (F : Item5Cutoff)
          (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
          (W : ENNReal) (v : A.Ix),
          let i' := addr.translateChildAddresses (D := D) t H K Γ Γ' mask g g' l x ho hn hm v
          trimOccurrenceMass B F w W i' = (out v).elim 0 (fun i =>
            ‖addr'.wickFactor (D := D) H K Γ Γ' mask g g' l x'‖ₑ *
              (‖ζ'‖ₑ * trimOccurrenceMass (marked (s.translateSources t)) F w W (hm s i))) := by
  intro A
  obtain ⟨out, hout, _⟩ := addr.exists_unaryOccurrenceProjection_mixed_of_requests H K Γ Γ'
    mask g g' l x old new marked hk s ζ ha
  have huniq (i : (marked s).Ix) : ∃! v, out v = some i := by
    obtain ⟨v, hv, hu⟩ := addr.existsUnique_unaryChild_marked_request H K Γ Γ'
      mask g g' l x old new marked hk s ζ ha i
    exact ⟨v, (hout v i).mpr hv, fun b hb => hu b ((hout b i).mp hb)⟩
  refine ⟨out, huniq, ?_⟩
  intro t ho hn hm ζ' addr' x' B hb F w W v i'
  let T : A.Ix ≃ B.Ix := addr.translateChildAddresses (D := D) t H K Γ Γ' mask g g' l x ho hn hm
  have hk' : addr'.2.2.2.2 = .inl 0 := hk
  obtain ⟨out', hout', hmass⟩ := addr'.exists_unaryOccurrenceProjection_mixed_of_requests H K Γ Γ'
    mask g g' l x' old new marked hk' (s.translateSources t) ζ' hb
  have hSome (v₀ : A.Ix) (i : (marked s).Ix) (hi : out v₀ = some i) :
      out' (T v₀) = some (hm s i) := by
    let R (as : List Item5ChildRequest) := (addressList old new marked none as).Ix
    let b := unaryInheritedMarkedIndex old new marked s ζ i
    let b' := unaryInheritedMarkedIndex old new marked (s.translateSources t) ζ' (hm s i)
    have hcast : HEq ((Equiv.cast (congrArg R ha)).symm b) b := cast_heq (congrArg R ha).symm b
    have hcast' : HEq ((Equiv.cast (congrArg R hb)).symm b') b' := cast_heq (congrArg R hb).symm b'
    have hv := ((hout v₀ i).mp hi).trans hcast.symm
    have hT := addr.translateChildAddresses_unary_marked_apply t H K Γ Γ' mask g g' l x
      ho hn hm hk s ζ ζ' ha hb v₀ i hv
    exact (hout' (T v₀) (hm s i)).mpr (hT.trans hcast')
  have hMap : out' (T v) = (out v).map (hm s) := by
    cases hv : out v with
    | some i => exact hSome v i hv
    | none =>
      cases hx : out' (T v) with
      | none => rfl
      | some i' =>
        let i := (hm s).symm i'
        obtain ⟨v₀, hv₀, _⟩ := huniq i
        have hmoved := (hSome v₀ i hv₀).trans (congrArg some ((hm s).apply_symm_apply i'))
        obtain ⟨_, _, hu⟩ := addr'.existsUnique_unaryChild_marked_request H K Γ Γ'
          mask g g' l x' old new marked hk' (s.translateSources t) ζ' hb i'
        have he := T.injective ((hu (T v) ((hout' (T v) i').mp hx)).trans
          (hu (T v₀) ((hout' (T v₀) i').mp hmoved)).symm)
        rw [he, hv₀] at hv
        cases hv
  have he := hmass F w W (T v)
  rw [hMap] at he
  exact he.trans (by cases out v <;> rfl)

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
