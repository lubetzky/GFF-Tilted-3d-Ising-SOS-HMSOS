-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCanonicalLabel
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectionTransport

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestLift

/-! # The forward relative column of a selected unary Wick child -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5RelativeSourceSlot

open Item5CenteredAddress Item5RemainderSlot

private theorem legs_eq_cast {a b : Item5RemainderSlot} (h : a = b) :
    a.legs = b.legs ∘ Fin.cast (congrArg Item5RemainderSlot.degree h) := by
  subst b
  rfl

/-- At a canonical relative unary label, the transported child mass reads
the forward column's predecessor at the restored absolute source anchor.
The zero requests remain zero under the same transport. -/
theorem exists_unaryColumn_projection {D : KernelChart} {j m : ℕ}
    (r : Item5RelativeSourceSlot m) (d : JetKernelOneStepCanonicalSelfIndex)
    (hd : d.datum.external = r.1 + 2) (π : Equiv.Perm (Fin (r.1 + 2)))
    (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) :
    let q := r.unaryInput d hd π z
    let e := (r.atAnchor 0).word
    let addr := sourceUnaryAt h e z
    let l := r.2.2 ∘ π ∘ Fin.cast hd
    let x := r.2.1.1 ∘ π ∘ Fin.cast hd
    let B := addr.addressChildren (D := D) H H Γ Γ d.datum.mask g g l x old new marked
    ∃ out : B.Ix → Option (marked (q.atAnchor 0)).Ix,
      (∀ i, ∃! v, out v = some i) ∧
      ∀ (u : Pt) (ho : Item5SlotTransport old u) (hn : Item5SlotTransport new u)
        (hm : Item5SlotTransport marked u) (v : B.Ix) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal),
        let x' := fun k => x k + u
        let addr' := translateWord u addr
        let C := addr'.addressChildren (D := D) H H Γ Γ d.datum.mask g g l x' old new marked
        let moved := addr.translateChildAddresses (D := D) u H H Γ Γ d.datum.mask
          g g l x ho hn hm v
        let T := (hm (q.atAnchor 0)).trans
          (Equiv.cast (congrArg (fun s => (marked s).Ix) (q.atAnchor_eq_translate_zero u).symm))
        let child := q.atAnchor u
        let a := if d.datum.mask 0 (child.legs ∘ Fin.cast (d.datum.length 0)) then
          (1 + KernelChart.z H)⁻¹ ^ (child.degree / 2) else 0
        trimOccurrenceMass C F w W moved = (out v).elim 0 (fun i =>
          ‖addr'.wickFactor (D := D) H H Γ Γ d.datum.mask g g l x'‖ₑ *
            (‖a‖ₑ * trimOccurrenceMass (marked child) F w W (T i))) := by
  intro q e addr l x B
  let s := addr.childSlot l x 0
  let ζ := if d.datum.mask 0 s.legs then (1 + KernelChart.z H)⁻¹ ^ (s.degree / 2) else 0
  have hs : q.atAnchor 0 = s := r.unaryInput_atAnchor_zero d hd π h z
  let cast₀ := Equiv.cast (congrArg (fun p => (marked p).Ix) hs.symm)
  have hk : addr.2.2.2.2 = .inl 0 := rfl
  have hc : addr.2.2.2.1 0 (Finset.mem_univ 0) = .regular := rfl
  have ha : addr.childRequests (D := D) H H Γ Γ d.datum.mask l x 0 =
      unaryInheritedRequests s ζ := addr.unaryRequests_eq H Γ d.datum.mask l x hk hc
  obtain ⟨f, hf, _⟩ := addr.exists_unaryOccurrenceProjection_of_requests H Γ d.datum.mask
    g l x old new marked hk s ζ ha
  refine ⟨fun v => (f v).map cast₀, ?_, ?_⟩
  · intro i
    let k := cast₀.symm i
    have hmap (v : B.Ix) : (f v).map cast₀ = some i ↔ f v = some k := by
      cases hfv : f v with
      | none => simp only [Option.map_none, reduceCtorEq]
      | some p =>
        simp only [Option.map_some, Option.some.injEq]
        exact ⟨fun hp => cast₀.injective (hp.trans (cast₀.apply_symm_apply i).symm),
          fun hp => (congrArg cast₀ hp).trans (cast₀.apply_symm_apply i)⟩
    obtain ⟨v, hv, huv⟩ := addr.existsUnique_unaryChild_marked_request H H Γ Γ
      d.datum.mask g g l x old new marked hk s ζ ha k
    exact ⟨v, (hmap v).mpr ((hf v k).mpr hv),
      fun v' hv' => huv v' ((hf v' k).mp ((hmap v').mp hv'))⟩
  · intro u ho hn hm v F w W x' addr' C moved T child a
    let s' := addr'.childSlot l x' 0
    let ζ' := if d.datum.mask 0 s'.legs then (1 + KernelChart.z H)⁻¹ ^ (s'.degree / 2) else 0
    have hs' : child = s' := r.unaryInput_atAnchor d hd π u h z
    have ht : s' = s.translateSources u := addr.childSlot_translateWord u l x 0
    have hk' : addr'.2.2.2.2 = .inl 0 := hk
    have hc' : addr'.2.2.2.1 0 (Finset.mem_univ 0) = .regular := hc
    have hb₀ : addr'.childRequests (D := D) H H Γ Γ d.datum.mask l x' 0 =
        unaryInheritedRequests s' ζ' := addr'.unaryRequests_eq H Γ d.datum.mask l x' hk' hc'
    have hb : addr'.childRequests (D := D) H H Γ Γ d.datum.mask l x' 0 =
        unaryInheritedRequests (s.translateSources u) ζ' :=
      hb₀.trans (congrArg (fun c => unaryInheritedRequests c ζ') ht)
    obtain ⟨f', hf', hmass⟩ := addr'.exists_unaryOccurrenceProjection_of_requests H Γ d.datum.mask
      g l x' old new marked hk' (s.translateSources u) ζ' hb
    have hfmove : f' moved = (f v).map (hm s) :=
      addr.unaryOccurrenceProjection_translate_of_specs u H Γ d.datum.mask g l x ho hn hm hk
        s ζ ζ' ha hb f f' hf hf' v
    have hmass' := hmass F w W moved
    change trimOccurrenceMass C F w W moved = _ at hmass'
    rw [hfmove] at hmass'
    refine hmass'.trans ?_
    dsimp only
    cases f v with
    | none => rfl
    | some i =>
      simp only [Option.map_some, Option.elim]
      have hlegs : s'.legs = child.legs ∘ Fin.cast (d.datum.length 0) :=
        legs_eq_cast hs'.symm
      have hdeg : s'.degree = child.degree := d.datum.length 0
      have hζ' : ζ' = a := by
        change (if d.datum.mask 0 s'.legs then _ else 0) =
          (if d.datum.mask 0 (child.legs ∘ Fin.cast (d.datum.length 0)) then _ else 0)
        rw [hlegs, hdeg]
      have hi := r.unaryInput_transport d hd π u h z marked hm i
      let i' := Equiv.cast (congrArg (fun p => (marked p).Ix) ht.symm) (hm s i)
      let i'' := Equiv.cast (congrArg (fun p => (marked p).Ix) hs'.symm) i'
      have hi'' : i'' = T (cast₀ i) := hi
      have h₁ : HEq (hm s i) i' :=
        (cast_heq (congrArg (fun p => (marked p).Ix) ht.symm) (hm s i)).symm
      have h₂ : HEq i' i'' :=
        (cast_heq (congrArg (fun p => (marked p).Ix) hs'.symm) i').symm
      have h₃ : HEq (hm s i) (T (cast₀ i)) := (h₁.trans h₂).trans (heq_of_eq hi'')
      have hmassEq := trimOccurrenceMass_eq_of_heq
        (congrArg marked (ht.symm.trans hs'.symm)) F w W h₃
      rw [hζ', hmassEq]

end TiltedIsing.Impl.RG.Packet3.Item5RelativeSourceSlot
