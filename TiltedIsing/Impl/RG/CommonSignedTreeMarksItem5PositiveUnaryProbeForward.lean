-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryMixedForwardFiber
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickProbeRestored

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickTranslatedMass

/-! # Forward columns on the canonical marked unary probe -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5CenteredAddress Item5RemainderSlot

variable {D : KernelChart}

private theorem exists_unaryForwardFiber_of_equal_primitives {j m : ℕ}
    (r : Item5RelativeSourceSlot m) (d : JetKernelOneStepCanonicalSelfIndex)
    (hd : d.datum.external = r.1 + 2) (π : Equiv.Perm (Fin (r.1 + 2)))
    (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (H K : Hist j) (hh : H (Fin.last j) = K (Fin.last j))
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (hΓ : Γ = Γ')
    (g : JetKernelOneStepPairingData D.p)
    (g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (hg : g.value = g')
    (old new marked : Item5RemainderSlot → Item5AddressFamily) :
    let q := r.unaryInput d hd π z
    let addr := sourceUnaryAt h (r.atAnchor 0).word z
    let l := r.2.2 ∘ π ∘ Fin.cast hd
    let x := r.2.1.1 ∘ π ∘ Fin.cast hd
    let B := addr.addressChildren (D := D) H K Γ Γ' d.datum.mask g.value g' l x old new marked
    ∃ out : B.Ix → Option (marked (q.atAnchor 0)).Ix,
      (∀ i, ∃! v, out v = some i) ∧
      ∀ (u : Pt) (ho : Item5SlotTransport old u) (hn : Item5SlotTransport new u)
        (hm : Item5SlotTransport marked u)
        (pull : Item5RelativeOccurrenceTransport marked)
        (_hpull : ∀ s : Item5RelativeSourceSlot m, pull m u s = (hm (s.atAnchor 0)).trans
          (Equiv.cast (congrArg (fun p => (marked p).Ix) (s.atAnchor_eq_translate_zero u).symm)))
        (v : B.Ix) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s : ℝ),
        let x' := fun k => x k + u
        let addr' := translateWord u addr
        let C := addr'.addressChildren (D := D) H K Γ Γ' d.datum.mask g.value g' l x' old new marked
        let moved := addr.translateChildAddresses (D := D) u H K Γ Γ' d.datum.mask
          g.value g' l x ho hn hm v
        trimOccurrenceMass C F w (r.weight κ b s (s / 2) u) moved =
          (out v).elim 0 (fun i =>
            Item5PositiveUnaryColumnIndex.row H Γ g (pull m) F w κ b s u ⟨d, q.2.1, q.2.2, i⟩) := by
  subst Γ'
  subst g'
  exact r.exists_unaryForwardFiber_of_current d hd π h z H K hh Γ g old new marked

/-- On the original canonical unary probe, the translated mass is
bounded by its forward column. Each predecessor occurrence has one
preimage in this probe, and the original gate can only reduce its mass. -/
theorem exists_canonicalUnaryProbe_forward_of_current
    (X Y : Item5PrimitivePrefix D) (j m : ℕ) (r : Item5RelativeSourceSlot m)
    (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = r.1 + 2)
    (π : Equiv.Perm (Fin (r.1 + 2)))
    (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (hg : (X.paired j).value = (Y.paired j).value) :
    let q := r.unaryInput d hd π z
    let p : Item5RemainderSlot := ⟨(r.atAnchor 0).word, r.1 + 2, r.2.2 ∘ π, r.2.1.1 ∘ π⟩
    let a : Item5FieldRootAddress p.degree p.word := ⟨.inl ⟨d, hd⟩, sourceUnaryAt h p.word z⟩
    let old := X.addressRemainder j
    let new := Y.addressRemainder j
    let marked := X.addressRemainderChange Y j
    ∃ out : fieldMarksChildIx X Y j old new marked p a → Option (marked (q.atAnchor 0)).Ix,
      (∀ i, ∃! v, out v = some i) ∧
      ∀ (u : Pt) (v : fieldMarksChildIx X Y j old new marked p a) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s : ℝ),
        let ho := X.translateRemainder u j
        let hn := Y.translateRemainder u j
        let hm := X.translateRemainderChange Y u j
        let pull := D.item5PositiveAddressTransport.marked X Y j
        let moved := translateFieldMarksFiber X Y j u p ho hn hm ⟨a, v⟩
        X.sourceWickProbeMass Y F j true (p.translateSources u) moved w (r.weight κ b s (s / 2) u) ≤
          (out v).elim 0 (fun i =>
            Item5PositiveUnaryColumnIndex.row (j := j) (fun k => X.history k.val) (X.source j) (X.paired j)
              (pull m) F w κ b s u ⟨d, q.2.1, q.2.2, i⟩) := by
  intro q p a old new marked
  let H : Hist j := fun k => X.history k.val
  let K : Hist j := fun k => Y.history k.val
  have hlast : H (Fin.last j) = K (Fin.last j) := hh
  obtain ⟨out, hunique, hforward⟩ := exists_unaryForwardFiber_of_equal_primitives
    r d hd π h z H K hlast (X.source j) (Y.source j) hΓ (X.paired j) (Y.paired j).value hg old new marked
  refine ⟨out, hunique, ?_⟩
  intro u v F w κ b s ho hn hm pull moved
  have hgate := X.sourceWickProbeMass_translate_le_childMass Y F j true u p a v w
    (r.weight κ b s (s / 2) u)
  exact hgate.trans_eq (hforward u ho hn hm pull (fun _ => rfl) v F w κ b s)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
