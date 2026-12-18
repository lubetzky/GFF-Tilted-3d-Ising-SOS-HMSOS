-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryInverse
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryForward
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimGeometry

/-! # Relative input coordinates for the actual positive unary column -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3.Item5RelativeSourceSlot

variable {m : ℕ}

/-- The sole child retains the ordered source tuple. Its relative
position and leg labels come from the original complete Wick word. -/
noncomputable def unaryInput (r : Item5RelativeSourceSlot m)
    (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = r.1 + 2)
    (π : Equiv.Perm (Fin (r.1 + 2)))
    (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt) :
    Item5RelativeSourceSlot m :=
  let l := r.2.2 ∘ π ∘ Fin.cast hd
  let x := r.2.1.1 ∘ π ∘ Fin.cast hd
  let q := jetKernelOneStepOccurrences z l x
  let f (i : Fin (d.1 + 2)) := q ((d.datum.family.words 0).get (Fin.cast (d.datum.length 0).symm i))
  ⟨d.1, (Prod.snd ∘ f, r.2.1.2), Prod.fst ∘ f⟩

/-- Restoring the relative child at the parent pin gives precisely the
allocated unary request, including every repeated edge in order. -/
theorem unaryInput_atAnchor_zero (r : Item5RelativeSourceSlot m)
    (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = r.1 + 2)
    (π : Equiv.Perm (Fin (r.1 + 2)))
    (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt) :
    let e := (r.atAnchor 0).word
    let v := Item5CenteredAddress.sourceUnaryAt h e z
    let l := r.2.2 ∘ π ∘ Fin.cast hd
    let x := r.2.1.1 ∘ π ∘ Fin.cast hd
    (r.unaryInput d hd π z).atAnchor 0 = v.childSlot l x 0 := by
  intro e v l x
  have hw : subword e v.1 (0 : Fin 1) = e := by
    simp [v, Item5CenteredAddress.sourceUnaryAt, subword]
  have he : (r.unaryInput d hd π z).posWord = r.posWord := rfl
  rw [atAnchor_zero, he]
  have he' : e = r.posWord.1 :: r.posWord.2 :=
    congrArg Item5RemainderSlot.word r.atAnchor_zero
  let Q (p : ℕ) (hs : p = d.1 + 2) (z : Fin p → JetLeg × Pt) :=
    (⟨r.posWord.1 :: r.posWord.2, d.1 + 2, fun i => (z (Fin.cast hs.symm i)).1,
      fun i => (z (Fin.cast hs.symm i)).2⟩ : Item5RemainderSlot)
  have hcast (p : ℕ) (hs : p = d.1 + 2) (z : Fin p → JetLeg × Pt) :
      Q p hs z = ⟨r.posWord.1 :: r.posWord.2, p, Prod.fst ∘ z, Prod.snd ∘ z⟩ := by
    subst p
    rfl
  let f (i : Fin (d.datum.family.words 0).length) :=
    jetKernelOneStepOccurrences z l x ((d.datum.family.words 0).get i)
  change Q _ (d.datum.length 0) f =
    ⟨subword e v.1 0, _, Prod.fst ∘ f, Prod.snd ∘ f⟩
  exact (hcast _ (d.datum.length 0) f).trans
    (congrArg (fun w => (⟨w, _, Prod.fst ∘ f, Prod.snd ∘ f⟩ : Item5RemainderSlot))
      (hw.trans he').symm)

/-- The restored child follows the same simultaneous translation as the
actual complete label. The absolute data are read at the restored slot. -/
theorem unaryInput_atAnchor (r : Item5RelativeSourceSlot m)
    (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = r.1 + 2)
    (π : Equiv.Perm (Fin (r.1 + 2))) (u : Pt)
    (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt) :
    let e := (r.atAnchor 0).word
    let v := Item5CenteredAddress.sourceUnaryAt h e z
    let l := r.2.2 ∘ π ∘ Fin.cast hd
    let x := r.2.1.1 ∘ π ∘ Fin.cast hd
    (r.unaryInput d hd π z).atAnchor u =
      (Item5CenteredAddress.translateWord u v).childSlot l (fun k => x k + u) 0 := by
  intro e v l x
  rw [atAnchor_eq_translate_zero, unaryInput_atAnchor_zero]
  exact (v.childSlot_translateWord u l x 0).symm

private theorem unaryInput_transport_cast (A : Item5RemainderSlot → Item5AddressFamily)
    (u : Pt) (pull : Item5SlotTransport A u) {r₀ r₁ s₀ s₁ : Item5RemainderSlot}
    (e₀ : r₀ = s₀) (e₁ : r₁ = s₁) (h : r₁ = r₀.translateSources u)
    (hs : s₁ = s₀.translateSources u) (i : (A s₀).Ix) :
    Equiv.cast (congrArg (fun s => (A s).Ix) e₁.symm)
      (Equiv.cast (congrArg (fun s => (A s).Ix) hs.symm) (pull s₀ i)) =
      Equiv.cast (congrArg (fun s => (A s).Ix) h.symm)
        (pull r₀ (Equiv.cast (congrArg (fun s => (A s).Ix) e₀.symm) i)) := by
  subst s₀
  subst r₁
  subst s₁
  rfl

/-- The recursively transported marked child index agrees with restoring
the recovered relative child at the same anchor. The two paths through
the dependent address types read the identical predecessor occurrence. -/
theorem unaryInput_transport (r : Item5RelativeSourceSlot m)
    (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = r.1 + 2)
    (π : Equiv.Perm (Fin (r.1 + 2))) (u : Pt)
    (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (A : Item5RemainderSlot → Item5AddressFamily) (pull : Item5SlotTransport A u) :
    let e := (r.atAnchor 0).word
    let v := Item5CenteredAddress.sourceUnaryAt h e z
    let l := r.2.2 ∘ π ∘ Fin.cast hd
    let x := r.2.1.1 ∘ π ∘ Fin.cast hd
    let s₀ := v.childSlot l x 0
    let s₁ := (Item5CenteredAddress.translateWord u v).childSlot l (fun k => x k + u) 0
    let q := r.unaryInput d hd π z
    let hs := v.childSlot_translateWord u l x 0
    let e₀ := r.unaryInput_atAnchor_zero d hd π h z
    let e₁ := r.unaryInput_atAnchor d hd π u h z
    ∀ i : (A s₀).Ix,
      Equiv.cast (congrArg (fun s => (A s).Ix) e₁.symm)
        (Equiv.cast (congrArg (fun s => (A s).Ix) hs.symm) (pull s₀ i)) =
        Equiv.cast (congrArg (fun s => (A s).Ix) (q.atAnchor_eq_translate_zero u).symm)
          (pull (q.atAnchor 0) (Equiv.cast (congrArg (fun s => (A s).Ix) e₀.symm) i)) := by
  intro e v l x s₀ s₁ q hs e₀ e₁ i
  exact unaryInput_transport_cast A u pull e₀ e₁ (q.atAnchor_eq_translate_zero u) hs i

end TiltedIsing.Impl.RG.Packet3.Item5RelativeSourceSlot
