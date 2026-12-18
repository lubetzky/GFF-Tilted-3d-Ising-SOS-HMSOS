-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedUnaryChild

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingUnaryProduction
import Mathlib.Tactic

/-! # The old request under translation of a complete untouched label -/

public section

open Classical

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress

open Item5ChildRequest

private theorem twoRequests_translate_old
    {A : Item5RemainderSlot → Item5AddressFamily} {u : Pt}
    (T : Item5SlotTransport A u)
    {rs rs' : List Item5ChildRequest} (ht : List.Forall₂ (Translated u) rs rs')
    {s : Item5RemainderSlot} {L ζ L' ζ' : ℂ}
    (h : rs = [.localTerm L, .oldRemainder s ζ])
    (h' : rs' = [.localTerm L', .oldRemainder (s.translateSources u) ζ'])
    (i : (A s).Ix) (v : (addressList A (fun _ => .single 0) (fun _ => .single 0) none rs).Ix)
    (hv : HEq v (⟨1, i⟩ : (unaryRequestFamily A s L ζ).Ix)) :
    HEq (translateAddressList T (fun _ => Equiv.refl Unit) (fun _ => Equiv.refl Unit) none none ht v)
      (⟨1, T s i⟩ : (unaryRequestFamily A (s.translateSources u) L' ζ').Ix) := by
  subst rs
  subst rs'
  obtain rfl := eq_of_heq hv
  apply heq_of_eq
  unfold translateAddressList
  let R : List Item5ChildRequest := [.localTerm L', .oldRemainder (s.translateSources u) ζ']
  let B (k : Fin 2) := (addressFamily A (fun _ => .single 0) (fun _ => .single 0)
    none (R.get k)).Ix
  have hstep : ∀ (p : (2 : ℕ) = 2)
      (hreq : Translated u (.oldRemainder s ζ)
        (([.localTerm L', .oldRemainder (s.translateSources u) ζ'] : List Item5ChildRequest).get
          (finCongr p 1))),
      (⟨finCongr p 1, translateAddress T (fun _ => Equiv.refl Unit) (fun _ => Equiv.refl Unit)
        none none hreq i⟩ : Sigma B) = ⟨1, T s i⟩ := by
    intro p hr
    rfl
  exact hstep ht.length_eq (ht.get (1 : Fin 2).isLt ((finCongr ht.length_eq 1).isLt))

private theorem unaryAt_childEquiv_heq {D : KernelChart} {j : ℕ} {e : SourceWord}
    (he : e ≠ []) (d : JetKernelOneStepCanonicalSelfIndex)
    (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin d.datum.external → JetLeg) (x : Fin d.datum.external → Pt)
    (A : Item5RemainderSlot → Item5AddressFamily)
    (v : ((unaryAt h e z).addressChildren (D := D) H Γ d.datum.mask g l x A).Ix) :
    HEq (unaryAt_childEquiv (D := D) he d h z H Γ g l x A v) (v 0) := by
  unfold unaryAt_childEquiv
  exact cast_heq _ _

/-- At a canonical untouched label, transport sends the old request to
the same list position and translates its recursive predecessor. -/
theorem unaryAt_translate_old {D : KernelChart} {j : ℕ} {e : SourceWord}
    (he : e ≠ []) (d : JetKernelOneStepCanonicalSelfIndex)
    (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin d.datum.external → JetLeg) (x : Fin d.datum.external → Pt)
    {A : Item5RemainderSlot → Item5AddressFamily} (u : Pt) (T : Item5SlotTransport A u) :
    let e' := e.map (item5TranslateSource u)
    let he' : e' ≠ [] := fun hnil => he (List.map_eq_nil_iff.mp hnil)
    let z' := item5TranslateCenters _ u z
    let x' := fun k => x k + u
    let v := unaryAt h e z
    let v' := unaryAt h e' z'
    let s := v.childSlot l x 0
    let s' := v'.childSlot l x' 0
    let E := unaryAt_childEquiv (D := D) he d h z H Γ g l x A
    let E' := unaryAt_childEquiv (D := D) he' d h z' H Γ g l x' A
    let M := v.translateChildAddresses (D := D) u H Γ d.datum.mask g l x T
    let hs : s' = s.translateSources u := v.childSlot_translateWord u l x 0
    ∀ i : (A s).Ix, E' (M (E.symm ⟨1, i⟩)) =
      ⟨1, Equiv.cast (congrArg (fun p => (A p).Ix) hs.symm) (T s i)⟩ := by
  intro e' he' z' x' v v' s s' E E' M hs i
  let a := E.symm ⟨1, i⟩
  let b := M a
  let ζ := if d.datum.mask 0 s.legs then (1 + KernelChart.z H)⁻¹ ^ (s.degree / 2) else 0
  let ζ' := if d.datum.mask 0 s'.legs then (1 + KernelChart.z H)⁻¹ ^ (s'.degree / 2) else 0
  have ha : HEq (a 0) (⟨1, i⟩ : (unaryRequestFamily A s 0 ζ).Ix) :=
    (unaryAt_childEquiv_heq (D := D) he d h z H Γ g l x A a).symm.trans
      (heq_of_eq (E.apply_symm_apply ⟨1, i⟩))
  have hr := unaryAt_requests (D := D) he d h z H Γ l x
  have hr' := unaryAt_requests (D := D) he' d h z' H Γ l x'
  let rs := v.childRequests (D := D) H Γ d.datum.mask l x 0
  let rs' := v'.childRequests (D := D) H Γ d.datum.mask l x' 0
  let ht : List.Forall₂ (Translated u) rs rs' :=
    v.childRequests_translateWord (D := D) u H Γ d.datum.mask l x 0
  have hr₂ : rs' = [.localTerm 0, .oldRemainder (s.translateSources u) ζ'] :=
    hr'.trans (congrArg (fun q => ([.localTerm 0, .oldRemainder q ζ'] : List Item5ChildRequest)) hs)
  have hsite : (if j ≠ 0 ∧ subword e v.1 0 = [] then some j else none) = none :=
    ite_eq_right (fun h => he ((subword_fin_one _ _ _).symm.trans h.2))
  have hsite' : (if j ≠ 0 ∧ subword e' v'.1 0 = [] then some j else none) = none :=
    ite_eq_right (fun h => he' ((subword_fin_one _ _ _).symm.trans h.2))
  have hmove {site site' : Option ℕ} (h₁ : site = none) (h₂ : site' = none)
      (v₀ : (addressList A (fun _ => .single 0) (fun _ => .single 0) site rs).Ix)
      (hv : HEq v₀ (⟨1, i⟩ : (unaryRequestFamily A s 0 ζ).Ix)) :
      HEq (translateAddressList T (fun _ => Equiv.refl Unit) (fun _ => Equiv.refl Unit)
        site site' ht v₀) (⟨1, T s i⟩ : (unaryRequestFamily A (s.translateSources u) 0 ζ').Ix) := by
    subst site
    subst site'
    exact twoRequests_translate_old T ht hr hr₂ i v₀ hv
  have hb : HEq (b 0) (⟨1, T s i⟩ : (unaryRequestFamily A (s.translateSources u) 0 ζ').Ix) :=
    hmove hsite hsite' (a 0) ha
  have hrestore {a b : Item5RemainderSlot} (h : a = b) (i : (A b).Ix) (L R : ℂ) :
      HEq (⟨1, i⟩ : (unaryRequestFamily A b L R).Ix)
        (⟨1, Equiv.cast (congrArg (fun p => (A p).Ix) h.symm) i⟩ :
          (unaryRequestFamily A a L R).Ix) := by
    subst b
    rfl
  exact eq_of_heq ((unaryAt_childEquiv_heq (D := D) he' d h z' H Γ g l x' A b).trans
    (hb.trans (hrestore hs (T s i) 0 ζ')))

end TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress
