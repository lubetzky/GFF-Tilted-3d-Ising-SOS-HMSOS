-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveAddressEnvelope

import TiltedIsing.Impl.RG.JetKernelConcreteMultilinear

/-! # Distinguished-child embedding into the prepared positive shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private def item4Incoming_injectOrdinary {I M : Type} :
    (Unit ⊕ Unit ⊕ Unit ⊕ I) ↪ (Unit ⊕ Unit ⊕ Unit ⊕ (I ⊕ M)) :=
  ⟨Sum.map id (Sum.map id (Sum.map id Sum.inl)), by
    intro a b h
    rcases a with a | a | a | a <;> rcases b with b | b | b | b <;> simp_all [Sum.map]⟩

private def item4Incoming_injectMarked {I M : Type} (m : M) : Unit ⊕ Unit ⊕ Unit ⊕ (I ⊕ M) :=
  .inr (.inr (.inr (.inr m)))

private theorem item4Incoming_injectMarked_ne_ordinary {I M : Type} (m : M)
    (i : Unit ⊕ Unit ⊕ Unit ⊕ I) :
    item4Incoming_injectMarked m ≠ item4Incoming_injectOrdinary i := by
  rcases i with i | i | i | i
  · exact Sum.inr_ne_inl
  · exact fun h => Sum.inr_ne_inl (Sum.inr.inj h)
  · exact fun h => Sum.inr_ne_inl (Sum.inr.inj (Sum.inr.inj h))
  · exact fun h => Sum.inr_ne_inl (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))

private theorem item4Incoming_injectMarked_injective {I M : Type} :
    Function.Injective (item4Incoming_injectMarked (I := I) (M := M)) := by
  intro a b h
  simpa only [item4Incoming_injectMarked, Sum.inr.injEq] using h

/-- Insert the distinguished child in a disjoint copy of the old-unit
remainder inputs. The three ordinary local addresses and every sibling
retain their locations in the prepared family. -/
def item4InheritedAddress {I M : Type} :
    SingleMarkStepIx I M → ContractIx (Unit ⊕ Unit ⊕ Unit ⊕ (I ⊕ M))
  | .inl i => .inl (item4Incoming_injectMarked i)
  | .inr (.inl i) => .inr (.inl (i.1, item4Incoming_injectMarked i.2))
  | .inr (.inr ⟨n, d, slot, m, siblings⟩) =>
    .inr (.inr ⟨n, d, singleMarkChildren item4Incoming_injectOrdinary item4Incoming_injectMarked slot m siblings⟩)

private theorem item4InheritedAddress_slot_eq {I M : Type} {n : ℕ} {slot slot' : Fin (n + 1)}
    {m m' : M} {a a' : Fin n → Unit ⊕ Unit ⊕ Unit ⊕ I}
    (h : singleMarkChildren item4Incoming_injectOrdinary item4Incoming_injectMarked slot m a =
      singleMarkChildren item4Incoming_injectOrdinary item4Incoming_injectMarked slot' m' a') :
    slot = slot' := by
  by_contra hne
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
  have he := congrFun h slot
  have hr : singleMarkChildren item4Incoming_injectOrdinary item4Incoming_injectMarked slot' m' a' slot =
      item4Incoming_injectOrdinary (I := I) (M := M) (a' j) := by
    rw [← hj]
    exact Fin.insertNth_apply_succAbove _ _ _ j
  rw [hr] at he
  have hl : singleMarkChildren item4Incoming_injectOrdinary item4Incoming_injectMarked slot m a slot =
      item4Incoming_injectMarked (I := I) (M := M) m := Fin.insertNth_apply_same _ _ _
  rw [hl] at he
  exact item4Incoming_injectMarked_ne_ordinary _ _ he

/-- Distinct distinguished addresses remain distinct in the full
contraction over the enlarged input family. -/
theorem item4InheritedAddress_injective {I M : Type} :
    Function.Injective (item4InheritedAddress (I := I) (M := M)) := by
  intro a b h
  rcases a with a | (⟨d, a⟩ | ⟨n, d, slot, m, ch⟩) <;>
    rcases b with b | (⟨d', b⟩ | ⟨n', d', slot', m', ch'⟩) <;>
    simp only [item4InheritedAddress, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
      Sum.inr_ne_inl, Prod.mk.injEq] at h
  · exact congrArg Sum.inl (item4Incoming_injectMarked_injective (I := I) h)
  · obtain ⟨rfl, he⟩ := h
    rw [item4Incoming_injectMarked_injective (I := I) he]
  obtain ⟨hn, he⟩ := Sigma.mk.inj_iff.mp h
  subst n'
  obtain ⟨rfl, hc⟩ := Prod.mk.inj (eq_of_heq he)
  have hs := item4InheritedAddress_slot_eq hc
  subst slot'
  have hm : m = m' := item4Incoming_injectMarked_injective (I := I) (by
    simpa only [singleMarkChildren, Fin.insertNth_apply_same] using congrFun hc slot)
  have hch : ch = ch' := by
    funext j
    apply (item4Incoming_injectOrdinary (I := I) (M := M)).injective
    simpa only [singleMarkChildren, Fin.insertNth_apply_succAbove] using congrFun hc (slot.succAbove j)
  subst m'
  subst ch'
  rfl

/-- A contracted distinguished address maps to a contracted address. -/
theorem item4InheritedAddress_is_contract {I M : Type}
    (i : (JetKernelOneStepCanonicalSelfIndex × M) ⊕ SingleMarkBranchIx (Unit ⊕ Unit ⊕ Unit ⊕ I) M) :
    ∃ j, item4InheritedAddress (.inr i) = .inr j := by
  rcases i with i | ⟨r, d, l, m, ch⟩ <;> exact ⟨_, rfl⟩

/-- With arbitrary moving prepared pairing data, the enlarged-family
term is literally the signed one-child replacement, with its unchanged
canonical occurrence and sibling factorials. -/
theorem KernelChart.item4InheritedAddress_term (D : KernelChart) {j : ℕ}
    {I M : Type} (H : Hist (j + 1)) (K : I → JetKernel D.p) (L : M → JetKernel D.p)
    (tag : I → Bool) (g : JetKernelOneStepPairingData D.p) (i : SingleMarkStepIx I M) :
    let ζ := 1 + KernelChart.z H
    let R : KernelRoots D.p := ⟨I, K, tag⟩
    let V : KernelRoots D.p := ⟨I ⊕ M, Sum.elim K L, fun _ => false⟩
    let O := D.rootInput H (V.insert (D.oldLocal H))
    let U := D.rootInput H (R.insert (D.oldLocal H))
    (O.contract g).term (item4InheritedAddress i) =
      U.endpointMarkedContract g (fun m => (L m).normalize ζ) i := by
  intro ζ R V O U
  have hK (i : Unit ⊕ Unit ⊕ Unit ⊕ I) :
      O.term (item4Incoming_injectOrdinary (M := M) i) = U.term i := by
    rcases i with i | i | i | i <;> rfl
  rcases i with i | (i | ⟨n, d, slot, m, ch⟩)
  · rfl
  · rfl
  have he :
      (fun k => O.term (singleMarkChildren item4Incoming_injectOrdinary item4Incoming_injectMarked slot m ch k)) =
        singleMarkChildren U.term (fun m => (L m).normalize ζ) slot m ch := by
    funext k
    refine Fin.succAboveCases slot ?_ (fun j => ?_) k
    · let ch' (k : Fin (n + 1)) : O.Ix := item4Incoming_injectOrdinary (ch k)
      have hl : singleMarkChildren item4Incoming_injectOrdinary item4Incoming_injectMarked slot m ch slot =
          (item4Incoming_injectMarked (I := I) m : O.Ix) :=
        Fin.insertNth_apply_same (α := fun _ => O.Ix) slot (item4Incoming_injectMarked m) ch'
      have hr := Fin.insertNth_apply_same (α := fun _ => JetKernel D.p) slot
        ((L m).normalize ζ) (fun i => U.term (ch i))
      exact (congrArg O.term hl).trans (show O.term (item4Incoming_injectMarked m) =
        singleMarkChildren U.term (fun m => (L m).normalize ζ) slot m ch slot from hr.symm)
    · let ch' (k : Fin (n + 1)) : O.Ix := item4Incoming_injectOrdinary (ch k)
      have hl : singleMarkChildren item4Incoming_injectOrdinary item4Incoming_injectMarked slot m ch
          (slot.succAbove j) = ch' j :=
        Fin.insertNth_apply_succAbove (α := fun _ => O.Ix) slot (item4Incoming_injectMarked m) ch' j
      have hr := Fin.insertNth_apply_succAbove (α := fun _ => JetKernel D.p) slot
        ((L m).normalize ζ) (fun i => U.term (ch i)) j
      exact (congrArg O.term hl).trans ((hK (ch j)).trans hr.symm)
  change
    (JetKernel.oneStepColorContraction g (n + 2) d
      (fun k => O.term (singleMarkChildren item4Incoming_injectOrdinary item4Incoming_injectMarked slot m ch k))).smul
      ((n + 2).factorial : ℂ)⁻¹ =
    (JetKernel.oneStepColorContraction g (n + 2) d
      (singleMarkChildren U.term (fun m => (L m).normalize ζ) slot m ch)).smul ((n + 2).factorial : ℂ)⁻¹
  rw [he]

/-- Multiplying the distinguished child multiplies the actual
replacement contraction without changing any ordinary sibling. -/
theorem KernelRoots.item4_endpointMarkedContract_smul
    {p : Fin 2 → ℝ × ℝ} {M : Type} (U : KernelRoots p) (g : JetKernelOneStepPairingData p)
    (L : M → JetKernel p) (c : ℂ) (i : EndpointMarkStepIx U.Ix M) :
    U.endpointMarkedContract g (fun m => (L m).smul c) i = (U.endpointMarkedContract g L i).smul c := by
  rcases i with m | (⟨d, m⟩ | ⟨n, d, slot, m, ch⟩)
  · rfl
  · let X (Z : JetKernel p) : Fin 1 → JetKernel p := fun _ => Z
    have he (Z : JetKernel p) : X Z = Function.update (X (L m)) 0 Z := by
      funext j
      rw [Subsingleton.elim j 0, Function.update_self]
    change JetKernel.oneStepColorContraction g 1 d.datum (X ((L m).smul c)) =
      (JetKernel.oneStepColorContraction g 1 d.datum (X (L m))).smul c
    calc
      _ = JetKernel.oneStepColorContraction g 1 d.datum (Function.update (X (L m)) 0 ((L m).smul c)) :=
        congrArg (JetKernel.oneStepColorContraction g 1 d.datum) (he _)
      _ = (JetKernel.oneStepColorContraction g 1 d.datum (Function.update (X (L m)) 0 (L m))).smul c :=
        JetKernel.oneStepColorContraction_update_smul g d.datum (X (L m)) 0 c (L m)
      _ = _ := congrArg (fun K => (JetKernel.oneStepColorContraction g 1 d.datum K).smul c) (he _).symm
  · let K := singleMarkChildren U.term L slot m ch
    let G (V : JetKernel p) := singleMarkChildren U.term (fun _ => V) slot m ch
    have he (V : JetKernel p) : G V = Function.update K slot V := by
      funext j
      refine Fin.succAboveCases slot ?_ (fun k => ?_) j
      · simp only [G, singleMarkChildren, Fin.insertNth_apply_same, Function.update_self]
      · rw [Function.update_of_ne (Fin.succAbove_ne _ _)]
        simp only [G, K, singleMarkChildren, Fin.insertNth_apply_succAbove]
    let a := ((n + 2).factorial : ℂ)⁻¹
    change (JetKernel.oneStepColorContraction g (n + 2) d (G ((L m).smul c))).smul a =
      ((JetKernel.oneStepColorContraction g (n + 2) d (G (L m))).smul a).smul c
    rw [he, he, JetKernel.oneStepColorContraction_update_smul]
    apply JetKernel.ext_value
    funext k l x
    simp only [JetKernel.smul]
    ring

/-- Additivity of the selected child on the finite-norm input chart.
All ordinary sibling kernels are held at the same base point. -/
theorem KernelRoots.item4_endpointMarkedContract_add_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {M : Type} (U : KernelRoots p) {g : JetKernelOneStepPairingData p}
    {κ b s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hb : 0 < b)
    (L N : M → JetKernel p) (hU : ∀ i, (U.term i).FiniteAt κ b s)
    (hL : ∀ i, (L i).FiniteAt κ b s) (hN : ∀ i, (N i).FiniteAt κ b s)
    (i : EndpointMarkStepIx U.Ix M) :
    U.endpointMarkedContract g (fun m => (L m).add (N m)) i =
      (U.endpointMarkedContract g L i).add (U.endpointMarkedContract g N i) := by
  rcases i with m | (⟨d, m⟩ | ⟨n, d, slot, m, ch⟩)
  · rfl
  · let X (Z : JetKernel p) : Fin 1 → JetKernel p := fun _ => Z
    have he (Z : JetKernel p) : X Z = Function.update (X (L m)) 0 Z := by
      funext j
      rw [Subsingleton.elim j 0, Function.update_self]
    change JetKernel.oneStepColorContraction g 1 d.datum (X ((L m).add (N m))) =
      (JetKernel.oneStepColorContraction g 1 d.datum (X (L m))).add
        (JetKernel.oneStepColorContraction g 1 d.datum (X (N m)))
    calc
      _ = JetKernel.oneStepColorContraction g 1 d.datum
          (Function.update (X (L m)) 0 ((L m).add (N m))) :=
        congrArg (JetKernel.oneStepColorContraction g 1 d.datum) (he _)
      _ = (JetKernel.oneStepColorContraction g 1 d.datum (Function.update (X (L m)) 0 (L m))).add
          (JetKernel.oneStepColorContraction g 1 d.datum (Function.update (X (L m)) 0 (N m))) :=
        S.vertex_update_add b hb d.datum (X (L m)) 0 (L m) (N m) (fun _ => hL m) (hL m) (hN m)
      _ = _ := congrArg₂ JetKernel.add
        (congrArg (JetKernel.oneStepColorContraction g 1 d.datum) (he (L m)).symm)
        (congrArg (JetKernel.oneStepColorContraction g 1 d.datum) (he (N m)).symm)
  · let K := singleMarkChildren U.term L slot m ch
    let G (V : JetKernel p) := singleMarkChildren U.term (fun _ => V) slot m ch
    have he (V : JetKernel p) : G V = Function.update K slot V := by
      funext j
      refine Fin.succAboveCases slot ?_ (fun k => ?_) j
      · simp only [G, singleMarkChildren, Fin.insertNth_apply_same, Function.update_self]
      · rw [Function.update_of_ne (Fin.succAbove_ne _ _)]
        simp only [G, K, singleMarkChildren, Fin.insertNth_apply_succAbove]
    have hK j : (K j).FiniteAt κ b s := by
      refine Fin.succAboveCases slot ?_ (fun k => ?_) j
      · simpa only [K, singleMarkChildren, Fin.insertNth_apply_same] using hL m
      · simpa only [K, singleMarkChildren, Fin.insertNth_apply_succAbove] using hU (ch k)
    let a := ((n + 2).factorial : ℂ)⁻¹
    change (JetKernel.oneStepColorContraction g (n + 2) d (G ((L m).add (N m)))).smul a =
      ((JetKernel.oneStepColorContraction g (n + 2) d (G (L m))).smul a).add
        ((JetKernel.oneStepColorContraction g (n + 2) d (G (N m))).smul a)
    rw [he, he, he, S.vertex_update_add b hb d K slot (L m) (N m) hK (hL m) (hN m)]
    apply JetKernel.ext_value
    funext k l x
    simp only [JetKernel.smul, JetKernel.add]
    ring

end TiltedIsing.Impl.RG.Packet3
