-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestIndex

/-! # Lift the inherited third request into the actual unary Wick child -/

public section

open Classical

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

open Item5ChildRequest

private theorem existsUnique_unaryProjection_of_family_eq (A : Fin 1 → Item5AddressFamily)
    (B : Item5AddressFamily) (hA : A 0 = B) (b : B.Ix) :
    ∃! v : (p : Fin 1) → (A p).Ix, HEq (v 0) b := by
  let first : ((p : Fin 1) → (A p).Ix) ≃ (A 0).Ix := Equiv.piUnique (fun p => (A p).Ix)
  let hIx : B.Ix = (A 0).Ix := congrArg Item5AddressFamily.Ix hA.symm
  let v := first.symm (cast hIx b)
  have hv : v 0 = cast hIx b := first.apply_symm_apply _
  have h : HEq (v 0) b := (heq_of_eq hv).trans (cast_heq hIx b)
  refine ⟨v, h, fun other ho => ?_⟩
  apply first.injective
  exact eq_of_heq (ho.trans h.symm)

/-- At an inherited unary label the third request and its predecessor
determine a unique member of the original Wick child carrier. The only
cast changes the request list at child zero. -/
theorem existsUnique_unaryChild_marked_request
    {D : KernelChart} {q n j : ℕ} {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    {e : SourceWord} (addr : Item5CenteredAddress a e)
    (H K : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (hk : addr.2.2.2.2 = .inl 0) (s : Item5RemainderSlot) (ζ : ℂ)
    (ha : addr.childRequests (D := D) H K Γ Γ' mask l x 0 = unaryInheritedRequests s ζ)
    (i : (marked s).Ix) :
    ∃! v : (addr.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked).Ix,
      HEq (v 0) (unaryInheritedMarkedIndex old new marked s ζ i) := by
  let B := addressList old new marked none (unaryInheritedRequests s ζ)
  unfold addressChildren
  dsimp only
  refine existsUnique_unaryProjection_of_family_eq _ B ?_
    (unaryInheritedMarkedIndex old new marked s ζ i)
  simp only [hk, decide_true, Bool.true_eq_false, and_false, ite_false, ha, B]

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
