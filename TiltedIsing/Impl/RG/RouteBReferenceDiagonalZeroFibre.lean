-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRestoredDiagonalOrders

/-! # The lattice diagonal at ordinary order zero -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private def diagonalZeroFibreEquiv :
    (Fin 2 → Pt) ⊕ ((Fin 2 → Pt) × JetKernelOneStepCanonicalSelfIndex) ≃
      {u : (Fin 2 → Pt) × OrderedFieldRoot // orderedFieldRootOrdinaryOrder u.2 = 0} where
  toFun := Sum.elim (fun x => ⟨(x, .inl ()), rfl⟩)
    (fun u => ⟨(u.1, .inr (.inl u.2)), rfl⟩)
  invFun u := match u with
    | ⟨(x, .inl ()), _⟩ => .inl x
    | ⟨(x, .inr (.inl d)), _⟩ => .inr (x, d)
    | ⟨(_, .inr (.inr ⟨r,_⟩)), h⟩ => (Nat.succ_ne_zero r h).elim
  left_inv := by
    rintro (x | ⟨x, d⟩) <;> rfl
  right_inv := by
    rintro ⟨⟨x, _ | (_ | ⟨r, d⟩)⟩, h⟩
    · rfl
    · rfl
    · exact (Nat.succ_ne_zero r h).elim

/-- The zeroth ordinary order reads the lattice carry and unary
self-contractions on the same source-relative position coordinates. -/
theorem Item5PrimitivePrefix.diagonalOrdinaryOrder_zero_eq_carry_add_self_of_summable
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : CoefficientRgEdge) (i : Fin 2) :
    let a : Fin 2 → JetLeg := fun l =>
      ((![jetBlackLabel i, jetWhiteLabel i] : Fin 2 → Fin 4) l, JetMultiIndex.zero)
    let row (u : (Fin 2 → Pt) × OrderedFieldRoot) :=
      orderedFieldRoot (X.paired j) (X.sourcePrepared j) [e] u.2 2 a
        (fun l => u.1 l + anchor e)
    Summable (fun u => ‖row u‖) →
    X.diagonalOrdinaryOrder j e i 0 =
      (∑' x : Fin 2 → Pt, X.sourcePrepared j [e] 2 a (fun l => x l + anchor e)) +
      ∑' u : (Fin 2 → Pt) × JetKernelOneStepCanonicalSelfIndex,
        sourceRGRawColorContraction (X.paired j) 1 u.2.datum (fun _ => X.sourcePrepared j [e])
          2 a (fun l => u.1 l + anchor e) := by
  intro a row hMass
  let F (u : {u : (Fin 2 → Pt) × OrderedFieldRoot // orderedFieldRootOrdinaryOrder u.2 = 0}) :=
    row u.val
  have h := hMass.of_norm.comp_injective
    (Subtype.val_injective.comp diagonalZeroFibreEquiv.injective)
  change (∑' u, F u) = _
  rw [← diagonalZeroFibreEquiv.tsum_eq F]
  exact Summable.tsum_sum (f := F ∘ diagonalZeroFibreEquiv)
    (h.comp_injective Sum.inl_injective) (h.comp_injective Sum.inr_injective)

end TiltedIsing.Impl.RG.Packet3
