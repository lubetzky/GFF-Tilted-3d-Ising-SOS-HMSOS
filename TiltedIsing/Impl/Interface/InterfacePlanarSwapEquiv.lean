-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarHistoryUniqueness

/-! # Invertible planar reference swap

Histories confined to a common physical reference pattern correspond
bijectively, preserving their excess (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Histories whose lower and vertical assigned footprints lie in `P`. -/
abbrev InterfacePlanarPatternHistory (φ : PlanarFootprintReference) (P : Set OrientedReferenceFace) :=
  {H : InterfaceFinitePlanarHistory φ //
    (∀ d, H.lower.assignedFootprint d ⊆ P) ∧
    (∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)}

/-- The common-pattern three-stage reference swap is a bijection. -/
def interfacePlanarSwap_equiv (φ ψ : PlanarFootprintReference) (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.spin) (hψP : P ⊆ orientedReferenceFaces ψ.spin) :
    InterfacePlanarPatternHistory φ P ≃ InterfacePlanarPatternHistory ψ P where
  toFun H := ⟨interfacePlanarSwap_history H.1 P H.2.1 hψP H.2.2,
    interfacePlanarSwap_reverse_lower H.1 P H.2.1 hψP H.2.2,
    interfacePlanarSwap_reverse_vertical H.1 P H.2.1 hψP H.2.2⟩
  invFun H := ⟨interfacePlanarSwap_history H.1 P H.2.1 hφP H.2.2,
    interfacePlanarSwap_reverse_lower H.1 P H.2.1 hφP H.2.2,
    interfacePlanarSwap_reverse_vertical H.1 P H.2.1 hφP H.2.2⟩
  left_inv H := Subtype.ext (interfacePlanarSwap_roundtrip H.1 P H.2.1 hψP H.2.2 hφP)
  right_inv H := Subtype.ext (interfacePlanarSwap_roundtrip H.1 P H.2.1 hφP H.2.2 hψP)

/-- The bijection preserves the complete three-stage excess. -/
theorem interfacePlanarSwap_equiv_excess (φ ψ : PlanarFootprintReference)
    (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.spin) (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (H : InterfacePlanarPatternHistory φ P) :
    (interfacePlanarSwap_equiv φ ψ P hφP hψP H).1.excess = H.1.excess :=
  interfacePlanarSwap_history_excess H.1 P H.2.1 hψP H.2.2

end
end TiltedIsing.Impl.Interface

/-!
## Common-pattern reference swap

Source: the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]. The following is the compiled
history-level ingredient, not the marked or enlarged kernel assertion.

```lean
def interfacePlanarSwap_equiv (φ ψ : PlanarFootprintReference) (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.spin) (hψP : P ⊆ orientedReferenceFaces ψ.spin) :
    InterfacePlanarPatternHistory φ P ≃ InterfacePlanarPatternHistory ψ P
```

The two references and pattern are universally quantified; `hφP`, `hψP`
express that the actual oriented pattern is contained in both references.
The carrier restricts both lower and vertical footprints to `P`. The
conclusion is the invertible three-stage history correspondence. The
complete excess is preserved by `interfacePlanarSwap_equiv_excess`.
Contact marks, subset histories and enlargement locality are not asserted.
-/
