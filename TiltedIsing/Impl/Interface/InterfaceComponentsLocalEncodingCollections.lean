-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceComponentsLocalEncoding
public import TiltedIsing.Impl.Interface.InterfaceFootprintsConnected

/-! # Finite local encodings of interface components

The carrier from the proof of Lemma 3.24 [`lem:interface-components`]: finite compatible collections of
base three-stage components, with their assigned footprints contained in `P`. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Transporting one selected complete base component preserves its assigned footprint. -/
theorem interfaceComponentsLocalGroupEquiv_footprint
    (P : Set OrientedReferenceFace)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (G : InterfaceLocalGroupCarrier (φ := φ) (hφ := hφ) P) :
    interfaceProposedGroupFootprint
        ((interfaceComponentsLocalGroupEquiv (φ := φ) (hφ := hφ) P hψ hφP hψP G).1) =
      interfaceProposedGroupFootprint G.1 :=
  interfaceComponentsTransportGroup_footprint G.1 hψ P G.2 hψP

/-- The same one-component encoding preserves the full allocated three-stage excess. -/
theorem interfaceComponentsLocalGroupEquiv_energy
    (P : Set OrientedReferenceFace)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (G : InterfaceLocalGroupCarrier (φ := φ) (hφ := hφ) P) :
    interfaceProposedGroupEnergy
        ((interfaceComponentsLocalGroupEquiv (φ := φ) (hφ := hφ) P hψ hφP hψP G).1) =
      interfaceProposedGroupEnergy G.1 := by
  change (interfaceBaseFootprintComponents
    (interfaceComponentsTransportCompleteHistory G.1 hψ P G.2 hψP).lower
    (interfaceComponentsTransportCompleteHistory G.1 hψ P G.2 hψP).verticalDefects
    ((interfaceComponentsTransportBaseGraphIso G.1 hψ P G.2 hψP).connectedComponentEquiv
      G.1.component)).2 =
    (interfaceBaseFootprintComponents G.1.history.lower G.1.history.verticalDefects
      G.1.component).2
  exact interfaceComponentsTransportGroup_energy G.1 hψ P G.2 hψP

/-- The single-component equivalence restricted to groups whose assigned footprint is exactly
`P`. -/
noncomputable def interfaceComponentsLocalExactGroupEquiv
    (P : Set OrientedReferenceFace)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ //
      interfaceProposedGroupFootprint G = P} ≃
    {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ ψ hψ //
      interfaceProposedGroupFootprint G = P} where
  toFun G := by
    let e := interfaceComponentsLocalGroupEquiv (φ := φ) (hφ := hφ) P hψ hφP hψP
    have hGP : interfaceProposedGroupFootprint G.1 ⊆ P := by
      rw [G.2]
    refine ⟨(e ⟨G.1, hGP⟩).1, ?_⟩
    simpa [e] using (interfaceComponentsLocalGroupEquiv_footprint P hψ hφP hψP
      ⟨G.1, hGP⟩).trans G.2
  invFun G := by
    let e := interfaceComponentsLocalGroupEquiv (φ := φ) (hφ := hφ) P hψ hφP hψP
    have hGP : interfaceProposedGroupFootprint G.1 ⊆ P := by
      rw [G.2]
    refine ⟨(e.symm ⟨G.1, hGP⟩).1, ?_⟩
    change interfaceProposedGroupFootprint
      (interfaceComponentsTransportGroup G.1 hφ P hGP hφP) = P
    rw [interfaceComponentsTransportGroup_footprint G.1 hφ P hGP hφP]
    exact G.2
  left_inv G := by
    apply Subtype.ext
    let e := interfaceComponentsLocalGroupEquiv (φ := φ) (hφ := hφ) P hψ hφP hψP
    have hGP : interfaceProposedGroupFootprint G.1 ⊆ P := by
      rw [G.2]
    change (e.symm (e ⟨G.1, hGP⟩)).1 = G.1
    exact congrArg Subtype.val (e.left_inv ⟨G.1, hGP⟩)
  right_inv G := by
    apply Subtype.ext
    let e := interfaceComponentsLocalGroupEquiv (φ := φ) (hφ := hφ) P hψ hφP hψP
    have hGP : interfaceProposedGroupFootprint G.1 ⊆ P := by
      rw [G.2]
    change (e (e.symm ⟨G.1, hGP⟩)).1 = G.1
    exact congrArg Subtype.val (e.right_inv ⟨G.1, hGP⟩)

/-- A finite collection of base components whose footprints are all in `P` and pairwise
disjoint. -/
abbrev InterfaceLocalComponentCollectionCarrier
    (P : Set OrientedReferenceFace) :=
  {S : Finset (InterfaceLocalGroupCarrier (φ := φ) (hφ := hφ) P) //
    ∀ G ∈ S, ∀ H ∈ S, G ≠ H →
      Disjoint (interfaceProposedGroupFootprint G.1)
        (interfaceProposedGroupFootprint H.1)}

/-- Transport a compatible collection by mapping each complete base component through the
one-component equivalence. -/
noncomputable def interfaceComponentsLocalCollectionEquiv
    (P : Set OrientedReferenceFace)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    InterfaceLocalComponentCollectionCarrier (φ := φ) (hφ := hφ) P ≃
      InterfaceLocalComponentCollectionCarrier (φ := ψ) (hφ := hψ) P := by
  let e := interfaceComponentsLocalGroupEquiv (φ := φ) (hφ := hφ) P hψ hφP hψP
  refine
    { toFun := fun S => ⟨S.1.map e.toEmbedding, ?_⟩
      invFun := fun S => ⟨S.1.map e.symm.toEmbedding, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro G hG H hH hne
    rcases Finset.mem_map.mp hG with ⟨G₀, hG₀, rfl⟩
    rcases Finset.mem_map.mp hH with ⟨H₀, hH₀, rfl⟩
    have hne₀ : G₀ ≠ H₀ := by
      intro h
      exact hne (congrArg e h)
    change Disjoint (interfaceProposedGroupFootprint (e G₀).1)
      (interfaceProposedGroupFootprint (e H₀).1)
    rw [interfaceComponentsLocalGroupEquiv_footprint P hψ hφP hψP G₀,
      interfaceComponentsLocalGroupEquiv_footprint P hψ hφP hψP H₀]
    exact S.2 G₀ hG₀ H₀ hH₀ hne₀
  · intro G hG H hH hne
    rcases Finset.mem_map.mp hG with ⟨G₀, hG₀, rfl⟩
    rcases Finset.mem_map.mp hH with ⟨H₀, hH₀, rfl⟩
    have hne₀ : G₀ ≠ H₀ := by
      intro h
      exact hne (congrArg e.symm h)
    have hfootG : interfaceProposedGroupFootprint (e.symm G₀).1 =
        interfaceProposedGroupFootprint G₀.1 := by
      change interfaceProposedGroupFootprint
        (interfaceComponentsTransportGroup G₀.1 hφ P G₀.2 hφP) = _
      exact interfaceComponentsTransportGroup_footprint G₀.1 hφ P G₀.2 hφP
    have hfootH : interfaceProposedGroupFootprint (e.symm H₀).1 =
        interfaceProposedGroupFootprint H₀.1 := by
      change interfaceProposedGroupFootprint
        (interfaceComponentsTransportGroup H₀.1 hφ P H₀.2 hφP) = _
      exact interfaceComponentsTransportGroup_footprint H₀.1 hφ P H₀.2 hφP
    change Disjoint (interfaceProposedGroupFootprint (e.symm G₀).1)
      (interfaceProposedGroupFootprint (e.symm H₀).1)
    rw [hfootG, hfootH]
    exact S.2 G₀ hG₀ H₀ hH₀ hne₀
  · intro S
    apply Subtype.ext
    ext G
    simp
  · intro S
    apply Subtype.ext
    ext G
    simp

/-- The finite local encoding preserves each component's assigned footprint and its allocated
three-stage energy. -/
theorem interfaceComponentsLocalCollectionEquiv_preserves
    (P : Set OrientedReferenceFace)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (S : InterfaceLocalComponentCollectionCarrier (φ := φ) (hφ := hφ) P)
    (G : InterfaceLocalGroupCarrier (φ := φ) (hφ := hφ) P) (hG : G ∈ S.1) :
    ∃ H : InterfaceLocalGroupCarrier (φ := ψ) (hφ := hψ) P,
      H ∈ (interfaceComponentsLocalCollectionEquiv P hψ hφP hψP S).1 ∧
      interfaceProposedGroupFootprint H.1 = interfaceProposedGroupFootprint G.1 ∧
      interfaceProposedGroupEnergy H.1 = interfaceProposedGroupEnergy G.1 := by
  let e := interfaceComponentsLocalGroupEquiv (φ := φ) (hφ := hφ) P hψ hφP hψP
  refine ⟨e G, ?_, ?_, ?_⟩
  · change e G ∈ S.1.map e.toEmbedding
    exact Finset.mem_map.mpr ⟨G, hG, rfl⟩
  · exact interfaceComponentsLocalGroupEquiv_footprint P hψ hφP hψP G
  · exact interfaceComponentsLocalGroupEquiv_energy P hψ hφP hψP G

/-- The statement of `lem:interface-components#local-encoding` from the proof of Lemma 3.24 [`lem:interface-components`]. For every inverse temperature and nonempty connected lifted pattern, the
compatible collections over two monotone references containing that pattern are explicitly
equivalent; the equivalence maps components one by one and preserves assigned footprints and
their full three-stage energies. -/
theorem interfaceComponents_localEncoding
    (t : ℝ) (P : Set OrientedReferenceFace)
    (hP : P.Nonempty ∧ ∀ q r, q ∈ P → r ∈ P → PatchFaceReach P q r)
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    ∃ e : InterfaceLocalComponentCollectionCarrier (φ := φ) (hφ := hφ) P ≃
        InterfaceLocalComponentCollectionCarrier (φ := ψ) (hφ := hψ) P,
      e = interfaceComponentsLocalCollectionEquiv
        (φ := φ) (hφ := hφ) P hψ hφP hψP ∧
      ∀ S G, G ∈ S.1 →
        ∃ H, H ∈ (e S).1 ∧
          interfaceProposedGroupFootprint H.1 = interfaceProposedGroupFootprint G.1 ∧
          interfaceProposedGroupEnergy H.1 = interfaceProposedGroupEnergy G.1 := by
  let e := interfaceComponentsLocalCollectionEquiv
    (φ := φ) (hφ := hφ) P hψ hφP hψP
  refine ⟨e, rfl, ?_⟩
  intro S G hG
  exact interfaceComponentsLocalCollectionEquiv_preserves P hψ hφP hψP S G hG

end
end TiltedIsing.Impl.Interface
end

/-!
## `lem:interface-components#local-encoding`

```lean
theorem interfaceComponents_localEncoding
 (t: ℝ) (P: Set OrientedReferenceFace)
 (hP: P.Nonempty ∧ ∀ q r, q ∈ P → r ∈ P → PatchFaceReach P q r)
 {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
 (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
 (hφP: P ⊆ orientedReferenceFaces φ.1)
 (hψP: P ⊆ orientedReferenceFaces ψ.1):
 ∃ e: InterfaceLocalComponentCollectionCarrier (φ := φ) (hφ := hφ) P ≃
 InterfaceLocalComponentCollectionCarrier (φ := ψ) (hφ := hψ) P,
 e = interfaceComponentsLocalCollectionEquiv
 (φ := φ) (hφ := hφ) P hψ hφP hψP ∧
 ∀ S G, G ∈ S.1 →
 ∃ H, H ∈ (e S).1 ∧
 interfaceProposedGroupFootprint H.1 = interfaceProposedGroupFootprint G.1 ∧
 interfaceProposedGroupEnergy H.1 = interfaceProposedGroupEnergy G.1
```

* `t` is the inverse-temperature quantifier; the carrier Equiv is uniform in it.
* `P` and `hP` are the nonempty connected pattern of oriented reference faces with period offsets
 retained (the proof of Lemma 3.24 [`lem:interface-components`]).
* `φ`, `ψ`, `hφ`, and `hψ` are the two monotone references with the same prescribed periods.
* `hφP` and `hψP` state that both references contain the whole lifted pattern `P`.
* `InterfaceLocalComponentCollectionCarrier` consists of finite compatible collections of base
 three-stage components whose assigned footprints lie in `P`; its pairwise disjointness clause is
 the compatibility test from the definition of `F^I_t` (§3.3.3 [`sec:interface-components`]).
* The returned Equiv maps each selected component into the corresponding collection over `ψ` and
 preserves its assigned footprint and allocated energy `E₁+E₂+E₃`; it also acts componentwise on
 the finite collection, preserving its decomposition. The explicit equality with
 `interfaceComponentsLocalCollectionEquiv` records that componentwise map in the statement (the proof of Lemma 3.24 [`lem:interface-components`]).
-/
