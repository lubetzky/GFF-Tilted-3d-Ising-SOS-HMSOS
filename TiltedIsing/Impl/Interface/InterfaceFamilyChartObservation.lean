-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartBlockLifts
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionKernelNode

/-! # Complete observed groups of paired chart collections

The second regrouping and its visibility test are performed on the common
planar lifts of the actual witness enlargements (§4 [`sec:model-grassmann`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

private def chartComponentEquiv {α δ : Type*} [DecidableEq α] [DecidableEq δ] (p : α → Finset δ)
    (T : Finset α) : ((EnlargedGas.overlapGraph p).induce (T : Set _)).ConnectedComponent ≃
        ↥(EnlargedGas.mixedComponents p T) := by
  apply Equiv.ofBijective (fun C => ⟨EnlargedGas.mixedComponent p T C, (EnlargedGas.mem_mixedComponents p T _).mpr ⟨C, rfl⟩⟩)
  constructor
  · intro C D he
    obtain ⟨v, hv⟩ := C.exists_rep
    have hC := (EnlargedGas.mem_mixedComponent p T C v.1).mpr ⟨v.2, hv⟩
    have he' : EnlargedGas.mixedComponent p T C = EnlargedGas.mixedComponent p T D := congrArg Subtype.val he
    rw [he'] at hC
    obtain ⟨_, hD⟩ := (EnlargedGas.mem_mixedComponent p T D v.1).mp hC
    exact hv.symm.trans hD
  · intro D
    obtain ⟨C, hc⟩ := (EnlargedGas.mem_mixedComponents p T D.1).mp D.2
    exact ⟨C, Subtype.ext hc⟩

private theorem chartMixedComponents_equiv
    {X Y F F' : Type*} (S : Finset X) (S' : Finset Y)
    (Q : X → Finset F) (Q' : Y → Finset F') (e : ↥S ≃ ↥S')
    (h : ∀ x y : ↥S, Disjoint (Q x.1) (Q y.1) ↔ Disjoint (Q' (e x).1) (Q' (e y).1)) :
    ∃ E : ↥(EnlargedGas.mixedComponents Q S) ≃ ↥(EnlargedGas.mixedComponents Q' S'),
      ∀ D (z : ↥S), z.1 ∈ D.1 ↔ (e z).1 ∈ (E D).1 := by
  let G := (EnlargedGas.overlapGraph Q).induce (S : Set _)
  let G' := (EnlargedGas.overlapGraph Q').induce (S' : Set _)
  let g : G ≃g G' := ⟨e, by
    intro x y
    change ((e x).1 ≠ (e y).1 ∧ ¬ Disjoint (Q' (e x).1) (Q' (e y).1)) ↔
      (x.1 ≠ y.1 ∧ ¬ Disjoint (Q x.1) (Q y.1))
    rw [← h x y]
    exact and_congr_left' ⟨fun hn he => hn (congrArg Subtype.val (congrArg e (Subtype.ext he))),
      fun hn he => hn (congrArg Subtype.val (e.injective (Subtype.ext he)))⟩⟩
  let l := chartComponentEquiv Q S
  let k := chartComponentEquiv Q' S'
  refine ⟨l.symm.trans (g.connectedComponentEquiv.trans k), fun D z => ?_⟩
  let C : G.ConnectedComponent := l.symm D
  have hD : D.1 = EnlargedGas.mixedComponent Q S C := congrArg Subtype.val (l.apply_symm_apply D).symm
  change z.1 ∈ D.1 ↔ (g z).1 ∈ EnlargedGas.mixedComponent Q' S' (g.connectedComponentEquiv C)
  rw [hD, EnlargedGas.mem_mixedComponent, EnlargedGas.mem_mixedComponent]
  constructor
  · rintro ⟨_, hz⟩
    exact ⟨(g z).2, (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp (φ := g)).mpr hz⟩
  · rintro ⟨_, hz⟩
    exact ⟨z.2, (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp (φ := g)).mp hz⟩

private theorem chartVisible_iff_of_face_image
    {n a b : ℕ+} {T A : Set OrientedReferenceFace} {Z : Set HexVertex}
    {F : Finset (InterfaceFaceOf n a b)} {W : Finset (QuotientHexVertex (diagonalLattice n a b))}
    (hT : T ⊆ A)
    (hF : (F : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' T)
    (hW : (W : Set _) = quotientHex (diagonalLattice n a b) '' Z)
    (hi : Set.InjOn (quotientHex (diagonalLattice n a b))
      (projectedFootprintTriangleSupport A ∪ Z)) :
    interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) W F ↔
      (projectedFootprintTriangleSupport T ∩ Z).Nonempty := by
  constructor
  · rintro ⟨q, hq, x, hx, hxW⟩
    obtain ⟨p, hp, rfl⟩ := hF ▸ (show q ∈ (F : Set _) from hq)
    have hx' : x ∈ quotientPlaquetteTriangles p.1 := by
      rw [← interfaceQuotientPlaquetteTriangles_mk (n := n) (Θ₁ := a) (Θ₂ := b) p.1]
      exact hx
    have hx'' : x = quotientHex (diagonalLattice n a b) (plaquetteEdge p.1.1 p.1.2).1 ∨
        x = quotientHex (diagonalLattice n a b) (plaquetteEdge p.1.1 p.1.2).2 := by
      simpa [quotientPlaquetteTriangles] using hx'
    obtain ⟨w, hw, he⟩ := hW ▸ (show x ∈ (W : Set _) from hxW)
    have witness (v : HexVertex) (hv : v ∈ projectedFootprintTriangleSupport T)
        (hqv : quotientHex (diagonalLattice n a b) v = x) :
        (projectedFootprintTriangleSupport T ∩ Z).Nonempty := by
      have hvA : v ∈ projectedFootprintTriangleSupport A := by
        obtain ⟨f, hf, hfv⟩ := hv
        exact ⟨f, hT hf, hfv⟩
      have hvw := hi (Or.inl hvA) (Or.inr hw) (hqv.trans he.symm)
      exact ⟨v, hv, hvw.symm ▸ hw⟩
    rcases hx'' with h | h
    · exact witness _ ⟨p, hp, Or.inl rfl⟩ h.symm
    · exact witness _ ⟨p, hp, Or.inr rfl⟩ h.symm
  · rintro ⟨v, ⟨q, hq, hv⟩, hz⟩
    let f := quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q
    let x := quotientHex (diagonalLattice n a b) v
    have hf : f ∈ F := by
      change f ∈ (F : Set _)
      rw [hF]
      exact ⟨q, hq, rfl⟩
    have hx : x ∈ W := by
      change x ∈ (W : Set _)
      rw [hW]
      exact ⟨v, hz, rfl⟩
    have hv' : v ∈ projectedPlaquetteTriangles q.1 := by
      simpa [projectedPlaquetteTriangles] using hv
    have hx' : x ∈ interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := a) (Θ₂ := b) f.1 :=
      quotientHex_mem_interfaceQuotientPlaquetteTriangles
        (n := n) (Θ₁ := a) (Θ₂ := b) q.1 v hv'
    exact ⟨f, hf, x, hx', hx⟩

/-- Common lifts of the witness enlargements identify the complete physical
observations. The equivalence preserves which expanded components belong
to each observed group. -/
theorem interfaceChartObservation_equiv_of_enlargement_lifts
    {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b')
    (B : Finset (InterfaceAtomOf M)) (B' : Finset (InterfaceAtomOf M'))
    (enlarge : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (enlarge' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n' a' b'))
    (A : Set OrientedReferenceFace) (Z : Set HexVertex)
    (W : Finset (QuotientHexVertex (diagonalLattice n a b)))
    (W' : Finset (QuotientHexVertex (diagonalLattice n' a' b')))
    (hW : (W : Set _) = quotientHex (diagonalLattice n a b) '' Z)
    (hW' : (W' : Set _) = quotientHex (diagonalLattice n' a' b') '' Z)
    (hi : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) A)
    (hi' : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) A)
    (ht : Set.InjOn (quotientHex (diagonalLattice n a b)) (projectedFootprintTriangleSupport A ∪ Z))
    (ht' : Set.InjOn (quotientHex (diagonalLattice n' a' b')) (projectedFootprintTriangleSupport A ∪ Z))
    (E : ↥(interfacePerturbedExpandedComponents B) ≃ ↥(interfacePerturbedExpandedComponents B'))
    (hE : ∀ D, ∃ T ⊆ A,
        (enlarge D.1 : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' T ∧
        (enlarge' (E D).1 : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' T) :
    let obs := (interfacePerturbedRegroupedComponents B enlarge).filter
      (fun G => interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) W (EnlargedGas.mixedFamilyPattern enlarge G))
    let obs' := (interfacePerturbedRegroupedComponents B' enlarge').filter
      (fun G => interfacePerturbedWindowVisible (n := n') (Θ₁ := a') (Θ₂ := b') W' (EnlargedGas.mixedFamilyPattern enlarge' G))
    ∃ K : ↥obs ≃ ↥obs', ∀ G D, D.1 ∈ G.1 ↔ (E D).1 ∈ (K G).1 := by
  intro obs obs'
  have disj {F : Type} (q : OrientedReferenceFace → F) (inj : Set.InjOn q A)
      {T S : Set OrientedReferenceFace} (hT : T ⊆ A) (hS : S ⊆ A) :
      Disjoint (q '' T) (q '' S) ↔ Disjoint T S := by
    rw [Set.disjoint_left, Set.disjoint_left]
    constructor
    · intro h p hp hps
      exact h (Set.mem_image_of_mem q hp) (Set.mem_image_of_mem q hps)
    · rintro h _ ⟨p, hp, rfl⟩ ⟨s, hs, he⟩
      exact h hp (inj (hS hs) (hT hp) he ▸ hs)
  have hd (D C : ↥(interfacePerturbedExpandedComponents B)) :
      Disjoint (enlarge D.1) (enlarge C.1) ↔ Disjoint (enlarge' (E D).1) (enlarge' (E C).1) := by
    obtain ⟨T, hT, hT₁, hT₂⟩ := hE D
    obtain ⟨S, hS, hS₁, hS₂⟩ := hE C
    rw [← Finset.disjoint_coe, ← Finset.disjoint_coe, hT₁, hT₂, hS₁, hS₂]
    exact (disj _ hi hT hS).trans (disj _ hi' hT hS).symm
  obtain ⟨K, hK⟩ := chartMixedComponents_equiv _ _ enlarge enlarge' E hd
  change ↥(interfacePerturbedRegroupedComponents B enlarge) ≃
    ↥(interfacePerturbedRegroupedComponents B' enlarge') at K
  have hv (D : ↥(interfacePerturbedExpandedComponents B)) :
      interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) W (enlarge D.1) ↔
        interfacePerturbedWindowVisible (n := n') (Θ₁ := a') (Θ₂ := b') W' (enlarge' (E D).1) := by
    obtain ⟨T, hT, hT₁, hT₂⟩ := hE D
    exact (chartVisible_iff_of_face_image hT hT₁ hW ht).trans
      (chartVisible_iff_of_face_image hT hT₂ hW' ht').symm
  have visible_union {X : Type} {m p q : ℕ+} (xs : Finset X)
      (f : X → Finset (InterfaceFaceOf m p q))
      (w : Finset (QuotientHexVertex (diagonalLattice m p q))) :
      interfacePerturbedWindowVisible (n := m) (Θ₁ := p) (Θ₂ := q) w (EnlargedGas.mixedFamilyPattern f xs) ↔
        ∃ x ∈ xs, interfacePerturbedWindowVisible (n := m) (Θ₁ := p) (Θ₂ := q) w (f x) := by
    unfold interfacePerturbedWindowVisible EnlargedGas.mixedFamilyPattern
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨z, ⟨x, hx, hz⟩, v, hv, hw⟩
      exact ⟨x, hx, z, hz, v, hv, hw⟩
    · rintro ⟨x, hx, z, hz, v, hv, hw⟩
      exact ⟨z, ⟨x, hx, hz⟩, v, hv, hw⟩
  have vis (G : ↥(interfacePerturbedRegroupedComponents B enlarge)) :
      interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) W (EnlargedGas.mixedFamilyPattern enlarge G.1) ↔
        interfacePerturbedWindowVisible (n := n') (Θ₁ := a') (Θ₂ := b') W' (EnlargedGas.mixedFamilyPattern enlarge' (K G).1) := by
    have hsub : G.1 ⊆ interfacePerturbedExpandedComponents B := by
      obtain ⟨C, he⟩ := (EnlargedGas.mem_mixedComponents _ _ _).mp G.2
      rw [← he]
      exact EnlargedGas.mixedComponent_subset _ _ C
    have hsub' : (K G).1 ⊆ interfacePerturbedExpandedComponents B' := by
      obtain ⟨C, he⟩ := (EnlargedGas.mem_mixedComponents _ _ _).mp (K G).2
      rw [← he]
      exact EnlargedGas.mixedComponent_subset _ _ C
    rw [visible_union, visible_union]
    constructor
    · rintro ⟨D, hD, hV⟩
      let d : ↥(interfacePerturbedExpandedComponents B) := ⟨D, hsub hD⟩
      exact ⟨(E d).1, (hK G d).mp hD, (hv d).mp hV⟩
    · rintro ⟨D, hD, hV⟩
      obtain ⟨d, he⟩ := E.surjective ⟨D, hsub' hD⟩
      exact ⟨d.1, (hK G d).mpr (by rwa [he]), (hv d).mpr (by rwa [he])⟩
  let e := K.subtypeEquiv (p := fun G =>
      interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) W
        (EnlargedGas.mixedFamilyPattern enlarge G.1))
    (q := fun G => interfacePerturbedWindowVisible (n := n') (Θ₁ := a') (Θ₂ := b') W'
      (EnlargedGas.mixedFamilyPattern enlarge' G.1)) vis
  let lift {X : Type} (s : Finset X) (p : X → Prop) :
      ↥(s.filter p) ≃ {x : ↥s // p x.1} :=
    { toFun := fun x => ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let l := lift (interfacePerturbedRegroupedComponents B enlarge)
    (fun G => interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) W (EnlargedGas.mixedFamilyPattern enlarge G))
  let l' := lift (interfacePerturbedRegroupedComponents B' enlarge')
    (fun G => interfacePerturbedWindowVisible (n := n') (Θ₁ := a') (Θ₂ := b') W' (EnlargedGas.mixedFamilyPattern enlarge' G))
  exact ⟨l.trans (e.trans l'.symm), fun G D => hK (l G).1 D⟩

end
end TiltedIsing.Impl.Interface
