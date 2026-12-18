-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceReanchoredChartRetentionEquiv
public import TiltedIsing.Impl.Interface.InterfaceFamilyChartObservationCode
import TiltedIsing.Impl.Interface.InterfaceFamilyChartObservation
import TiltedIsing.Impl.RG.PeriodicLocalityOutputChart
import TiltedIsing.Impl.Interface.InterfacePerturbedFootprintGraph

/-! # Observations of retained histories over arbitrary reference lifts -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG TiltedIsing.Impl.Sos.EnlargedGas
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
private theorem reanchoredObservationEquiv
    {n a b n' a' b' : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (ψ : PeriodicTorusSurface n' a' b') (hψ : IsMonotoneSurface ψ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (B' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ))
    (enlarge : Finset (@InterfaceProposedGroupHistory n a b φ hφ) → Finset (InterfaceFaceOf n a b))
    (enlarge' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ) → Finset (InterfaceFaceOf n' a' b'))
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

private theorem chart_image_eq_of_membership
    {X Y Z : Type*} [DecidableEq Z] (S : Finset X) (S' : Finset Y) (e : ↥S ≃ ↥S')
    (T : Finset X) (T' : Finset Y) (hT : T ⊆ S) (hT' : T' ⊆ S')
    (f : X → Z) (f' : Y → Z) (hf : ∀ x : ↥S, f x.1 = f' (e x).1)
    (h : ∀ x : ↥S, x.1 ∈ T ↔ (e x).1 ∈ T') :
    T.image f = T'.image f' := by
  ext v
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    let z : ↥S := ⟨x, hT hx⟩
    exact ⟨(e z).1, (h z).mp hx, (hf z).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, he⟩ := e.surjective ⟨y, hT' hy⟩
    exact ⟨x.1, (h x).mpr (by rwa [he]), by simpa only [he] using hf x⟩

private theorem chart_mixedComponent_subset
    {X F : Type*} (Q : X → Finset F) (S : Finset X)
    {D : Finset X} (hD : D ∈ mixedComponents Q S) : D ⊆ S := by
  obtain ⟨C, rfl⟩ := (mem_mixedComponents Q S D).mp hD
  exact mixedComponent_subset Q S C

/-- The component and atom correspondences identify the two encoded physical observations. -/
private theorem reanchoredCodeOfMembership
    {n a b n' a' b' : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (ψ : PeriodicTorusSurface n' a' b') (hψ : IsMonotoneSurface ψ.1)
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (enlarge : Finset (@InterfaceProposedGroupHistory n a b φ hφ) → Finset (InterfaceFaceOf n a b))
    (enlarge' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ) → Finset (InterfaceFaceOf n' a' b'))
    (visible : Finset (InterfaceFaceOf n a b) → Prop)
    (visible' : Finset (InterfaceFaceOf n' a' b') → Prop)
    {W : Finset (InterfaceFaceOf n a b)} {W' : Finset (InterfaceFaceOf n' a' b')}
    (X : InterfacePerturbedWindowHistories enlarge W)
    (X' : InterfacePerturbedWindowHistories enlarge' W')
    (e : ↥X.1.1 ≃ ↥X'.1.1)
    (he : ∀ z : ↥X.1.1, interfaceChartAtomCode ch z.1 = interfaceChartAtomCode ch' (e z).1)
    (E : ↥(interfacePerturbedExpandedComponents X.1.1) ≃ ↥(interfacePerturbedExpandedComponents X'.1.1))
    (K : ↥(interfacePerturbedWindowObservation enlarge visible X) ≃
      ↥(interfacePerturbedWindowObservation enlarge' visible' X'))
    (hE : ∀ D (z : ↥X.1.1), z.1 ∈ D.1 ↔ (e z).1 ∈ (E D).1)
    (hK : ∀ G D, D.1 ∈ G.1 ↔ (E D).1 ∈ (K G).1) :
    interfaceChartObservationCode ch (interfacePerturbedWindowObservation enlarge visible X) =
      interfaceChartObservationCode ch' (interfacePerturbedWindowObservation enlarge' visible' X') ∧
    (∀ g : ↥(interfacePerturbedWindowObservation enlarge visible X),
      interfaceChartObservationCode ch {(g.1)} = interfaceChartObservationCode ch' {(K g).1}) := by
  have hD (D : ↥(interfacePerturbedExpandedComponents X.1.1)) :
      D.1.image (interfaceChartAtomCode ch) = (E D).1.image (interfaceChartAtomCode ch') :=
    chart_image_eq_of_membership _ _ e _ _
      (chart_mixedComponent_subset _ _ D.2) (chart_mixedComponent_subset _ _ (E D).2)
      _ _ he (hE D)
  unfold interfaceChartObservationCode
  have hG (G : ↥(interfacePerturbedWindowObservation enlarge visible X)) :
      G.1.image (fun d => d.image (interfaceChartAtomCode ch)) =
        (K G).1.image (fun d => d.image (interfaceChartAtomCode ch')) :=
    chart_image_eq_of_membership _ _ E _ _
      (chart_mixedComponent_subset _ _ (Finset.mem_filter.mp G.2).1)
      (chart_mixedComponent_subset _ _ (Finset.mem_filter.mp (K G).2).1)
      _ _ hD (hK G)
  refine ⟨chart_image_eq_of_membership _ _ K _ _ (Finset.Subset.refl _) (Finset.Subset.refl _)
    _ _ hG (fun G => iff_of_true G.2 (K G).2), ?_⟩
  intro g
  simp only [Finset.image_singleton, hG g]

/-- Each matched expanded component has a common planar enlargement,
and the pairing preserves the full membership of its isolated atoms. -/
private theorem reanchoredComponentLifts
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
    ∀ {n a b n' a' b' : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (ψ : PeriodicTorusSurface n' a' b') (hψ : IsMonotoneSurface ψ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (B' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ))
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (P : Set OrientedReferenceFace)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (o : DiagonalPoint) (r : ℝ), 0 ≤ r → 6 * r + 4 < (n : ℝ) → 6 * r + 4 < (n' : ℝ) →
    ∀ (e : ↥B ≃ ↥B'),
    (∀ z : ↥B, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1)) →
    (∀ z : ↥B, ∀ H : InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1,
      interfacePlanarExpandedAtomFaces H.history ⊆ P) →
    ∀ (Q : Finset (HexVertex × HexVertex)),
    (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 →
    (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage ψ.1 →
    Set.InjOn (projectPeriodicTile n a b) (Q : Set (HexVertex × HexVertex)) →
    Set.InjOn (projectPeriodicTile n' a' b') (Q : Set (HexVertex × HexVertex)) →
    SosLocalPlanarHistory.faceTile '' P ⊆ (Q : Set (HexVertex × HexVertex)) →
    tilingClosure (surfacePlaquetteImage φ.1)
      (triangularBallUnion (lozengeCenter '' (SosLocalPlanarHistory.faceTile '' P)) (historyRadius β)) ⊆
        (Q : Set (HexVertex × HexVertex)) →
    InterfaceAtomsCompatible B →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) P →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) P →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n a b →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n' a' b' →
    ∀ (A : Set OrientedReferenceFace),
    A ⊆ orientedReferenceFaces φ.1 →
    A ⊆ orientedReferenceFaces ψ.1 →
    (Q : Set (HexVertex × HexVertex)) ⊆ SosLocalPlanarHistory.faceTile '' A →
    P ⊆ A →
    ∃ E : ↥(interfacePerturbedExpandedComponents B) ≃ ↥(interfacePerturbedExpandedComponents B'),
      (∀ D (z : ↥B), z.1 ∈ D.1 ↔ (e z).1 ∈ (E D).1) ∧
      ∀ D, ∃ T ⊆ A,
        (interfaceWitnessEnlargementAtReference (φ := φ) (hφ := hφ) U β D.1 : Set _) =
          quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' T ∧
        (interfaceWitnessEnlargementAtReference (φ := ψ) (hφ := hψ) V β (E D).1 : Set _) =
          quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' T := by
  obtain ⟨β₀, hβ₀⟩ := interfaceWitnessEnlargementAtReference_lift_of_chart_closure U V
  refine ⟨β₀, ?_⟩
  intro β hβ n a b n' a' b' φ hφ ψ hψ B B' ch ch' P hψP o r hr hn hn'
    e paired hclosed Q hQ hQ' hQinj hQinj' hP hball hc hi hi' hs hs'
    A hA hA' hQA hPA
  obtain ⟨E, hE⟩ := interfaceExpandedComponents_equiv_of_chart_swap e paired hclosed hi hi'
  have sub (D : ↥(interfacePerturbedExpandedComponents B)) : D.1 ⊆ B := by
    obtain ⟨C, hC⟩ := (EnlargedGas.mem_mixedComponents _ _ _).mp D.2
    rw [← hC]
    exact EnlargedGas.mixedComponent_subset _ _ C
  have sub' (D : ↥(interfacePerturbedExpandedComponents B')) : D.1 ⊆ B' := by
    obtain ⟨C, hC⟩ := (EnlargedGas.mem_mixedComponents _ _ _).mp D.2
    rw [← hC]
    exact EnlargedGas.mixedComponent_subset _ _ C
  refine ⟨E, hE, fun D => ?_⟩
  let inc : ↥D.1 → ↥B := fun z => ⟨z.1, sub D z.2⟩
  let mapped : ↥D.1 → ↥(E D).1 := fun z => ⟨(e (inc z)).1, (hE D (inc z)).mp z.2⟩
  have hsurj : Function.Surjective mapped := by
    intro z'
    obtain ⟨z, hz⟩ := e.surjective ⟨z'.1, sub' (E D) z'.2⟩
    have hz' : (e z).1 ∈ (E D).1 := by rw [hz]; exact z'.2
    have hzv : (e z).1 = z'.1 := congrArg Subtype.val hz
    exact ⟨⟨z.1, (hE D z).mpr hz'⟩, Subtype.ext hzv⟩
  have hinj : Function.Injective mapped := by
    intro z w hz
    have hv := congrArg (fun t : ↥(E D).1 => t.1) hz
    have he := e.injective (Subtype.ext (show (e (inc z)).1 = (e (inc w)).1 from hv) : e (inc z) = e (inc w))
    exact Subtype.ext (show (inc z).1 = (inc w).1 from congrArg Subtype.val he)
  let d := Equiv.ofBijective mapped ⟨hinj, hsurj⟩
  have hconn : ((EnlargedGas.overlapGraph (@interfacePerturbedExpandedPattern n a b
      φ hφ)).induce (D.1 : Set _)).Connected := by
    obtain ⟨C, hC⟩ := (EnlargedGas.mem_mixedComponents _ _ _).mp D.2
    rw [← hC]
    exact EnlargedGas.mixedComponent_connected _ _ C
  exact hβ₀ β hβ φ hφ ψ hψ D.1 (E D).1 ch ch' P hψP o r hr hn hn'
    d (fun z => paired (inc z)) (fun z => hclosed (inc z)) Q hQ hQ' hQinj hQinj'
    hP hball (hc.mono (sub D)) hi hi' hconn hs hs' A hA hA' hQA hPA

private theorem chartRetained_pair
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁)
    (β : ℝ) {n a b n' a' b' : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (ψ : PeriodicTorusSurface n' a' b') (hψ : IsMonotoneSurface ψ.1) :
    ∀ (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
      (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
      (ha' : c * (n' : ℝ) ≤ a') (hb' : c * (n' : ℝ) ≤ b')
      (L R : Fin 3 → ℤ) (ω : ℤ) (hω0 : 0 ≤ ω) (hω : ∀ j, R j - L j ≤ ω)
      (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
      (hn' : 4 * (ω : ℝ) + 16 < c * (n' : ℝ)),
    let ch := interfaceWindowBoxChart n a b c hc hc1 ha hb L R ω hω0 hω hn
    let ch' := interfaceWindowBoxChart n' a' b' c hc hc1 ha' hb' L R ω hω0 hω hn'
    ∀ (o : DiagonalPoint) (r D : ℝ),
      6 * (D + 8) < (n : ℝ) →
      (∀ x ∈ ch.W, (hexL1 (diagProj x) (⌊o.1⌋, ⌊o.2⌋) : ℝ) ≤ D) →
    ∀ (F : Set OrientedReferenceFace) (hφF : F ⊆ orientedReferenceFaces φ.1)
      (hψF : F ⊆ orientedReferenceFaces ψ.1),
      (∀ q ∈ F, q.1.1 ∈ planarHistory_cubeBox L R) →
      (∀ q ∈ F, periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r) →
      (∀ v ∈ projectedFootprintTriangleSupport F, periodDistance true (triangleCenter v) o ≤ D + 8) →
    ∀ (W : Finset (InterfaceFaceOf n a b)) (W' : Finset (InterfaceFaceOf n' a' b')),
      (W : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F →
    ∀ (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
      (hL : ∀ d, H.lower.assignedFootprint d ⊆ F)
      (hV : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ F),
    let H' := interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ) H F hL hψF hV
    ∀ (hH : H.ConfinedTo ch.W) (hH' : H'.ConfinedTo ch'.W)
      (X : InterfacePerturbedWindowHistories (interfaceWitnessEnlargementAtReference (φ := φ) (hφ := hφ) U β) W)
      (X' : InterfacePerturbedWindowHistories (interfaceWitnessEnlargementAtReference (φ := ψ) (hφ := hψ) V β) W'),
    (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 =
      interfaceCopyHistory ch H hH.1 hH.2 →
    (interfaceBudgetCompatibleCollectionHistoryEquiv W' X'.1).1 =
      interfaceCopyHistory ch' H' hH'.1 hH'.2 →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) F →
    ∃ e : ↥X.1.1 ≃ ↥X'.1.1,
      (∀ z : ↥X.1.1, Nonempty (InterfaceAtomChartSwap ch ch' F hψF o r z.1 (e z).1)) ∧
      (∀ z : ↥X.1.1, ∀ I : InterfaceAtomChartSwap ch ch' F hψF o r z.1 (e z).1,
        interfacePlanarExpandedAtomFaces I.history ⊆ F) := by
  intro c hc hc1 ha hb ha' hb' L R ω hω0 hω hn hn' ch ch'
    o r D hnD hD F hφF hψF hbox hball htri W W' hW H hL hV H' hH hH' X X' hX hX' hi'
  let B := X.1.1
  have hB : interfaceHistoryAtoms (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 = B :=
    congrArg Subtype.val ((interfaceBudgetCompatibleCollectionHistoryEquiv W).left_inv X.1)
  have hcover := interfaceWitnessEnlargementAtReference_cover (φ := φ) (hφ := hφ) U β
  have hWbox (q : InterfaceFaceOf n a b) (hq : q ∈ W) :
      ∃ f ∈ orientedReferenceFaces φ.1, f.1.1 ∈ planarHistory_cubeBox L R ∧
        quotientOrientedFace (tiltedTorusQuotientCarrier n a b) f = q := by
    have hq' : q ∈ (W : Set (InterfaceFaceOf n a b)) := hq
    rw [hW] at hq'
    obtain ⟨f, hf, he⟩ := hq'
    exact ⟨f, hφF hf, hbox f hf, he⟩
  have hExp (z : @InterfaceProposedGroupHistory n a b φ hφ) (hz : z ∈ B) : interfacePerturbedExpandedPattern z ⊆ W :=
    interfaceWindowHistory_expandedPattern_subset _ hcover W X z (hB.symm ▸ hz)
  have hLoc (z : ↥B) : InterfaceHistoryLocalized z.1.history ch :=
    interfaceWindowHistory_atoms_localized_box c hc hc1 ha hb L R ω hω0 hω hn
      _ hcover W hWbox X z.1 z.2
  have hbox' (q : OrientedReferenceFace) (hq : q ∈ F) :
      q.1.1 ∈ planarHistory_cubeBox (interfaceBoxLower L ω) (interfaceBoxUpper R ω) := by
    have hp := (planarHistory_mem_cubeBox L R q.1.1).mp (hbox q hq)
    apply (planarHistory_mem_cubeBox _ _ q.1.1).mpr
    intro j
    fin_cases j
    · change interfaceBoxLower L ω 0 ≤ cubeCoord q.1.1 0 ∧ cubeCoord q.1.1 0 ≤ interfaceBoxUpper R ω 0
      simpa only [interfaceBoxLower_zero, interfaceBoxUpper_zero] using hp 0
    · change interfaceBoxLower L ω 1 ≤ cubeCoord q.1.1 1 ∧ cubeCoord q.1.1 1 ≤ interfaceBoxUpper R ω 1
      simpa only [interfaceBoxLower_one, interfaceBoxUpper_one] using hp 1
    · change interfaceBoxLower L ω 2 ≤ cubeCoord q.1.1 2 ∧ cubeCoord q.1.1 2 ≤ interfaceBoxUpper R ω 2
      rw [interfaceBoxLower_two, interfaceBoxUpper_two]
      obtain ⟨hl, hu⟩ := hp 2
      omega
  obtain ⟨B', e, paired⟩ := interfaceFamilyChartSwap_exists_of_window
    c hc hc1 ha hb ha' hb' (interfaceBoxLower L ω) (interfaceBoxUpper R ω)
    (((3 * ω + 2 : ℤ)) : ℝ) (interfaceEnlargedBox_width L R ω hω0 hω)
    (interfaceEnlargedBox_small c n ω hω0 hn) (interfaceEnlargedBox_small c n' ω hω0 hn')
    B W hExp F hφF hψF hbox' hW.subset o r hball hLoc
  have hats : B = interfaceHistoryAtoms (interfaceCopyHistory ch H hH.1 hH.2) :=
    (congrArg Subtype.val ((interfaceBudgetCompatibleCollectionHistoryEquiv W).left_inv X.1)).symm.trans
      (congrArg interfaceHistoryAtoms hX)
  let e₀ : ↥(interfaceHistoryAtoms (interfaceCopyHistory ch H hH.1 hH.2)) ≃ ↥B :=
    Equiv.subtypeEquivRight (fun x => by change x ∈ _ ↔ x ∈ B; rw [← hats])
  let e₁ := e₀.trans e
  have hpair₁ (z : ↥(interfaceHistoryAtoms (interfaceCopyHistory ch H hH.1 hH.2))) :
      Nonempty (InterfaceAtomChartSwap ch ch' F hψF o r z.1 (e₁ z).1) :=
    ⟨(paired (e₀ z)).choose⟩
  have hats' : X'.1.1 = B' := by
    calc
      X'.1.1 = interfaceHistoryAtoms (interfaceBudgetCompatibleCollectionHistoryEquiv W' X'.1).1 :=
        (congrArg Subtype.val ((interfaceBudgetCompatibleCollectionHistoryEquiv W').left_inv X'.1)).symm
      _ = interfaceHistoryAtoms (interfaceCopyHistory ch' H' hH'.1 hH'.2) := congrArg interfaceHistoryAtoms hX'
      _ = B' := interfaceCopyHistory_atoms_eq_of_chart_swap ch ch' H F hL hψF hV hH o r hH'
        B' e₁ hpair₁ hi'
  have hClosed (z : ↥B) (I : InterfaceAtomChartSwap ch ch' F hψF o r z.1 (e z).1) :
      interfacePlanarExpandedAtomFaces I.history ⊆ F :=
    interfaceAtomChartSwap_expanded_subset_of_window I W (hExp z.1 z.2) hφF hW.subset D hnD htri hD
  let k : ↥B' ≃ ↥X'.1.1 :=
    Equiv.subtypeEquivRight (fun x => by change x ∈ B' ↔ x ∈ X'.1.1; rw [hats'])
  let E := e.trans k
  exact ⟨E, fun z => ⟨(paired z).choose⟩, fun z I => hClosed z I⟩

/-- For the actual retained copies of a planar reference swap, each matched
expanded component has a common planar enlargement. The same correspondence
preserves component membership in the observed groups and their observation
code (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceChartWindowObservation_lifts_of_reference_swap
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ {n a b n' a' b' : ℕ+}
      (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (ψ : PeriodicTorusSurface n' a' b') (hψ : IsMonotoneSurface ψ.1),
    ∀ (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
      (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
      (ha' : c * (n' : ℝ) ≤ a') (hb' : c * (n' : ℝ) ≤ b')
      (L R : Fin 3 → ℤ) (ω : ℤ) (hω0 : 0 ≤ ω) (hω : ∀ j, R j - L j ≤ ω)
      (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
      (hn' : 4 * (ω : ℝ) + 16 < c * (n' : ℝ)),
    let ch := interfaceWindowBoxChart n a b c hc hc1 ha hb L R ω hω0 hω hn
    let ch' := interfaceWindowBoxChart n' a' b' c hc hc1 ha' hb' L R ω hω0 hω hn'
    ∀ (o : DiagonalPoint) (r D : ℝ), 0 ≤ r → 0 ≤ historyRadius β →
      6 * (D + 8) < (n : ℝ) →
      6 * (r + historyRadius β + 10) < (n : ℝ) →
      6 * (r + historyRadius β + 10) < (n' : ℝ) →
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n a b →
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n' a' b' →
      (∀ x ∈ ch.W, (hexL1 (diagProj x) (⌊o.1⌋, ⌊o.2⌋) : ℝ) ≤ D) →
    ∀ (F : Set OrientedReferenceFace) (_hφF : F ⊆ orientedReferenceFaces φ.1)
      (hψF : F ⊆ orientedReferenceFaces ψ.1),
      (∀ q ∈ F, q.1.1 ∈ planarHistory_cubeBox L R) →
      (∀ q ∈ F, periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r) →
      (∀ v ∈ projectedFootprintTriangleSupport F, periodDistance true (triangleCenter v) o ≤ D + 8) →
      (∀ q ∈ orientedReferenceFaces φ.1,
        periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤
          r + historyRadius β + 9 → q ∈ orientedReferenceFaces ψ.1) →
    ∀ (W : Finset (InterfaceFaceOf n a b)) (W' : Finset (InterfaceFaceOf n' a' b')),
      (W : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F →
      (W' : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' F →
    ∀ (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
      (hL : ∀ d, H.lower.assignedFootprint d ⊆ F)
      (hV : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ F),
    let H' := interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ) H F hL hψF hV
    ∀ (hH : H.ConfinedTo ch.W) (hH' : H'.ConfinedTo ch'.W)
      (X : InterfacePerturbedWindowHistories (interfaceWitnessEnlargementAtReference (φ := φ) (hφ := hφ) U β) W)
      (X' : InterfacePerturbedWindowHistories (interfaceWitnessEnlargementAtReference (φ := ψ) (hφ := hψ) V β) W'),
    (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 =
      interfaceCopyHistory ch H hH.1 hH.2 →
    (interfaceBudgetCompatibleCollectionHistoryEquiv W' X'.1).1 =
      interfaceCopyHistory ch' H' hH'.1 hH'.2 →
    ∀ (Z : Set HexVertex)
      (O : Finset (QuotientHexVertex (diagonalLattice n a b)))
      (O' : Finset (QuotientHexVertex (diagonalLattice n' a' b'))),
      (O : Set _) = quotientHex (diagonalLattice n a b) '' Z →
      (O' : Set _) = quotientHex (diagonalLattice n' a' b') '' Z →
      (∀ v ∈ Z, periodDistance true (triangleCenter v) o ≤ r) →
    let enl := interfaceWitnessEnlargementAtReference (φ := φ) (hφ := hφ) U β
    let enl' := interfaceWitnessEnlargementAtReference (φ := ψ) (hφ := hψ) V β
    let obs := interfacePerturbedWindowObservation enl
      (interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) O) X
    let obs' := interfacePerturbedWindowObservation enl'
      (interfacePerturbedWindowVisible (n := n') (Θ₁ := a') (Θ₂ := b') O') X'
    ∃ (A : Set OrientedReferenceFace)
      (e : ↥X.1.1 ≃ ↥X'.1.1)
      (E : ↥(interfacePerturbedExpandedComponents X.1.1) ≃
        ↥(interfacePerturbedExpandedComponents X'.1.1))
      (G : ↥obs ≃ ↥obs'),
      A ⊆ orientedReferenceFaces φ.1 ∧ A ⊆ orientedReferenceFaces ψ.1 ∧
      (∀ v ∈ projectedFootprintTriangleSupport A,
        periodDistance true (triangleCenter v) o ≤ r + historyRadius β + 10) ∧
      (∀ z : ↥X.1.1, Nonempty (InterfaceAtomChartSwap ch ch' F hψF o r z.1 (e z).1)) ∧
      (∀ D (z : ↥X.1.1), z.1 ∈ D.1 ↔ (e z).1 ∈ (E D).1) ∧
      (∀ g D, D.1 ∈ g.1 ↔ (E D).1 ∈ (G g).1) ∧
      (∀ D, ∃ T ⊆ A,
        (enl D.1 : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' T ∧
        (enl' (E D).1 : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' T) ∧
      interfaceChartObservationCode ch obs = interfaceChartObservationCode ch' obs' ∧
      ∀ g : ↥obs, interfaceChartObservationCode ch {g.1} = interfaceChartObservationCode ch' {(G g).1} := by
  obtain ⟨β₀, hβ₀⟩ := reanchoredComponentLifts U V
  refine ⟨β₀, ?_⟩
  intro β hβ n a b n' a' b' φ hφ ψ hψ c hc hc1 ha hb ha' hb' L R ω hω0 hω hn hn'
    ch ch' o r D hr hR hnD ht ht' hs hs' hD F hφF hψF hbox hball htri hcommon W W' hW _hW'
    H hL hV H' hH hH' X X' hX hX' Z O O' hO hO' hZ enl enl' obs obs'
  obtain ⟨Q, A, hA, hA', hFA, hQA, hQ, hQ', hi, hi', hAi, hAi', htube, hAt⟩ :=
    interfaceChartTubePatch_exists_of_ball φ hφ ψ hψ F hφF o r (historyRadius β) hR hball hcommon ht ht'
  obtain ⟨E, paired, hClosed⟩ := chartRetained_pair U V β φ hφ ψ hψ c hc hc1 ha hb ha' hb'
    L R ω hω0 hω hn hn' o r D hnD hD F hφF hψF hbox hball htri W W' hW
    H hL hV hH hH' X X' hX hX' (hAi'.mono hFA)
  have hZB (v : HexVertex) (hv : v ∈ projectedFootprintTriangleSupport A ∪ Z) :
      periodDistance true (triangleCenter v) o ≤ r + historyRadius β + 10 := by
    rcases hv with h | h
    · exact hAt v h
    · linarith [hZ v h]
  obtain ⟨D, hD, lifts⟩ := hβ₀ β hβ φ hφ ψ hψ X.1.1 X'.1.1 ch ch' F hψF o r hr
    (by linarith) (by linarith) E paired hClosed
    Q hQ hQ' hi hi' (hQA.symm ▸ Set.image_mono hFA) htube X.1.2.2
    (hAi.mono hFA) (hAi'.mono hFA) hs hs' A hA hA' hQA.subset hFA
  obtain ⟨G, hG⟩ := reanchoredObservationEquiv φ hφ ψ hψ X.1.1 X'.1.1
    (interfaceWitnessEnlargementAtReference (φ := φ) (hφ := hφ) U β) (interfaceWitnessEnlargementAtReference (φ := ψ) (hφ := hψ) V β)
    A Z O O' hO hO' hAi hAi'
    ((quotientHex_injOn_centerBall (Θ₁ := a) (Θ₂ := b) o _ ht).mono hZB)
    ((quotientHex_injOn_centerBall (Θ₁ := a') (Θ₂ := b') o _ ht').mono hZB) D lifts
  refine ⟨A, E, D, G, hA, hA', hAt, paired, hD, hG, lifts, ?_⟩
  exact reanchoredCodeOfMembership φ hφ ψ hψ ch ch' _ _ _ _ X X' E
    (fun z => interfaceChartAtomCode_eq_of_chart_swap (paired z).some) D G hD hG
/-- On a common embedded window, the physical observations of the copied
history and of its planar reference swap have the same planar code. -/
theorem interfaceChartWindowObservationCode_eq_of_reference_swap
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ {n a b n' a' b' : ℕ+}
      (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (ψ : PeriodicTorusSurface n' a' b') (hψ : IsMonotoneSurface ψ.1),
    ∀ (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
      (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
      (ha' : c * (n' : ℝ) ≤ a') (hb' : c * (n' : ℝ) ≤ b')
      (L R : Fin 3 → ℤ) (ω : ℤ) (hω0 : 0 ≤ ω) (hω : ∀ j, R j - L j ≤ ω)
      (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
      (hn' : 4 * (ω : ℝ) + 16 < c * (n' : ℝ)),
    let ch := interfaceWindowBoxChart n a b c hc hc1 ha hb L R ω hω0 hω hn
    let ch' := interfaceWindowBoxChart n' a' b' c hc hc1 ha' hb' L R ω hω0 hω hn'
    ∀ (o : DiagonalPoint) (r D : ℝ), 0 ≤ r → 0 ≤ historyRadius β →
      6 * (D + 8) < (n : ℝ) →
      6 * (r + historyRadius β + 10) < (n : ℝ) →
      6 * (r + historyRadius β + 10) < (n' : ℝ) →
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n a b →
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n' a' b' →
      (∀ x ∈ ch.W, (hexL1 (diagProj x) (⌊o.1⌋, ⌊o.2⌋) : ℝ) ≤ D) →
    ∀ (F : Set OrientedReferenceFace) (_hφF : F ⊆ orientedReferenceFaces φ.1)
      (hψF : F ⊆ orientedReferenceFaces ψ.1),
      (∀ q ∈ F, q.1.1 ∈ planarHistory_cubeBox L R) →
      (∀ q ∈ F, periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r) →
      (∀ v ∈ projectedFootprintTriangleSupport F, periodDistance true (triangleCenter v) o ≤ D + 8) →
      (∀ q ∈ orientedReferenceFaces φ.1,
        periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤
          r + historyRadius β + 9 → q ∈ orientedReferenceFaces ψ.1) →
    ∀ (W : Finset (InterfaceFaceOf n a b)) (W' : Finset (InterfaceFaceOf n' a' b')),
      (W : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F →
      (W' : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' F →
    ∀ (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
      (hL : ∀ d, H.lower.assignedFootprint d ⊆ F)
      (hV : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ F),
    let H' := interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ) H F hL hψF hV
    ∀ (hH : H.ConfinedTo ch.W) (hH' : H'.ConfinedTo ch'.W)
      (X : InterfacePerturbedWindowHistories (interfaceWitnessEnlargementAtReference (φ := φ) (hφ := hφ) U β) W)
      (X' : InterfacePerturbedWindowHistories (interfaceWitnessEnlargementAtReference (φ := ψ) (hφ := hψ) V β) W'),
    (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 =
      interfaceCopyHistory ch H hH.1 hH.2 →
    (interfaceBudgetCompatibleCollectionHistoryEquiv W' X'.1).1 =
      interfaceCopyHistory ch' H' hH'.1 hH'.2 →
    ∀ (Z : Set HexVertex)
      (O : Finset (QuotientHexVertex (diagonalLattice n a b)))
      (O' : Finset (QuotientHexVertex (diagonalLattice n' a' b'))),
      (O : Set _) = quotientHex (diagonalLattice n a b) '' Z →
      (O' : Set _) = quotientHex (diagonalLattice n' a' b') '' Z →
      (∀ v ∈ Z, periodDistance true (triangleCenter v) o ≤ r) →
      interfaceChartObservationCode ch (interfacePerturbedWindowObservation
        (interfaceWitnessEnlargementAtReference (φ := φ) (hφ := hφ) U β)
        (interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) O) X) =
      interfaceChartObservationCode ch' (interfacePerturbedWindowObservation
        (interfaceWitnessEnlargementAtReference (φ := ψ) (hφ := hψ) V β)
        (interfacePerturbedWindowVisible (n := n') (Θ₁ := a') (Θ₂ := b') O') X') := by
  obtain ⟨β₀, hβ₀⟩ := interfaceChartWindowObservation_lifts_of_reference_swap U V
  refine ⟨β₀, ?_⟩
  intro β hβ n a b n' a' b' φ hφ ψ hψ c hc hc1 ha hb ha' hb' L R ω hω0 hω hn hn'
    ch ch' o r D hr hR hnD ht ht' hs hs' hD F hφF hψF hbox hball htri hcommon W W' hW hW'
    H hL hV H' hH hH' X X' hX hX' Z O O' hO hO' hZ
  obtain ⟨A, e, E, G, hA, hA', _hAt, hpair, hatoms, hgroups, hlifts, hcode, hgroupCode⟩ :=
    hβ₀ β hβ φ hφ ψ hψ c hc hc1 ha hb ha' hb' L R ω hω0 hω hn hn'
      o r D hr hR hnD ht ht' hs hs' hD F hφF hψF hbox hball htri hcommon W W' hW hW'
      H hL hV hH hH' X X' hX hX' Z O O' hO hO' hZ
  exact hcode

end
end TiltedIsing.Impl.Interface
