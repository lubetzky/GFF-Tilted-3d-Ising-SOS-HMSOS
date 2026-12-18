-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceReanchoredChartObservation
public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeRegroupedFaces

/-! # Common enlargement faces of retained group observations -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

private theorem retainedGroupAtoms_equiv
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (B' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ))
    (G : Finset (Finset (@InterfaceProposedGroupHistory n a b φ hφ))) (G' : Finset (Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ)))
    (hG : G ⊆ interfacePerturbedExpandedComponents B)
    (hG' : G' ⊆ interfacePerturbedExpandedComponents B')
    (e : ↥B ≃ ↥B')
    (E : ↥(interfacePerturbedExpandedComponents B) ≃ ↥(interfacePerturbedExpandedComponents B'))
    (hE : ∀ D (z : ↥B), z.1 ∈ D.1 ↔ (e z).1 ∈ (E D).1)
    (hK : ∀ D, D.1 ∈ G ↔ (E D).1 ∈ G') :
    ∃ f : ↥(G.biUnion id) ≃ ↥(G'.biUnion id),
      ∀ z, (f z).1 = (e ⟨z.1, by
        obtain ⟨D, hD, hz⟩ := Finset.mem_biUnion.mp z.2
        obtain ⟨C, hC⟩ := (EnlargedGas.mem_mixedComponents _ _ D).mp (hG hD)
        exact (hC ▸ EnlargedGas.mixedComponent_subset _ _ C) hz⟩).1 := by
  have sub (D : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (hD : D ∈ interfacePerturbedExpandedComponents B) :
      D ⊆ B := by
    obtain ⟨C, rfl⟩ := (EnlargedGas.mem_mixedComponents _ _ D).mp hD
    exact EnlargedGas.mixedComponent_subset _ _ C
  have sub' (D : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ)) (hD : D ∈ interfacePerturbedExpandedComponents B') :
      D ⊆ B' := by
    obtain ⟨C, rfl⟩ := (EnlargedGas.mem_mixedComponents _ _ D).mp hD
    exact EnlargedGas.mixedComponent_subset _ _ C
  have hs : (G.biUnion id) ⊆ B := by
    intro z hz
    obtain ⟨D, hD, hzD⟩ := Finset.mem_biUnion.mp hz
    exact sub D (hG hD) hzD
  have hs' : (G'.biUnion id) ⊆ B' := by
    intro z hz
    obtain ⟨D, hD, hzD⟩ := Finset.mem_biUnion.mp hz
    exact sub' D (hG' hD) hzD
  have he (z : ↥B) : z.1 ∈ (G.biUnion id) ↔ (e z).1 ∈ (G'.biUnion id) := by
    constructor
    · intro hz
      obtain ⟨D, hD, hzD⟩ := Finset.mem_biUnion.mp hz
      let d : ↥(interfacePerturbedExpandedComponents B) := ⟨D, hG hD⟩
      exact Finset.mem_biUnion.mpr ⟨(E d).1, (hK d).mp hD, (hE d z).mp hzD⟩
    · intro hz
      obtain ⟨D', hD', hzD'⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨d, hd⟩ := E.surjective ⟨D', hG' hD'⟩
      have hmem : (E d).1 ∈ G' := by simpa only [hd] using hD'
      have hzmem : (e z).1 ∈ (E d).1 := by simpa only [hd, id_eq] using hzD'
      exact Finset.mem_biUnion.mpr ⟨d.1, (hK d).mpr hmem, (hE d z).mpr hzmem⟩
  let l : ↥(G.biUnion id) ≃ {z : ↥B // z.1 ∈ (G.biUnion id)} :=
    { toFun := fun z => ⟨⟨z.1, hs z.2⟩, z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let l' : ↥(G'.biUnion id) ≃ {z : ↥B' // z.1 ∈ (G'.biUnion id)} :=
    { toFun := fun z => ⟨⟨z.1, hs' z.2⟩, z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨l.trans ((e.subtypeEquiv he).trans l'.symm), fun _ => rfl⟩

/-- The actual geometric groups observed in two retained copies of a planar
reference swap have common enlarged patterns on the common reference patch
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceKernelLaw_retained_groups_common_faces_atReference_of_reference_swap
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
    ∃ (P : Set OrientedReferenceFace) (K : ↥obs ≃ ↥obs'),
      P ⊆ orientedReferenceFaces φ.1 ∧ P ⊆ orientedReferenceFaces ψ.1 ∧
      (∀ v ∈ projectedFootprintTriangleSupport P,
        periodDistance true (triangleCenter v) o ≤ r + historyRadius β + 10) ∧
      ∀ g : ↥obs,
        interfaceChartObservationCode ch {g.1} = interfaceChartObservationCode ch' {(K g).1} ∧
        (∃ f : ↥(g.1.biUnion id) ≃ ↥((K g).1.biUnion id),
          ∀ z, Nonempty (InterfaceAtomChartSwap ch ch' F hψF o r z.1 (f z).1)) ∧
        ∃ T ⊆ P,
          (EnlargedGas.mixedFamilyPattern enl g.1 : Set _) =
            quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' T ∧
          (EnlargedGas.mixedFamilyPattern enl' (K g).1 : Set _) =
            quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' T := by
  obtain ⟨β₀, hβ₀⟩ := interfaceChartWindowObservation_lifts_of_reference_swap U V
  refine ⟨β₀, ?_⟩
  intro β hβ n a b n' a' b' φ hφ ψ hψ c hc hc1 ha hb ha' hb' L R ω hω0 hω hn hn'
    ch ch' o r D hr hR hnD ht ht' hs hs' hD F hφF hψF hbox hball htri hcommon W W' hW hW'
    H hL hV H' hH hH' X X' hX hX' Z O O' hO hO' hZ enl enl' obs obs'
  obtain ⟨P, e, E, K, hP, hP', hbound, hpair, hatoms, hgroups, hlifts, hcode, hgroupCode⟩ :=
    hβ₀ β hβ φ hφ ψ hψ c hc hc1 ha hb ha' hb' L R ω hω0 hω hn hn'
      o r D hr hR hnD ht ht' hs hs' hD F hφF hψF hbox hball htri hcommon W W' hW hW'
      H hL hV hH hH' X X' hX hX' Z O O' hO hO' hZ
  refine ⟨P, K, hP, hP', hbound, fun g => ⟨hgroupCode g, ?_⟩⟩
  have hG := (Finset.mem_filter.mp g.2).1
  have hG' := (Finset.mem_filter.mp (K g).2).1
  obtain ⟨C, hC⟩ := (EnlargedGas.mem_mixedComponents _ _ _).mp hG
  obtain ⟨C', hC'⟩ := (EnlargedGas.mem_mixedComponents _ _ _).mp hG'
  have hsub : g.1 ⊆ interfacePerturbedExpandedComponents X.1.1 :=
    hC ▸ EnlargedGas.mixedComponent_subset _ _ C
  have hsub' : (K g).1 ⊆ interfacePerturbedExpandedComponents X'.1.1 :=
    hC' ▸ EnlargedGas.mixedComponent_subset _ _ C'
  constructor
  · obtain ⟨f, hf⟩ := retainedGroupAtoms_equiv X.1.1 X'.1.1 g.1 (K g).1
      hsub hsub' e E hatoms (hgroups g)
    refine ⟨f, fun z => ?_⟩
    rw [hf z]
    apply hpair ⟨z.1, ?_⟩
    obtain ⟨D, hD, hz⟩ := Finset.mem_biUnion.mp z.2
    obtain ⟨C, hC⟩ := (EnlargedGas.mem_mixedComponents _ _ D).mp (hsub hD)
    exact (hC ▸ EnlargedGas.mixedComponent_subset _ _ C) hz
  · exact interfaceRegroupedPattern_common_faces_atReference_of_component_lifts
      X.1.1 X'.1.1 enl enl' P E hlifts g.1 (K g).1 hsub hsub' (hgroups g)

/-- The actual geometric groups observed in two retained copies of a planar
reference swap have common enlarged patterns on the common reference patch
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceKernelLaw_retained_groups_common_faces_of_reference_swap
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ {n a b n' a' b' : ℕ+}
      (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b'),
    let φ := interfaceReferenceSurface M
    let ψ := interfaceReferenceSurface M'
    let hφ := sosPhysicalImageReference_monotone M
    let hψ := sosPhysicalImageReference_monotone M'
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
      (X : InterfacePerturbedWindowHistories (interfaceWitnessEnlargement U β M) W)
      (X' : InterfacePerturbedWindowHistories (interfaceWitnessEnlargement V β M') W'),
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
    let enl := interfaceWitnessEnlargement U β M
    let enl' := interfaceWitnessEnlargement V β M'
    let obs := interfacePerturbedWindowObservation enl
      (interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) O) X
    let obs' := interfacePerturbedWindowObservation enl'
      (interfacePerturbedWindowVisible (n := n') (Θ₁ := a') (Θ₂ := b') O') X'
    ∃ (P : Set OrientedReferenceFace) (K : ↥obs ≃ ↥obs'),
      P ⊆ orientedReferenceFaces φ.1 ∧ P ⊆ orientedReferenceFaces ψ.1 ∧
      (∀ v ∈ projectedFootprintTriangleSupport P,
        periodDistance true (triangleCenter v) o ≤ r + historyRadius β + 10) ∧
      ∀ g : ↥obs,
        interfaceChartObservationCode ch {g.1} = interfaceChartObservationCode ch' {(K g).1} ∧
        ∃ T ⊆ P,
          (EnlargedGas.mixedFamilyPattern enl g.1 : Set _) =
            quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' T ∧
          (EnlargedGas.mixedFamilyPattern enl' (K g).1 : Set _) =
            quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' T := by
  obtain ⟨β₀, hβ₀⟩ := interfaceChartWindowObservation_lifts_of_reference_swap U V
  refine ⟨β₀, ?_⟩
  intro β hβ n a b n' a' b' M M' φ ψ hφ hψ c hc hc1 ha hb ha' hb' L R ω hω0 hω hn hn'
    ch ch' o r D hr hR hnD ht ht' hs hs' hD F hφF hψF hbox hball htri hcommon W W' hW hW'
    H hL hV H' hH hH' X X' hX hX' Z O O' hO hO' hZ enl enl' obs obs'
  obtain ⟨P, e, E, K, hP, hP', hbound, hpair, hatoms, hgroups, hlifts, hcode, hgroupCode⟩ :=
    hβ₀ β hβ φ hφ ψ hψ c hc hc1 ha hb ha' hb' L R ω hω0 hω hn hn'
      o r D hr hR hnD ht ht' hs hs' hD F hφF hψF hbox hball htri hcommon W W' hW hW'
      H hL hV hH hH' X X' hX hX' Z O O' hO hO' hZ
  refine ⟨P, K, hP, hP', hbound, fun g => ⟨hgroupCode g, ?_⟩⟩
  have hG := (Finset.mem_filter.mp g.2).1
  have hG' := (Finset.mem_filter.mp (K g).2).1
  obtain ⟨C, hC⟩ := (EnlargedGas.mem_mixedComponents _ _ _).mp hG
  obtain ⟨C', hC'⟩ := (EnlargedGas.mem_mixedComponents _ _ _).mp hG'
  apply interfaceRegroupedPattern_common_faces_of_component_lifts X.1.1 X'.1.1
    enl enl' P E hlifts g.1 (K g).1
  · rw [← hC]
    exact EnlargedGas.mixedComponent_subset _ _ C
  · rw [← hC']
    exact EnlargedGas.mixedComponent_subset _ _ C'
  · exact hgroups g

end
end TiltedIsing.Impl.Interface
