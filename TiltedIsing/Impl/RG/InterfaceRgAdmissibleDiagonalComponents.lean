-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleDiagonalContact
import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualComponent

/-! # Equivalence of components in diagonally aligned windows -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical

noncomputable section

/-- Components whose enlarged footprints stay in the decoded pattern. -/
abbrev InterfaceRgComponentsIn
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :=
  {B : InterfaceGasComp M // interfaceWitnessEnlargement U β M B.1 ⊆ interfaceRgPatternFaces M P}

/-- Each atom of either component is paired through the shifted stage relation. -/
def InterfaceRgDiagonalComponentMatch
    {n Θ₁ Θ₂ : ℕ+} {M N : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (K : ℤ) (B : InterfaceGasComp M) (D : InterfaceGasComp N) : Prop :=
  (∀ a ∈ B.1, ∃ b ∈ D.1, InterfaceRgDiagonalAtomMatch K a b) ∧
  (∀ b ∈ D.1, ∃ a ∈ B.1, InterfaceRgDiagonalAtomMatch K a b)

/-- The component correspondence reverses through the inverse shift. -/
theorem InterfaceRgDiagonalComponentMatch.symm
    {n Θ₁ Θ₂ : ℕ+} {M N : RootingVolumeTorusTiling n Θ₁ Θ₂}
    {K : ℤ} {B : InterfaceGasComp M} {D : InterfaceGasComp N}
    (h : InterfaceRgDiagonalComponentMatch K B D) :
    InterfaceRgDiagonalComponentMatch (-K) D B := by
  constructor
  · intro b hb
    obtain ⟨a, ha, he⟩ := h.2 b hb
    exact ⟨a, ha, he.symm⟩
  · intro a ha
    obtain ⟨b, hb, he⟩ := h.1 a ha
    exact ⟨b, hb, he.symm⟩

/-- The atom embedding witnesses the component correspondence. -/
theorem InterfaceRgDiagonalComponentMatch.of_map
    {n Θ₁ Θ₂ : ℕ+} {M N : RootingVolumeTorusTiling n Θ₁ Θ₂}
    {K : ℤ} {B : InterfaceGasComp M} {D : InterfaceGasComp N}
    (e : ↥B.1 ↪ InterfaceAtomOf N) (he : D.1 = B.1.attach.map e)
    (h : ∀ a : ↥B.1, InterfaceRgDiagonalAtomMatch K a.1 (e a)) :
    InterfaceRgDiagonalComponentMatch K B D := by
  constructor
  · intro a ha
    let i : ↥B.1 := ⟨a, ha⟩
    exact ⟨e i, he ▸ Finset.mem_map.mpr ⟨i, Finset.mem_attach _ _, rfl⟩, h i⟩
  · intro b hb
    rw [he] at hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hb
    exact ⟨i.1, i.2, h i⟩

/-- A component's match on the second reference is unique. -/
theorem InterfaceRgDiagonalComponentMatch.right_unique
    {n Θ₁ Θ₂ : ℕ+} {M N : RootingVolumeTorusTiling n Θ₁ Θ₂}
    {K : ℤ} {B : InterfaceGasComp M} {D E : InterfaceGasComp N}
    (hD : InterfaceRgDiagonalComponentMatch K B D) (hE : InterfaceRgDiagonalComponentMatch K B E) :
    D = E := by
  apply Subtype.ext
  ext b
  constructor
  · intro hb
    obtain ⟨a, ha, hm⟩ := hD.2 b hb
    obtain ⟨b', hb', hm'⟩ := hE.1 a ha
    exact hm.right_unique hm' ▸ hb'
  · intro hb
    obtain ⟨a, ha, hm⟩ := hE.2 b hb
    obtain ⟨b', hb', hm'⟩ := hD.1 a ha
    exact hm.right_unique hm' ▸ hb'

/-- Actual components supported in the two decoded patterns are in bijection.
The correspondence preserves the two footprints, energy, and all contact changes. -/
theorem interfaceRgActualReference_componentsEquiv_of_alignment :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (t : ℝ)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        P ∈ canonicalCompletionPatterns
          (physicalFootprintReference (interfaceReferenceSurface M)
            (sosPhysicalImageReference_monotone M)).matching.descend →
        P ∈ canonicalCompletionPatterns
          (physicalFootprintReference (interfaceReferenceSurface N)
            (sosPhysicalImageReference_monotone N)).matching.descend →
        InterfaceRgWitnessScaleOrSmall β n Θ₁ Θ₂ →
        ∀ (K : ℤ),
        sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
          sosSmallLocality_faceWindow (interfaceReferenceSurface N) P →
        let shift := fun q : InterfaceFaceOf n Θ₁ Θ₂ =>
          ((q.1.1 + QuotientAddGroup.mk (K,K,K), q.1.2), q.2)
        ∃ e : InterfaceRgComponentsIn U β M P ≃ InterfaceRgComponentsIn U β N P,
          ∀ B : InterfaceRgComponentsIn U β M P,
            InterfaceRgDiagonalComponentMatch K B.1 (e B).1 ∧
            interfaceExpandedComponentPattern N (e B).1.1 =
              (interfaceExpandedComponentPattern M B.1.1).image shift ∧
            interfaceExpandedComponentExcess N (e B).1.1 =
              interfaceExpandedComponentExcess M B.1.1 ∧
            interfaceWitnessEnlargement U β N (e B).1.1 =
              (interfaceWitnessEnlargement U β M B.1.1).image shift ∧
            ∀ q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3,
              interfacePhysicalPlaquetteEquiv U hn N.1 N.2 (q.1 + QuotientAddGroup.mk (K,K,K), q.2) ∈
                  interfaceCompChange U hn N (e B).1 ↔
                interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q ∈ interfaceCompChange U hn M B.1 := by
  obtain ⟨β₀, hβ₀⟩ := interfaceRgActualReference_componentContactChange_of_alignment
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hM hN hsys K hK shift
  have existsTarget (A A' : RootingVolumeTorusTiling n Θ₁ Θ₂) (l : ℤ)
      (hA : P ∈ canonicalCompletionPatterns
        (physicalFootprintReference (interfaceReferenceSurface A)
          (sosPhysicalImageReference_monotone A)).matching.descend)
      (hA' : P ∈ canonicalCompletionPatterns
        (physicalFootprintReference (interfaceReferenceSurface A')
          (sosPhysicalImageReference_monotone A')).matching.descend)
      (hl : sosLocalityFaceShift (l,l,l) '' sosSmallLocality_faceWindow (interfaceReferenceSurface A) P =
        sosSmallLocality_faceWindow (interfaceReferenceSurface A') P)
      (B : InterfaceRgComponentsIn U β A P) :
      ∃ D : InterfaceRgComponentsIn U β A' P,
        InterfaceRgDiagonalComponentMatch l B.1 D.1 ∧
        interfaceExpandedComponentPattern A' D.1.1 =
          (interfaceExpandedComponentPattern A B.1.1).image (fun q : InterfaceFaceOf n Θ₁ Θ₂ =>
            ((q.1.1 + QuotientAddGroup.mk (l,l,l), q.1.2), q.2)) ∧
        interfaceExpandedComponentExcess A' D.1.1 = interfaceExpandedComponentExcess A B.1.1 ∧
        interfaceWitnessEnlargement U β A' D.1.1 =
          (interfaceWitnessEnlargement U β A B.1.1).image (fun q : InterfaceFaceOf n Θ₁ Θ₂ =>
            ((q.1.1 + QuotientAddGroup.mk (l,l,l), q.1.2), q.2)) ∧
        ∀ q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3,
          interfacePhysicalPlaquetteEquiv U hn A'.1 A'.2 (q.1 + QuotientAddGroup.mk (l,l,l), q.2) ∈
              interfaceCompChange U hn A' D.1 ↔
            interfacePhysicalPlaquetteEquiv U hn A.1 A.2 q ∈ interfaceCompChange U hn A B.1 := by
    let G := interfaceMarkedGasData U hn A β t
    let o : G.Obj := Sum.inl B.1
    let g : G.Config := Finsupp.single o 1
    have hg : G.pattern g ⊆ interfaceRgPatternFaces A P := by
      simpa only [G, g, o, interfaceMarkedGas_singleComponent_pattern] using B.2
    have hB : Sum.inl B.1 ∈ g.support := by
      change o ∈ (Finsupp.single o (1 : ℕ)).support
      simp
    obtain ⟨D, e, he, ha, hpattern, hmass, hfoot, hcontact⟩ :=
      hβ₀ U β hβ hn A A' t P hA hA' hsys l hl g hg B.1 hB
    have hsub : interfaceWitnessEnlargement U β A' D.1 ⊆ interfaceRgPatternFaces A' P := by
      intro q hq
      rw [hfoot] at hq
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      apply Finset.mem_coe.mp
      rw [interfaceRgActualReference_decodedFaces_of_alignment A A' P l hl]
      exact ⟨r, B.2 hr, rfl⟩
    exact ⟨⟨D, hsub⟩, InterfaceRgDiagonalComponentMatch.of_map e he ha, hpattern, hmass, hfoot, hcontact⟩
  let forward := existsTarget M N K hM hN hK
  let backward := existsTarget N M (-K) hN hM
    (interfaceRgActualReference_faceWindow_alignment_symm M N P K hK)
  let e : InterfaceRgComponentsIn U β M P ≃ InterfaceRgComponentsIn U β N P :=
    { toFun B := (forward B).choose
      invFun D := (backward D).choose
      left_inv B := by
        apply Subtype.ext
        exact ((backward (forward B).choose).choose_spec.1).right_unique (forward B).choose_spec.1.symm
      right_inv D := by
        apply Subtype.ext
        have hr := (backward D).choose_spec.1.symm
        rw [neg_neg] at hr
        exact ((forward (backward D).choose).choose_spec.1).right_unique hr }
  exact ⟨e, fun B => (forward B).choose_spec⟩

end
end TiltedIsing.Impl.RG
