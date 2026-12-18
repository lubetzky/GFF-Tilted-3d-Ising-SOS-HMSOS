-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualComponent
public import TiltedIsing.Impl.Interface.InterfaceInputCylinderTransport
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAnchor

/-! # Transport of actual contact-label weights -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- The actual contact activity is invariant under the physical cylinder label equivalence. -/
theorem interfaceMarkedGas_actualLabel_activity_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (t : ℝ)
    (x : InterfaceContactLabelOf U hn M) :
    contactActivity U.family t (interfacePhysicalContactWorld U hn N.1)
        (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) =
      contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x := by
  have h := interfaceInputPhysicalCylinderLabelEquiv_data U hn M.1 N.1 M.2 N.2 x
  simp only [contactActivity, h.2.1, h.2.2.1]

/-- The actual label mass is invariant under physical cylinder transport. -/
theorem interfaceMarkedGas_actualLabel_mass_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (x : InterfaceContactLabelOf U hn M) :
    interfaceContactLabelMass U hn N
        (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) =
      interfaceContactLabelMass U hn M x :=
  (interfaceInputPhysicalCylinderLabelEquiv_data U hn M.1 N.1 M.2 N.2 x).2.1

/-- The absolute label envelope is invariant under physical cylinder transport. -/
theorem interfaceMarkedGas_actualLabel_envelope_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (t : ℝ)
    (x : InterfaceContactLabelOf U hn M) :
    interfaceMarkEnvelopeWeight U hn N t
        (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) =
      interfaceMarkEnvelopeWeight U hn M t x := by
  simp only [interfaceMarkEnvelopeWeight,
    interfaceMarkedGas_actualLabel_mass_transport U hn M N x,
    interfaceMarkedGas_actualLabel_activity_transport U hn M N t x]

/-- The canonical period transport fixes the class of each cube. -/
theorem interfaceMarkedGas_periodEquiv_mk {L L' : AddSubgroup Cube}
    (h : L = L') (c : Cube) :
    interfaceCylinderPeriodEquiv h (QuotientAddGroup.mk c) = QuotientAddGroup.mk c := by
  subst L'
  rfl

/-- The physical plaquette coordinate is independent of the reference matching. -/
theorem interfaceMarkedGas_actualPlaquette_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :
    interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
      (interfaceInputPhysicalSector U hn M.1) (interfaceInputPhysicalSector U hn N.1)
      (interfaceInputPhysicalSector_period_eq U hn M.1 N.1 M.2 N.2)
      (interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q) =
        interfacePhysicalPlaquetteEquiv U hn N.1 N.2 q := by
  obtain ⟨q, j⟩ := q
  induction q using Quotient.inductionOn with
  | h c =>
    rw [interfacePhysicalPlaquetteEquiv_mk, interfacePhysicalPlaquetteEquiv_mk]
    change (U.auxiliaryPlaquetteEquiv (interfaceInputPhysicalSector U hn N.1)).symm
      ((interfaceCylinderPlaquetteEquivOfPeriodEq _ _
        (interfaceInputPhysicalSector_period_eq U hn M.1 N.1 M.2 N.2))
        ((U.auxiliaryPlaquetteEquiv (interfaceInputPhysicalSector U hn M.1))
          ((U.auxiliaryPlaquetteEquiv (interfaceInputPhysicalSector U hn M.1)).symm
            (j, QuotientAddGroup.mk c)))) = _
    rw [Equiv.apply_symm_apply]
    change (U.auxiliaryPlaquetteEquiv (interfaceInputPhysicalSector U hn N.1)).symm
      (j, interfaceCylinderPeriodEquiv
        (interfaceInputPhysicalSector_period_eq U hn M.1 N.1 M.2 N.2)
        (QuotientAddGroup.mk c)) = _
    rw [interfaceMarkedGas_periodEquiv_mk]
    rfl

/-- The actual component contact-change set is preserved at each physical plaquette. -/
theorem interfaceMarkedGas_actualComponent_contactChange_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :
    interfacePhysicalPlaquetteEquiv U hn N.1 N.2 q ∈
      interfaceCompChange U hn N (interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch) ↔
    interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q ∈ interfaceCompChange U hn M B := by
  obtain ⟨q, j⟩ := q
  induction q using Quotient.inductionOn with
  | h c =>
    change interfaceBondPlaquette U hn N.1 N.2 (c, j) ∈ _ ↔
      interfaceBondPlaquette U hn M.1 M.2 (c, j) ∈ _
    simp only [interfaceCompChange, interfaceGroupContactChange', Finset.mem_symmDiff,
      interfaceBondPlaquette_mem_contactFaces]
    exact interfaceMarkedGas_actualComponent_bondContact_transport U hn M N β t g B hB hpatch (c, j)

/-- The physical-cylinder plaquette equivalence maps the entire component change set. -/
theorem interfaceMarkedGas_actualComponent_contactChange_image
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    (interfaceCompChange U hn M B).image
      (interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
        (interfaceInputPhysicalSector U hn M.1) (interfaceInputPhysicalSector U hn N.1)
        (interfaceInputPhysicalSector_period_eq U hn M.1 N.1 M.2 N.2)) =
      interfaceCompChange U hn N (interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch) := by
  let e := interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
    (interfaceInputPhysicalSector U hn M.1) (interfaceInputPhysicalSector U hn N.1)
    (interfaceInputPhysicalSector_period_eq U hn M.1 N.1 M.2 N.2)
  change (interfaceCompChange U hn M B).image e = _
  ext p
  obtain ⟨q, hq⟩ := (interfacePhysicalPlaquetteEquiv U hn M.1 M.2).surjective (e.symm p)
  have hp : e (interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q) = p := by
    rw [hq, e.apply_symm_apply]
  rw [← hp]
  have hm := interfaceMarkedGas_actualComponent_contactChange_transport U hn M N β t g B hB hpatch q
  have he : e (interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q) =
      interfacePhysicalPlaquetteEquiv U hn N.1 N.2 q :=
    interfaceMarkedGas_actualPlaquette_transport U hn M N q
  constructor
  · intro h
    obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp h
    have : r = interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q := e.injective hreq
    subst r
    rw [he]
    exact hm.mpr hr
  · intro h
    refine Finset.mem_image.mpr ⟨interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q, ?_, rfl⟩
    apply hm.mp
    rwa [← he]

/-- Label transport preserves carrier membership at each physical plaquette. -/
theorem interfaceMarkedGas_actualLabel_carrier_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (x : InterfaceContactLabelOf U hn M)
    (q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :
    interfacePhysicalPlaquetteEquiv U hn N.1 N.2 q ∈
      U.family.carrier (interfacePhysicalContactWorld U hn N.1)
        (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) ↔
    interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q ∈
      U.family.carrier (interfacePhysicalContactWorld U hn M.1) x := by
  rw [(interfaceInputPhysicalCylinderLabelEquiv_data U hn M.1 N.1 M.2 N.2 x).1]
  constructor
  · rintro ⟨p, hp, heq⟩
    have he : p = interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q := by
      apply (interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
        (interfaceInputPhysicalSector U hn M.1) (interfaceInputPhysicalSector U hn N.1)
        (interfaceInputPhysicalSector_period_eq U hn M.1 N.1 M.2 N.2)).injective
      rw [← heq, interfaceMarkedGas_actualPlaquette_transport]
    simpa [he] using hp
  · intro hp
    exact ⟨_, hp, (interfaceMarkedGas_actualPlaquette_transport U hn M N q).symm⟩

/-- The contact faces of a fixed surface correspond under physical transport. -/
theorem interfaceMarkedGas_actualContactFaces_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (σ : PeriodicTorusSurface n Θ₁ Θ₂)
    (q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :
    interfacePhysicalPlaquetteEquiv U hn N.1 N.2 q ∈
        interfacePhysicalContactFaces U hn N.1 N.2 σ ↔
    interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q ∈
        interfacePhysicalContactFaces U hn M.1 M.2 σ := by
  simp only [← Finset.mem_coe, coe_interfacePhysicalContactFaces, Set.mem_image]
  constructor <;> rintro ⟨p, hp, he⟩
  · exact ⟨p, hp, congrArg (interfacePhysicalPlaquetteEquiv U hn M.1 M.2)
      ((interfacePhysicalPlaquetteEquiv U hn N.1 N.2).injective he)⟩
  · exact ⟨p, hp, congrArg (interfacePhysicalPlaquetteEquiv U hn N.1 N.2)
      ((interfacePhysicalPlaquetteEquiv U hn M.1 M.2).injective he)⟩

/-- Reference carrier counts agree when evaluated on the same physical surface. -/
theorem interfaceMarkedGas_actualReferenceCarrier_card_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (σ : PeriodicTorusSurface n Θ₁ Θ₂) (x : InterfaceContactLabelOf U hn M) :
    (interfaceInputReferenceCarrier (φ := σ) U hn N.1 N.2
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x)).card =
    (interfaceInputReferenceCarrier (φ := σ) U hn M.1 M.2 x).card := by
  let e : U.family.Plaquette (interfacePhysicalContactWorld U hn M.1) ≃
      U.family.Plaquette (interfacePhysicalContactWorld U hn N.1) :=
    interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
      (interfaceInputPhysicalSector U hn M.1) (interfaceInputPhysicalSector U hn N.1)
      (interfaceInputPhysicalSector_period_eq U hn M.1 N.1 M.2 N.2)
  have hm (q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :
      e (interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q) ∈
          interfaceInputReferenceCarrier (φ := σ) U hn N.1 N.2
            (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) ↔
      interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q ∈
          interfaceInputReferenceCarrier (φ := σ) U hn M.1 M.2 x := by
    rw [show e (interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q) =
      interfacePhysicalPlaquetteEquiv U hn N.1 N.2 q from
        interfaceMarkedGas_actualPlaquette_transport U hn M N q]
    simp only [interfaceInputReferenceCarrier, Finset.mem_inter]
    exact and_congr (interfaceMarkedGas_actualContactFaces_transport U hn M N σ q)
      (interfaceMarkedGas_actualLabel_carrier_transport U hn M N x q)
  have hi : (interfaceInputReferenceCarrier (φ := σ) U hn M.1 M.2 x).image e =
      interfaceInputReferenceCarrier (φ := σ) U hn N.1 N.2
        (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) := by
    ext p
    obtain ⟨q, hq⟩ := (interfacePhysicalPlaquetteEquiv U hn M.1 M.2).surjective (e.symm p)
    have hp : e (interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q) = p := by
      rw [hq, e.apply_symm_apply]
    rw [← hp]
    simp only [Finset.mem_image, e.injective.eq_iff, exists_eq_right]
    exact (hm q).symm
  rw [← hi]
  exact Finset.card_image_of_injective _ e.injective

/-- The elementary triangles of a transported label are unchanged. -/
theorem interfaceMarkedGas_actualLabel_triangles_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (x : InterfaceContactLabelOf U hn M) :
    interfacePerturbedMarkTriangles U hn N.1 N.2
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) =
    interfacePerturbedMarkTriangles U hn M.1 M.2 x := by
  ext v
  simp only [interfacePerturbedMarkTriangles, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hv⟩
    let q := (interfacePhysicalPlaquetteEquiv U hn N.1 N.2).symm p
    have hp' : interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q ∈
        U.family.carrier (interfacePhysicalContactWorld U hn M.1) x := by
      apply (interfaceMarkedGas_actualLabel_carrier_transport U hn M N x q).mp
      simpa [q] using hp
    refine ⟨interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q, hp', ?_⟩
    simpa [q] using hv
  · rintro ⟨p, hp, hv⟩
    let q := (interfacePhysicalPlaquetteEquiv U hn M.1 M.2).symm p
    have hp' : interfacePhysicalPlaquetteEquiv U hn N.1 N.2 q ∈
        U.family.carrier (interfacePhysicalContactWorld U hn N.1)
          (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) := by
      apply (interfaceMarkedGas_actualLabel_carrier_transport U hn M N x q).mpr
      simpa [q] using hp
    refine ⟨interfacePhysicalPlaquetteEquiv U hn N.1 N.2 q, hp', ?_⟩
    simpa [q] using hv

/-- Closure faces add no new reference faces to the carrier's projected triangles. -/
theorem interfaceMarkedGas_actualMarkFaces_eq_projected
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (x : InterfaceContactLabelOf U hn M) :
    interfaceMarkFaces U hn M x = interfaceFootprintFaces (interfaceReferenceSurface M)
      (interfacePerturbedMarkTriangles U hn M.1 M.2 x) := by
  apply Finset.Subset.antisymm
  · intro q hq
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨v, hv, hvs⟩ := (Finset.mem_filter.mp hs).2
    apply Finset.mem_image.mpr
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rcases Finset.mem_union.mp hv with hv | hv
    · exact ⟨v, hv, hvs⟩
    · obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp hv
      have hpface := p.2
      rw [← Finset.mem_coe, coe_interfacePhysicalContactFaces] at hpface
      obtain ⟨r, hr, hrp⟩ := hpface
      have he : (interfacePhysicalPlaquetteEquiv U hn M.1 M.2).symm p.1 = r.1 := by
        rw [← hrp, Equiv.symm_apply_apply]
      rw [he] at hvp
      have hsr : s.1 = r := by
        by_contra hne
        exact (Finset.disjoint_left.mp
          (interfaceReferenceFaces_triangles_disjoint (sosPhysicalImageReference_monotone M)
            s.2 hr hne) hvs hvp)
      obtain ⟨w, hw, hwm⟩ := interfaceClosureFace_meets_markTriangles U hn M.1 M.2 x p.1
        (Finset.mem_filter.mp hp).2
      rw [he] at hw
      exact ⟨w, hwm, by simpa [hsr] using hw⟩
  · intro q hq
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨v, hv, hvs⟩ := (Finset.mem_filter.mp hs).2
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨v, interfacePerturbedMarkTriangles_subset_markFootprint U hn M.1 M.2 _ x hv, hvs⟩⟩, rfl⟩

/-- A transported mark stays in a common patch once its original footprint does. -/
theorem interfaceMarkedGas_actualMarkFaces_subset_commonPatch
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (x : InterfaceContactLabelOf U hn M) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hx : interfaceMarkFaces U hn M x ⊆ P)
    (hN : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface N).1) :
    interfaceMarkFaces U hn N
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) ⊆ P := by
  rw [interfaceMarkedGas_actualMarkFaces_eq_projected,
    interfaceMarkedGas_actualLabel_triangles_transport]
  intro q hq
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨v, hv, hvs⟩ := (Finset.mem_filter.mp hs).2
  obtain ⟨w, rfl⟩ := quotientHex_surjective (diagonalLattice n Θ₁ Θ₂) v
  have hw := interfaceReferenceTilingClosure_covers (sosPhysicalImageReference_monotone M)
    ({w} : Set HexVertex) (Set.mem_singleton w)
  obtain ⟨r, hr, hwr⟩ := hw
  let qM := quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r
  have hrM : qM ∈ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 :=
    ⟨r, hr.1, rfl⟩
  have htri : quotientHex (diagonalLattice n Θ₁ Θ₂) w ∈
      interfaceQuotientPlaquetteTriangles qM.1 := by
    exact quotientHex_mem_interfaceQuotientPlaquetteTriangles r.1 w (by
      simpa [projectedPlaquetteTriangles] using hwr)
  have hqM : qM ∈ interfaceMarkFaces U hn M x := by
    rw [interfaceMarkedGas_actualMarkFaces_eq_projected]
    exact Finset.mem_image.mpr ⟨⟨qM, hrM⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨_, hv, htri⟩⟩, rfl⟩
  have hqN := hN (hx hqM)
  have he : s.1 = qM := by
    by_contra hne
    exact Finset.disjoint_left.mp
      (interfaceReferenceFaces_triangles_disjoint (sosPhysicalImageReference_monotone N)
        s.2 hqN hne) hvs htri
  simpa [he] using hx hqM

/-- Transported mark footprints agree on a patch common to the two references. -/
theorem interfaceMarkedGas_actualMarkFaces_eq_commonPatch
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (x : InterfaceContactLabelOf U hn M) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hx : interfaceMarkFaces U hn M x ⊆ P)
    (hM : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1)
    (hN : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface N).1) :
    interfaceMarkFaces U hn N
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) =
      interfaceMarkFaces U hn M x := by
  have hy := interfaceMarkedGas_actualMarkFaces_subset_commonPatch U hn M N x P hx hN
  apply Finset.Subset.antisymm
  · intro q hq
    have hqM := hM (hy hq)
    rw [interfaceMarkedGas_actualMarkFaces_eq_projected] at hq ⊢
    rw [interfaceMarkedGas_actualLabel_triangles_transport] at hq
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hq
    subst q
    obtain ⟨v, hv, hvs⟩ := (Finset.mem_filter.mp hs).2
    refine Finset.mem_image.mpr ⟨⟨s.1, hqM⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hv, hvs⟩⟩
  · intro q hq
    have hqN := hN (hx hq)
    rw [interfaceMarkedGas_actualMarkFaces_eq_projected] at hq ⊢
    rw [interfaceMarkedGas_actualLabel_triangles_transport]
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hq
    subst q
    obtain ⟨v, hv, hvs⟩ := (Finset.mem_filter.mp hs).2
    refine Finset.mem_image.mpr ⟨⟨s.1, hqN⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hv, hvs⟩⟩

/-- Reference-carrier membership transports when the actual mark footprint lies
in a face patch common to both reference surfaces. -/
theorem interfaceMarkedGas_actualReferenceCarrier_mem_commonPatch
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (x : InterfaceContactLabelOf U hn M) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hx : interfaceMarkFaces U hn M x ⊆ P)
    (hP : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface N).1)
    (p : U.family.Plaquette (interfacePhysicalContactWorld U hn M.1))
    (hp : p ∈ interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x) :
    interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
      (interfaceInputPhysicalSector U hn M.1) (interfaceInputPhysicalSector U hn N.1)
      (interfaceInputPhysicalSector_period_eq U hn M.1 N.1 M.2 N.2) p ∈
      interfaceInputReferenceCarrier (φ := interfaceReferenceSurface N) U hn N.1 N.2
        (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) := by
  obtain ⟨q, hq, hqp⟩ := interfaceRefCarrier_face_mem_markFaces U hn M x p hp
  have hqN := hP (hx hq)
  rw [← hqp, interfaceMarkedGas_actualPlaquette_transport]
  apply Finset.mem_inter.mpr
  constructor
  · have h : interfacePhysicalPlaquetteEquiv U hn N.1 N.2 q.1 ∈
        (interfacePhysicalContactFaces U hn N.1 N.2 (interfaceReferenceSurface N) : Set _) := by
      rw [coe_interfacePhysicalContactFaces]
      exact ⟨q, hqN, rfl⟩
    exact h
  · exact (interfaceMarkedGas_actualLabel_carrier_transport U hn M N x q.1).mpr (by
      rw [hqp]; exact (Finset.mem_inter.mp hp).2)

/-- The two actual reference-carrier counts agree on a common patch containing
both transported mark footprints. -/
theorem interfaceMarkedGas_actualReferenceCarrier_card_commonPatch
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (x : InterfaceContactLabelOf U hn M) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hx : interfaceMarkFaces U hn M x ⊆ P)
    (hy : interfaceMarkFaces U hn N
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) ⊆ P)
    (hM : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1)
    (hN : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface N).1) :
    (interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).card =
    (interfaceInputReferenceCarrier (φ := interfaceReferenceSurface N) U hn N.1 N.2
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x)).card := by
  let e := interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
    (interfaceInputPhysicalSector U hn M.1) (interfaceInputPhysicalSector U hn N.1)
    (interfaceInputPhysicalSector_period_eq U hn M.1 N.1 M.2 N.2)
  have hi : (interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).image e =
      interfaceInputReferenceCarrier (φ := interfaceReferenceSurface N) U hn N.1 N.2
        (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact interfaceMarkedGas_actualReferenceCarrier_mem_commonPatch U hn M N x P hx hN q hq
    · intro hp
      obtain ⟨q, hq, hqp⟩ := interfaceRefCarrier_face_mem_markFaces U hn N _ p hp
      have hqM := hM (hy hq)
      refine Finset.mem_image.mpr ⟨interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q.1, ?_, ?_⟩
      · apply Finset.mem_inter.mpr
        constructor
        · have h : interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q.1 ∈
              (interfacePhysicalContactFaces U hn M.1 M.2 (interfaceReferenceSurface M) : Set _) := by
            rw [coe_interfacePhysicalContactFaces]
            exact ⟨q, hqM, rfl⟩
          exact h
        · apply (interfaceMarkedGas_actualLabel_carrier_transport U hn M N x q.1).mp
          rw [hqp]
          exact (Finset.mem_inter.mp hp).2
      · exact (interfaceMarkedGas_actualPlaquette_transport U hn M N q.1).trans hqp
  rw [← hi]
  exact (Finset.card_image_of_injective _ e.injective).symm

/-- Reference-mark object weights, including repeated-mark factorials, agree
on the common patch. -/
theorem interfaceMarkedGas_actualRefMark_objWeight_commonPatch
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (x : InterfaceContactLabelOf U hn M) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hx : interfaceMarkFaces U hn M x ⊆ P)
    (hy : interfaceMarkFaces U hn N
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) ⊆ P)
    (hM : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1)
    (hN : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface N).1)
    (p : InterfaceGasRefMark U hn M x) (l : ℕ) :
    let y := interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x
    let q : InterfaceGasRefMark U hn N y := ⟨
      interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
        (interfaceInputPhysicalSector U hn M.1) (interfaceInputPhysicalSector U hn N.1)
        (interfaceInputPhysicalSector_period_eq U hn M.1 N.1 M.2 N.2) p.1,
      interfaceMarkedGas_actualReferenceCarrier_mem_commonPatch U hn M N x P hx hN p.1 p.2⟩
    (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inl p⟩) l =
      (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨y, Sum.inl q⟩) l := by
  dsimp only
  simp only [MarkedGas.GasData.objWeight, interfaceMarkedGasData]
  rw [interfaceMarkedGas_actualLabel_activity_transport U hn M N t x,
    ← interfaceMarkedGas_actualReferenceCarrier_card_commonPatch U hn M N x P hx hy hM hN]

/-- The plaquette transport gives a bijection of the actual reference marks
of a label whose footprint is contained in a common reference patch. -/
def interfaceMarkedGas_actualRefMarkEquiv_commonPatch
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (x : InterfaceContactLabelOf U hn M) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hx : interfaceMarkFaces U hn M x ⊆ P)
    (hM : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1)
    (hN : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface N).1) :
    InterfaceGasRefMark U hn M x ≃ InterfaceGasRefMark U hn N
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) := by
  let e := interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
    (interfaceInputPhysicalSector U hn M.1) (interfaceInputPhysicalSector U hn N.1)
    (interfaceInputPhysicalSector_period_eq U hn M.1 N.1 M.2 N.2)
  let f : InterfaceGasRefMark U hn M x → InterfaceGasRefMark U hn N
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) :=
    fun p => ⟨e p.1, interfaceMarkedGas_actualReferenceCarrier_mem_commonPatch
      U hn M N x P hx hN p.1 p.2⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).2
  constructor
  · intro a b hab
    apply Subtype.ext
    exact e.injective (congrArg Subtype.val hab)
  · simpa only [Fintype.card_coe] using
      interfaceMarkedGas_actualReferenceCarrier_card_commonPatch U hn M N x P hx
        (interfaceMarkedGas_actualMarkFaces_subset_commonPatch U hn M N x P hx hN) hM hN

/-- This actual reference-mark bijection preserves every multiplicity weight. -/
theorem interfaceMarkedGas_actualRefMarkEquiv_weight_commonPatch
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (x : InterfaceContactLabelOf U hn M) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hx : interfaceMarkFaces U hn M x ⊆ P)
    (hM : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1)
    (hN : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface N).1)
    (p : InterfaceGasRefMark U hn M x) (l : ℕ) :
    (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inl p⟩) l =
      (interfaceMarkedGasData U hn N β t).objWeight
        (Sum.inr ⟨_, Sum.inl (interfaceMarkedGas_actualRefMarkEquiv_commonPatch
          U hn M N x P hx hM hN p)⟩) l := by
  exact interfaceMarkedGas_actualRefMark_objWeight_commonPatch U hn M N β t x P hx
    (interfaceMarkedGas_actualMarkFaces_subset_commonPatch U hn M N x P hx hN) hM hN p l

/-- A mark occurring in a configuration has the same footprint on either
reference when the configuration pattern lies in their common patch. -/
theorem interfaceMarkedGas_actualMarkFaces_eq_of_config
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
    (x : InterfaceContactLabelOf U hn M)
    (m : (interfaceMarkedGasData U hn M β t).Mk x)
    (hm : Sum.inr ⟨x, m⟩ ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    interfaceMarkFaces U hn N
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) =
      interfaceMarkFaces U hn M x := by
  apply interfaceMarkedGas_actualMarkFaces_eq_commonPatch U hn M N x
    ((interfaceMarkedGasData U hn M β t).pattern g)
  · intro q hq
    simp only [MarkedGas.GasData.pattern, Finset.mem_biUnion]
    exact ⟨_, hm, hq⟩
  · intro q hq
    have h := interfaceMarkedGas_pattern_subset_patch U hn M β t g hq
    rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe] at h
    exact h
  · intro q hq
    have h := hpatch hq
    rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe] at h
    exact h

/-- A mark occurring in an actual configuration has equal reference-carrier
counts on the two references when its pattern is in the common patch. -/
theorem interfaceMarkedGas_actualReferenceCarrier_card_of_config
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
    (x : InterfaceContactLabelOf U hn M)
    (m : (interfaceMarkedGasData U hn M β t).Mk x)
    (hm : Sum.inr ⟨x, m⟩ ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    (interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).card =
    (interfaceInputReferenceCarrier (φ := interfaceReferenceSurface N) U hn N.1 N.2
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x)).card := by
  let P := (interfaceMarkedGasData U hn M β t).pattern g
  have hx : interfaceMarkFaces U hn M x ⊆ P := by
    intro q hq
    simp only [P, MarkedGas.GasData.pattern, Finset.mem_biUnion]
    exact ⟨_, hm, hq⟩
  have hM : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro q hq
    have h := interfaceMarkedGas_pattern_subset_patch U hn M β t g hq
    rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe] at h
    exact h
  have hN : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface N).1 := by
    intro q hq
    have h := hpatch hq
    rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe] at h
    exact h
  apply interfaceMarkedGas_actualReferenceCarrier_card_commonPatch U hn M N x P hx _ hM hN
  rw [interfaceMarkedGas_actualMarkFaces_eq_of_config U hn M N β t g x m hm hpatch]
  exact hx

/-- An occurring label has a weight-preserving bijection of reference marks
whenever the actual configuration pattern lies in the other reference patch. -/
theorem interfaceMarkedGas_actualRefMarkEquiv_of_config
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
    (x : InterfaceContactLabelOf U hn M)
    (m : (interfaceMarkedGasData U hn M β t).Mk x)
    (hm : Sum.inr ⟨x, m⟩ ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    ∃ e : InterfaceGasRefMark U hn M x ≃ InterfaceGasRefMark U hn N
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
      ∀ p l, (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inl p⟩) l =
        (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨_, Sum.inl (e p)⟩) l := by
  let P := (interfaceMarkedGasData U hn M β t).pattern g
  have hx : interfaceMarkFaces U hn M x ⊆ P := by
    intro q hq
    simp only [P, MarkedGas.GasData.pattern, Finset.mem_biUnion]
    exact ⟨_, hm, hq⟩
  have hM : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro q hq
    have h := interfaceMarkedGas_pattern_subset_patch U hn M β t g hq
    rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe] at h
    exact h
  have hN : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface N).1 := by
    intro q hq
    have h := hpatch hq
    rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe] at h
    exact h
  exact ⟨interfaceMarkedGas_actualRefMarkEquiv_commonPatch U hn M N x P hx hM hN,
    interfaceMarkedGas_actualRefMarkEquiv_weight_commonPatch U hn M N β t x P hx hM hN⟩

/-- Reference-mark weights agree for marks of a label occurring in a configuration
whose pattern lies in the common reference patch. -/
theorem interfaceMarkedGas_actualRefMark_objWeight_of_config
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
    (x : InterfaceContactLabelOf U hn M)
    (m : (interfaceMarkedGasData U hn M β t).Mk x)
    (hm : Sum.inr ⟨x, m⟩ ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (p : InterfaceGasRefMark U hn M x)
    (q : InterfaceGasRefMark U hn N
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x)) (l : ℕ) :
    (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inl p⟩) l =
      (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨_, Sum.inl q⟩) l := by
  simp only [MarkedGas.GasData.objWeight, interfaceMarkedGasData]
  rw [interfaceMarkedGas_actualLabel_activity_transport U hn M N t x,
    ← interfaceMarkedGas_actualReferenceCarrier_card_of_config U hn M N β t g x m hm hpatch]

/-- Touching is preserved for a mark and a component occurring in an actual
configuration whose pattern lies in the common patch. -/
theorem interfaceMarkedGas_actualTouching_transport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (x : InterfaceContactLabelOf U hn M)
        (m : (interfaceMarkedGasData U hn M β t).Mk x)
        (hm : Sum.inr ⟨x, m⟩ ∈ g.support) (B : InterfaceGasComp M)
        (hB : Sum.inl B ∈ g.support)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        (InterfaceGasTouching U hn M β x B ↔
          InterfaceGasTouching U hn N β
            (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x)
            (interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch)) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualComponentTransport_footprint
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g x m hm B hB hpatch hsys
  unfold InterfaceGasTouching
  rw [← hβ₀ U β hβ hn M N t g B hB hpatch hsys,
    interfaceMarkedGas_actualMarkFaces_eq_of_config U hn M N β t g x m hm hpatch]

/-- The reference contact indicator agrees for a label in an actual
configuration supported on a common reference patch. -/
theorem interfaceMarkedGas_actualContact_empty_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
    (x : InterfaceContactLabelOf U hn M)
    (m : (interfaceMarkedGasData U hn M β t).Mk x)
    (hm : Sum.inr ⟨x, m⟩ ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    interfaceCompContact U hn M x ∅ =
      interfaceCompContact U hn N
        (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) ∅ := by
  have hc := interfaceMarkedGas_actualReferenceCarrier_card_of_config U hn M N β t g x m hm hpatch
  have he : (interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).Nonempty ↔
      (interfaceInputReferenceCarrier (φ := interfaceReferenceSurface N) U hn N.1 N.2
        (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x)).Nonempty := by
    rw [← Finset.card_pos, ← Finset.card_pos, hc]
  simp only [interfaceCompContact, interfaceCompToggled]
  apply if_congr
  · simpa [interfaceInputReferenceCarrier, Finset.Nonempty, Finset.mem_inter,
      Finset.mem_symmDiff] using he
  · rfl
  · rfl

/-- Every component required by an interaction mark in a valid actual
configuration can be transported to a component touching the transported label. -/
theorem interfaceMarkedGas_actualInteraction_components_transport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (x : InterfaceContactLabelOf U hn M) (v : InterfaceGasIntMark U hn M β x)
        (hm : Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∀ B ∈ v.1, ∃ hB : Sum.inl B ∈ g.support,
          InterfaceGasTouching U hn N β
            (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x)
            (interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualTouching_transport
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg x v hm hpatch hsys B hB
  have hm' : g (Sum.inr ⟨x, Sum.inr v⟩) ≠ 0 := Finsupp.mem_support_iff.mp hm
  have hB' : Sum.inl B ∈ g.support := by
    apply Finsupp.mem_support_iff.mpr
    exact hg.2.2 ⟨x, Sum.inr v⟩ hm' B hB
  exact ⟨hB', (hβ₀ U β hβ hn M N t g x (Sum.inr v) hm B hB' hpatch hsys).mp (v.2.2 B hB)⟩

/-- An interaction mark occurring in a valid actual configuration transports
to an interaction mark whose required components are precisely the transports
of the original required components. -/
theorem interfaceMarkedGas_actualInteraction_mark_transport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (hg : (interfaceMarkedGasData U hn M β t).Valid g)
        (x : InterfaceContactLabelOf U hn M) (v : InterfaceGasIntMark U hn M β x)
        (hm : Sum.inr ⟨x, Sum.inr v⟩ ∈ g.support)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∃ w : InterfaceGasIntMark U hn N β
          (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x),
          ∀ C, C ∈ w.1 ↔ ∃ B ∈ v.1, ∃ hB : Sum.inl B ∈ g.support,
            C = interfaceMarkedGas_actualComponentTransport U hn M N β t g B hB hpatch := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualInteraction_components_transport
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g hg x v hm hpatch hsys
  let h := hβ₀ U β hβ hn M N t g hg x v hm hpatch hsys
  let f : ↥v.1 → InterfaceGasComp N := fun B =>
    interfaceMarkedGas_actualComponentTransport U hn M N β t g B.1
      (Classical.choose (h B.1 B.2)) hpatch
  refine ⟨⟨v.1.attach.image f, ?_, ?_⟩, ?_⟩
  · obtain ⟨B, hB⟩ := v.2.1
    exact ⟨f ⟨B, hB⟩, Finset.mem_image.mpr ⟨⟨B, hB⟩, Finset.mem_attach _ _, rfl⟩⟩
  · intro C hC
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hC
    exact Classical.choose_spec (h B.1 B.2)
  · intro C
    constructor
    · intro hC
      obtain ⟨B, _, hBC⟩ := Finset.mem_image.mp hC
      exact ⟨B.1, B.2, Classical.choose (h B.1 B.2), hBC.symm⟩
    · rintro ⟨B, hB, hBg, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨B, hB⟩, Finset.mem_attach _ _, rfl⟩

end
end TiltedIsing.Impl.Interface
