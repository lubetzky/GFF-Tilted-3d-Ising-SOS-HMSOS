-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualLabels

/-! # Contact indicators on a common reference patch -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.Sos
open scoped Classical symmDiff
noncomputable section

/-- The reference carrier itself transports for a mark in the actual configuration. -/
theorem interfaceMarkedGas_actualReferenceCarrier_image_of_config
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
    (x : InterfaceContactLabelOf U hn M)
    (m : (interfaceMarkedGasData U hn M β t).Mk x)
    (hm : Sum.inr ⟨x, m⟩ ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    (interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).image
      (interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
        (interfaceInputPhysicalSector U hn M.1) (interfaceInputPhysicalSector U hn N.1)
        (interfaceInputPhysicalSector_period_eq U hn M.1 N.1 M.2 N.2)) =
    interfaceInputReferenceCarrier (φ := interfaceReferenceSurface N) U hn N.1 N.2
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) := by
  let e : U.family.Plaquette (interfacePhysicalContactWorld U hn M.1) ≃
      U.family.Plaquette (interfacePhysicalContactWorld U hn N.1) :=
    interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
    (interfaceInputPhysicalSector U hn M.1) (interfaceInputPhysicalSector U hn N.1)
    (interfaceInputPhysicalSector_period_eq U hn M.1 N.1 M.2 N.2)
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    apply interfaceMarkedGas_actualReferenceCarrier_mem_commonPatch U hn M N x
      ((interfaceMarkedGasData U hn M β t).pattern g)
    · intro q hq
      simp only [MarkedGas.GasData.pattern, Finset.mem_biUnion]
      exact ⟨_, hm, hq⟩
    · intro q hq
      have h := hpatch hq
      rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe] at h
      exact h
    · exact hq
  · change _ ≤ ((interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).image e).card
    exact le_trans (le_of_eq (interfaceMarkedGas_actualReferenceCarrier_card_of_config U hn M N β t g x m hm hpatch).symm)
      (le_of_eq (Finset.card_image_of_injective _ e.injective).symm)

/-- Contact indicators agree for every selected family of actual components. -/
theorem interfaceMarkedGas_actualContact_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
    (x : InterfaceContactLabelOf U hn M)
    (m : (interfaceMarkedGasData U hn M β t).Mk x)
    (hm : Sum.inr ⟨x, m⟩ ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (T : Finset (InterfaceGasComp M)) (hT : ∀ B ∈ T, Sum.inl B ∈ g.support) :
    let f : ↥T → InterfaceGasComp N := fun B =>
      interfaceMarkedGas_actualComponentTransport U hn M N β t g B.1 (hT B.1 B.2) hpatch
    interfaceCompContact U hn M x T =
      interfaceCompContact U hn N
        (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x)
        (T.attach.image f) := by
  dsimp only
  let e : U.family.Plaquette (interfacePhysicalContactWorld U hn M.1) ≃
      U.family.Plaquette (interfacePhysicalContactWorld U hn N.1) :=
    interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
    (interfaceInputPhysicalSector U hn M.1) (interfaceInputPhysicalSector U hn N.1)
    (interfaceInputPhysicalSector_period_eq U hn M.1 N.1 M.2 N.2)
  let f : ↥T → InterfaceGasComp N := fun B =>
    interfaceMarkedGas_actualComponentTransport U hn M N β t g B.1 (hT B.1 B.2) hpatch
  have hc (p) : e p ∈ U.family.carrier (interfacePhysicalContactWorld U hn N.1)
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) ↔
      p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M.1) x := by
    obtain ⟨q, rfl⟩ := (interfacePhysicalPlaquetteEquiv U hn M.1 M.2).surjective p
    have he : e (interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q) =
        interfacePhysicalPlaquetteEquiv U hn N.1 N.2 q :=
      interfaceMarkedGas_actualPlaquette_transport U hn M N q
    rw [he]
    exact interfaceMarkedGas_actualLabel_carrier_transport U hn M N x q
  have hr (p) (hp : p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M.1) x) :
      e p ∈ interfacePhysicalContactFaces U hn N.1 N.2 (interfaceReferenceSurface N) ↔
      p ∈ interfacePhysicalContactFaces U hn M.1 M.2 (interfaceReferenceSurface M) := by
    have h := interfaceMarkedGas_actualReferenceCarrier_image_of_config U hn M N β t g x m hm hpatch
    have hi : e p ∈ (interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).image e ↔
        p ∈ interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨q, hq, he⟩
        exact e.injective he ▸ hq
      · intro hq
        exact ⟨p, hq, rfl⟩
    change (interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).image e = _ at h
    rw [h] at hi
    constructor
    · intro hN
      have hmem : e p ∈ interfaceInputReferenceCarrier (φ := interfaceReferenceSurface N) U hn N.1 N.2
          (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) :=
        Finset.mem_inter.mpr ⟨hN, (hc p).mpr hp⟩
      exact (Finset.mem_inter.mp (hi.mp hmem)).1
    · intro hM
      have hmem : p ∈ interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x :=
        Finset.mem_inter.mpr ⟨hM, hp⟩
      exact (Finset.mem_inter.mp (hi.mpr hmem)).1
  have hb (p) : e p ∈ (T.attach.image f).biUnion (interfaceCompChange U hn N) ↔
      p ∈ T.biUnion (interfaceCompChange U hn M) := by
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨C, ⟨B, rfl⟩, hC⟩
      have hi := interfaceMarkedGas_actualComponent_contactChange_image U hn M N β t g B.1 (hT B.1 B.2) hpatch
      change (interfaceCompChange U hn M B.1).image e = _ at hi
      rw [← hi] at hC
      obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hC
      exact ⟨B.1, B.2, e.injective he ▸ hq⟩
    · rintro ⟨B, hBT, hB⟩
      refine ⟨f ⟨B, hBT⟩, ⟨⟨B, hBT⟩, rfl⟩, ?_⟩
      have hi := interfaceMarkedGas_actualComponent_contactChange_image U hn M N β t g B (hT B hBT) hpatch
      change (interfaceCompChange U hn M B).image e = _ at hi
      rw [← hi]
      exact Finset.mem_image.mpr ⟨p, hB, rfl⟩
  change (if ∃ p ∈ interfaceCompToggled U hn M T,
    p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M.1) x then (1 : ℤ) else 0) =
    (if ∃ p ∈ interfaceCompToggled U hn N (T.attach.image f),
    p ∈ U.family.carrier (interfacePhysicalContactWorld U hn N.1)
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) then 1 else 0)
  apply if_congr
  · constructor
    · rintro ⟨p, hp, hpc⟩
      refine ⟨e p, ?_, (hc p).mpr hpc⟩
      simpa only [interfaceCompToggled, Finset.mem_symmDiff, hr p hpc, hb p] using hp
    · rintro ⟨p, hp, hpc⟩
      refine ⟨e.symm p, ?_, (hc (e.symm p)).mp (by rw [e.apply_symm_apply]; exact hpc)⟩
      have hpc' := (hc (e.symm p)).mp (by rw [e.apply_symm_apply]; exact hpc)
      have hp' : e (e.symm p) ∈ interfaceCompToggled U hn N (T.attach.image f) := by rw [e.apply_symm_apply]; exact hp
      simpa only [interfaceCompToggled, Finset.mem_symmDiff, hr (e.symm p) hpc', hb (e.symm p)] using hp'
  · rfl
  · rfl

end
end TiltedIsing.Impl.Interface
