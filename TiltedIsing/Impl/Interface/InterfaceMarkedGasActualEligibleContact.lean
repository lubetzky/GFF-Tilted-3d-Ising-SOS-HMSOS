-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualContact

/-! # Contact data for labels and components eligible on an actual pattern -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.Sos
open scoped Classical symmDiff
noncomputable section

/-- The full reference carrier transports for every label eligible on the actual pattern. -/
theorem interfaceMarkedGas_eligibleReferenceCarrier_image
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
    (x : InterfaceContactLabelOf U hn M)
    (hx : interfaceMarkFaces U hn M x ⊆ (interfaceMarkedGasData U hn M β t).pattern g)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    (interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).image
      (interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
        (interfaceInputPhysicalSector U hn M.1) (interfaceInputPhysicalSector U hn N.1)
        (interfaceInputPhysicalSector_period_eq U hn M.1 N.1 M.2 N.2)) =
    interfaceInputReferenceCarrier (φ := interfaceReferenceSurface N) U hn N.1 N.2
      (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x) := by
  let P := (interfaceMarkedGasData U hn M β t).pattern g
  have hM : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro q hq
    have h := interfaceMarkedGas_pattern_subset_patch U hn M β t g hq
    rwa [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe] at h
  have hN : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface N).1 := by
    intro q hq
    have h := hpatch hq
    rwa [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe] at h
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact interfaceMarkedGas_actualReferenceCarrier_mem_commonPatch U hn M N x P hx hN q hq
  · let e : U.family.Plaquette (interfacePhysicalContactWorld U hn M.1) ≃
        U.family.Plaquette (interfacePhysicalContactWorld U hn N.1) :=
      interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
        (interfaceInputPhysicalSector U hn M.1) (interfaceInputPhysicalSector U hn N.1)
        (interfaceInputPhysicalSector_period_eq U hn M.1 N.1 M.2 N.2)
    change _ ≤ ((interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).image e).card
    exact le_trans (le_of_eq (interfaceMarkedGas_actualReferenceCarrier_card_commonPatch U hn M N x P hx
      (interfaceMarkedGas_actualMarkFaces_subset_commonPatch U hn M N x P hx hN) hM hN).symm)
      (le_of_eq (Finset.card_image_of_injective _ e.injective).symm)

/-- Component change sets transport even when the component is not in a configuration. -/
theorem interfaceMarkedGas_localComponent_contactChange_image
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (B : InterfaceGasComp M)
    (hpatch : interfaceWitnessEnlargement U β M B.1 ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    (interfaceCompChange U hn M B).image
      (interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
        (interfaceInputPhysicalSector U hn M.1) (interfaceInputPhysicalSector U hn N.1)
        (interfaceInputPhysicalSector_period_eq U hn M.1 N.1 M.2 N.2)) =
      interfaceCompChange U hn N (interfaceMarkedGas_localComponentTransport U hn M N β t B hpatch) := by
  let g : (interfaceMarkedGasData U hn M β t).Config := Finsupp.single (Sum.inl B) 1
  have hB : Sum.inl B ∈ g.support := by
    change (Sum.inl B : (interfaceMarkedGasData U hn M β t).Obj) ∈
      (Finsupp.single (Sum.inl B : (interfaceMarkedGasData U hn M β t).Obj) (1 : ℕ)).support
    exact Finsupp.mem_support_iff.mpr (by rw [Finsupp.single_eq_same]; decide)
  have hg : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N) := by
    simpa only [g, interfaceMarkedGas_singleComponent_pattern] using hpatch
  exact interfaceMarkedGas_actualComponent_contactChange_image U hn M N β t g B hB hg

/-- Contact indicators agree for every eligible label and selected eligible components. -/
theorem interfaceMarkedGas_eligibleContact_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
    (x : InterfaceContactLabelOf U hn M)
    (hx : interfaceMarkFaces U hn M x ⊆ (interfaceMarkedGasData U hn M β t).pattern g)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (T : Finset (InterfaceGasComp M)) (hT : ∀ B ∈ T,
      interfaceWitnessEnlargement U β M B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g) :
    let f : ↥T → InterfaceGasComp N := fun B =>
      interfaceMarkedGas_localComponentTransport U hn M N β t B.1 (Set.Subset.trans (hT B.1 B.2) hpatch)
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
    interfaceMarkedGas_localComponentTransport U hn M N β t B.1 (Set.Subset.trans (hT B.1 B.2) hpatch)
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
    have h := interfaceMarkedGas_eligibleReferenceCarrier_image U hn M N β t g x hx hpatch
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
      have hi := interfaceMarkedGas_localComponent_contactChange_image U hn M N β t B.1 (Set.Subset.trans (hT B.1 B.2) hpatch)
      change (interfaceCompChange U hn M B.1).image e = _ at hi
      rw [← hi] at hC
      obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hC
      exact ⟨B.1, B.2, e.injective he ▸ hq⟩
    · rintro ⟨B, hBT, hB⟩
      refine ⟨f ⟨B, hBT⟩, ⟨⟨B, hBT⟩, rfl⟩, ?_⟩
      have hi := interfaceMarkedGas_localComponent_contactChange_image U hn M N β t B (Set.Subset.trans (hT B hBT) hpatch)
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

/-- The Möbius weight of an eligible mark is preserved by component transport. -/
theorem interfaceMarkedGas_eligibleMobius_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (β t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
    (x : InterfaceContactLabelOf U hn M)
    (hx : interfaceMarkFaces U hn M x ⊆ (interfaceMarkedGasData U hn M β t).pattern g)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (V : Finset (InterfaceGasComp M)) (hV : ∀ B ∈ V,
      interfaceWitnessEnlargement U β M B.1 ⊆ (interfaceMarkedGasData U hn M β t).pattern g) :
    let f : ↥V → InterfaceGasComp N := fun B =>
      interfaceMarkedGas_localComponentTransport U hn M N β t B.1 (Set.Subset.trans (hV B.1 B.2) hpatch)
    interfaceCompMobius U hn M x V =
      interfaceCompMobius U hn N
        (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x)
        (V.attach.image f) := by
  dsimp only
  by_cases hv : V.Nonempty
  · obtain ⟨B₀, hB₀⟩ := hv
    let f : InterfaceGasComp M → InterfaceGasComp N := fun B =>
      if h : B ∈ V then interfaceMarkedGas_localComponentTransport U hn M N β t B (Set.Subset.trans (hV B h) hpatch)
      else interfaceMarkedGas_localComponentTransport U hn M N β t B₀ (Set.Subset.trans (hV B₀ hB₀) hpatch)
    have hf (B : InterfaceGasComp M) (hB : B ∈ V) : f B =
        interfaceMarkedGas_localComponentTransport U hn M N β t B (Set.Subset.trans (hV B hB) hpatch) := by
      simp [f, hB]
    have hinj : Set.InjOn f ↑V := by
      intro B hB C hC he
      rw [hf B hB, hf C hC] at he
      exact interfaceMarkedGas_localComponentTransport_injective U hn M N β t B C
        (Set.Subset.trans (hV B hB) hpatch) (Set.Subset.trans (hV C hC) hpatch) he
    have himage : V.attach.image (fun B => interfaceMarkedGas_localComponentTransport U hn M N β t B.1 (Set.Subset.trans (hV B.1 B.2) hpatch)) = V.image f := by
      ext C
      simp only [Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨B, rfl⟩
        exact ⟨B.1, B.2, hf B.1 B.2⟩
      · rintro ⟨B, hB, rfl⟩
        exact ⟨⟨B, hB⟩, (hf B hB).symm⟩
    rw [himage]
    unfold interfaceCompMobius interfacePerturbedMobiusCoefficient
    rw [Finset.powerset_image, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro T hT
      have hsub : T ⊆ V := Finset.mem_powerset.mp hT
      have ht (B) (hB : B ∈ T) : interfaceWitnessEnlargement U β M B.1 ⊆
          (interfaceMarkedGasData U hn M β t).pattern g := hV B (hsub hB)
      have hTi : T.attach.image (fun B => interfaceMarkedGas_localComponentTransport U hn M N β t B.1 (Set.Subset.trans (ht B.1 B.2) hpatch)) = T.image f := by
        ext C
        simp only [Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨B, rfl⟩
          exact ⟨B.1, B.2, hf B.1 (hsub B.2)⟩
        · rintro ⟨B, hB, rfl⟩
          exact ⟨⟨B, hB⟩, (hf B (hsub hB)).symm⟩
      have hc := interfaceMarkedGas_eligibleContact_transport U hn M N β t g x hx hpatch T ht
      dsimp only at hc
      rw [hTi] at hc
      rw [Finset.card_image_of_injOn hinj, Finset.card_image_of_injOn (hinj.mono hsub), ← hc]
    · exact Finset.image_injOn_powerset_of_injOn hinj
  · have hVempty : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hv
    subst V
    have hc := interfaceMarkedGas_eligibleContact_transport U hn M N β t g x hx hpatch ∅ (by simp)
    simpa [interfaceCompMobius, interfacePerturbedMobiusCoefficient] using hc

end
end TiltedIsing.Impl.Interface
