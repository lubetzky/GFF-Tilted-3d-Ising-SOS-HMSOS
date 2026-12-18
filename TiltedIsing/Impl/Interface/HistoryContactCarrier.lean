-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ContactVariation
public import TiltedIsing.Impl.Interface.HistorySymmetricDifference
public import TiltedIsing.Impl.Lozenge.CanonicalExtension

/-! # Physical histories in a contact sector

The contact estimate at eq. (3.31) [`eq:contact-variation-history`] uses the physical unoriented
plaquettes, whereas histories retain occupied-side labels. The maps below
identify the physical quotient with the actual cylinder of any matching in
the physical sector (Definition 3.27 [`def:interface-perturbation`]; §4.1.1 [`sec:canonical-extension`]). No arbitrary face
relabeling is assumed.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical symmDiff

variable {n Θ₁ Θ₂ : ℕ+}

/-- The physical sector's auxiliary cylinder has exactly the physical period
subgroup. Compatibility is the definition of the physical sector, rather
than an additional geometric bound on a history. -/
theorem interfacePhysicalSector_periodLattice (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M).periodLattice =
      quotientPhysicalPeriods (tiltedTorusQuotientCarrier n Θ₁ Θ₂) := by
  rw [interface_quotientPhysicalPeriods]
  change matchingPeriodLattice (physicalMatchingEquiv n Θ₁ Θ₂ M) =
    physicalLattice n Θ₁ Θ₂
  ext c
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨p, hp⟩ := t.property
    have ht : t = ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩ := Subtype.ext hp.symm
    rw [ht, hM p]
    exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩, hM p⟩

/-- The label-family world corresponding to an actual physical-sector
matching, Definition 3.27 [`def:interface-perturbation`]. -/
def interfacePhysicalContactWorld {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂) : Option U.family.Sector :=
  some (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))

/-- The canonical equivalence from physical unoriented plaquette orbits to
the perturbation's plaquettes. It only changes product order and transports
the cube quotient along equality of the two actual period subgroups. -/
def interfacePhysicalPlaquetteEquiv {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    (PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) ≃
      U.family.Plaquette (interfacePhysicalContactWorld U hn M) := by
  let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)
  have hp : (U.sectorEquiv s).periodLattice =
      quotientPhysicalPeriods (tiltedTorusQuotientCarrier n Θ₁ Θ₂) := by
    simpa [s] using interfacePhysicalSector_periodLattice hn M hM
  let e : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ≃
      Cube ⧸ (U.sectorEquiv s).periodLattice := by
    rw [hp]
  exact ((Equiv.prodCongr e (Equiv.refl (Fin 3))).trans
    (Equiv.prodComm _ _)).trans (U.auxiliaryPlaquetteEquiv s).symm

/-- Physical contact plaquettes of an actual periodic configuration, with
occupied-side labels forgotten, the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]. -/
def interfacePhysicalContactFaces {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (σ : PeriodicTorusSurface n Θ₁ Θ₂) :
    Finset (U.family.Plaquette (interfacePhysicalContactWorld U hn M)) :=
  ((interfaceQuotientFaces_finite_area n Θ₁ Θ₂ σ.property.choose σ.1
    σ.property.choose_spec).1.image
      (fun q => interfacePhysicalPlaquetteEquiv U hn M hM q.1)).toFinset

@[simp] theorem coe_interfacePhysicalContactFaces {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (σ : PeriodicTorusSurface n Θ₁ Θ₂) :
    (interfacePhysicalContactFaces U hn M hM σ : Set _) =
      (fun q => interfacePhysicalPlaquetteEquiv U hn M hM q.1) ''
        interfaceQuotientFaces n Θ₁ Θ₂ σ.1 := by
  simp [interfacePhysicalContactFaces]

/-- Forgetting occupied-side labels and passing to the contact carrier
cannot increase a symmetric difference. -/
theorem interfacePhysicalContactFaces_difference_card_le {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (σ τ : PeriodicTorusSurface n Θ₁ Θ₂) :
    (((interfacePhysicalContactFaces U hn M hM σ \
        interfacePhysicalContactFaces U hn M hM τ) ∪
      (interfacePhysicalContactFaces U hn M hM τ \
        interfacePhysicalContactFaces U hn M hM σ)).card) ≤
      (interfaceQuotientFaces n Θ₁ Θ₂ σ.1 ∆
        interfaceQuotientFaces n Θ₁ Θ₂ τ.1).ncard := by
  have hσ := (interfaceQuotientFaces_finite_area n Θ₁ Θ₂ σ.property.choose σ.1
    σ.property.choose_spec).1
  have hτ := (interfaceQuotientFaces_finite_area n Θ₁ Θ₂ τ.property.choose τ.1
    τ.property.choose_spec).1
  have hf := hσ.symmDiff hτ
  let f := fun q : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) =>
    interfacePhysicalPlaquetteEquiv U hn M hM q.1
  have hs := image_symmetricDifference_subset f
    (interfaceQuotientFaces n Θ₁ Θ₂ σ.1) (interfaceQuotientFaces n Θ₁ Θ₂ τ.1)
  have hc := (Set.ncard_le_ncard hs (hf.image f)).trans (Set.ncard_image_le hf)
  dsimp only [f] at hc
  simpa only [← coe_interfacePhysicalContactFaces, Set.symmDiff_def,
    ← Finset.coe_sdiff, ← Finset.coe_union, Set.ncard_coe_finset] using hc

end
end TiltedIsing.Impl.Interface
