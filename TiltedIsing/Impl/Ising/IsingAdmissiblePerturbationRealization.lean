-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationRealizationCluster
public import TiltedIsing.Impl.Ising.JointCutoffWeightError

import Mathlib.Tactic

/-!
# Realization of the infinite-height contour correction by the contact functional

`prop:ising-admissible-perturbation` (Proposition 6.24 [`prop:ising-admissible-perturbation`]) asserts that the
infinite-height closed-contour correction `U_{t,Γ}` is the contact functional
(`eq:ising-U-clusters` is `eq:interface-contact-functional`). On the physical sector of every
`Γ`-compatible matching the contact functional of `isingEffectiveInterfacePerturbation` at the
contact faces of a rooted bubble-free interface equals `physicalRootClusterPotential`, the
cluster potential of the reference matching: first on the sector of the matching itself
(`isingContactFunctional_faces_eq_clusterPotential`), then across matchings by the
same-cylinder identification.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.RGExternalDraft

noncomputable section

private theorem mpr_refl_mk {L L₀ : AddSubgroup Cube} (hp : L = L₀)
    (h : (Cube ⧸ L₀ ≃ Cube ⧸ L) = (Cube ⧸ L₀ ≃ Cube ⧸ L₀)) (c : Cube) :
    (h.mpr (Equiv.refl _) : Cube ⧸ L₀ ≃ Cube ⧸ L) (QuotientAddGroup.mk c) =
      QuotientAddGroup.mk c := by
  subst hp
  rfl

/-- For the Ising family, the physical-to-cylinder plaquette equivalence acts as the identity on
classes of cubes. -/
theorem isingPhysicalPlaquetteEquiv_mk (hP : RootedPolymerConvergenceInput) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (c : Cube) (i : Fin 3) :
    interfacePhysicalPlaquetteEquiv (isingEffectiveInterfacePerturbation hP) hn M hM
        (QuotientAddGroup.mk c, i) =
      ((i, QuotientAddGroup.mk c) :
        InterfaceCylinderPlaquette (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) := by
  unfold interfacePhysicalPlaquetteEquiv
  dsimp only
  refine Prod.ext rfl ?_
  exact mpr_refl_mk (interfacePhysicalSector_periodLattice hn M hM) _ c

/-- The physical contact faces of an actual periodic surface are the cylinder plaquettes `(i, [c])`
of the disagreement bonds `(c, i)` of one period cell. -/
theorem isingPhysicalContactFaces_mem (hP : RootedPolymerConvergenceInput) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (σ : PeriodicTorusSurface n Θ₁ Θ₂)
    (p : (isingEffectiveInterfacePerturbation hP).family.Plaquette
      (interfacePhysicalContactWorld (isingEffectiveInterfacePerturbation hP) hn M)) :
    p ∈ interfacePhysicalContactFaces (isingEffectiveInterfacePerturbation hP) hn M hM σ ↔
      ∃ b ∈ interfaceCellBonds n σ.1, p =
        ((b.2, QuotientAddGroup.mk b.1) :
          InterfaceCylinderPlaquette (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) := by
  have hcell := interfaceQuotientFaces_eq_cell_image n Θ₁ Θ₂ σ.property.choose σ.1
    σ.property.choose_spec
  rw [← Finset.mem_coe, coe_interfacePhysicalContactFaces, hcell]
  constructor
  · rintro ⟨q, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, hb, isingPhysicalPlaquetteEquiv_mk hP hn M hM b.1 b.2⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, ⟨b, hb, rfl⟩, isingPhysicalPlaquetteEquiv_mk hP hn M hM b.1 b.2⟩

private theorem interfaceCylinderPeriodEquiv_mk' {L L' : AddSubgroup Cube} (h : L = L')
    (c : Cube) :
    interfaceCylinderPeriodEquiv h (QuotientAddGroup.mk c) = QuotientAddGroup.mk c := by
  subst h
  rfl

/-- The contact faces of the physical sector, as the image of the matching-sector root support
under the identification of the cylinder plaquettes. -/
theorem isingPhysicalContactFaces_eq_map (hP : RootedPolymerConvergenceInput) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    (interfacePhysicalContactFaces (isingEffectiveInterfacePerturbation hP) hn M hM
        I.1.periodicSurface :
      Finset (InterfaceCylinderPlaquette (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))) =
      (physicalMatchingRootSupport M hM I).map
        (isingEffectiveContourSectorPlaquetteEquiv
          (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)).toEmbedding := by
  ext p
  refine (isingPhysicalContactFaces_mem hP hn M hM I.1.periodicSurface p).trans ?_
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine Finset.mem_map.mpr ⟨physicalMatchingPlaquetteEquiv M hM (QuotientAddGroup.mk b.1, b.2),
      Finset.mem_map.mpr ⟨(QuotientAddGroup.mk b.1, b.2),
        (physicalInterfaceRootSupport_mem n Θ₁ Θ₂ I _).mpr ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
    rw [physicalMatchingPlaquetteEquiv_mk]
    rfl
  · intro hp
    obtain ⟨r', hr', hrp⟩ := Finset.mem_map.mp hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hr'
    obtain ⟨b, hb, rfl⟩ := (physicalInterfaceRootSupport_mem n Θ₁ Θ₂ I r).mp hr
    refine ⟨b, hb, ?_⟩
    rw [← hrp]
    show isingEffectiveContourSectorPlaquetteEquiv (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)
      (physicalMatchingPlaquetteEquiv M hM (QuotientAddGroup.mk b.1, b.2)) = _
    rw [physicalMatchingPlaquetteEquiv_mk]
    rfl

/-- On the physical sector of a `Γ`-compatible matching `M`, the contact functional at the contact
faces of a rooted interface is the cluster potential of the contour gas of `M` at its root support. -/
theorem isingContactFunctional_faces_eq_clusterPotential (hP : RootedPolymerConvergenceInput)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (β : ℝ) :
    (interfaceContactFunctional (isingEffectiveInterfacePerturbation hP).family β
        (interfacePhysicalContactWorld (isingEffectiveInterfacePerturbation hP) hn M)).U
      (interfacePhysicalContactFaces (isingEffectiveInterfacePerturbation hP) hn M hM
        I.1.periodicSurface) =
      clusterPotential (matchingSectorUrsellTupleTerm β) matchingSectorUrsellTupleTouches
        (physicalMatchingRootSupport M hM I) := by
  have h := isingEffectiveContactFunctional_eq_clusterPotential β
    (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M) (physicalMatchingRootSupport M hM I)
  exact (congrArg
    (interfaceContactFunctional isingEffectiveInterfaceContactFamily β
      (some (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))).U
    (isingPhysicalContactFaces_eq_map hP hn M hM I)).trans h

/-- Two `Γ`-compatible matchings present the same physical cylinder, and the contact faces of a
rooted interface correspond under the canonical identification of the two presentations. -/
theorem isingPhysicalContactFaces_sameCylinder (hP : RootedPolymerConvergenceInput)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M M' : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (hM' : M' ∈ gammaCompatible n Θ₁ Θ₂)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂)
    (h : ((isingEffectiveInterfacePerturbation hP).sectorEquiv
        (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)).periodLattice =
      ((isingEffectiveInterfacePerturbation hP).sectorEquiv
        (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M')).periodLattice) :
    (interfacePhysicalContactFaces (isingEffectiveInterfacePerturbation hP) hn M hM
        I.1.periodicSurface).map
      (interfaceSameCylinderPlaquetteEquiv (isingEffectiveInterfacePerturbation hP).family
        (isingEffectiveInterfacePerturbation hP).sectorEquiv
        (isingEffectiveInterfacePerturbation hP).auxiliaryPlaquetteEquiv
        (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M) (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M')
        h).toEmbedding =
      interfacePhysicalContactFaces (isingEffectiveInterfacePerturbation hP) hn M' hM'
        I.1.periodicSurface := by
  have hΨ : ∀ (c : Cube) (i : Fin 3),
      interfaceSameCylinderPlaquetteEquiv (isingEffectiveInterfacePerturbation hP).family
        (isingEffectiveInterfacePerturbation hP).sectorEquiv
        (isingEffectiveInterfacePerturbation hP).auxiliaryPlaquetteEquiv
        (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M) (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M') h
        (i, QuotientAddGroup.mk c) = (i, QuotientAddGroup.mk c) := by
    intro c i
    show (i, interfaceCylinderPeriodEquiv h (QuotientAddGroup.mk c)) = _
    rw [interfaceCylinderPeriodEquiv_mk']
    rfl
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨b, hb, rfl⟩ := (isingPhysicalContactFaces_mem hP hn M hM I.1.periodicSurface q).mp hq
    exact (isingPhysicalContactFaces_mem hP hn M' hM' I.1.periodicSurface _).mpr
      ⟨b, hb, hΨ b.1 b.2⟩
  · intro hp
    obtain ⟨b, hb, rfl⟩ := (isingPhysicalContactFaces_mem hP hn M' hM' I.1.periodicSurface p).mp hp
    exact Finset.mem_map.mpr ⟨(b.2, QuotientAddGroup.mk b.1),
      (isingPhysicalContactFaces_mem hP hn M hM I.1.periodicSurface _).mpr ⟨b, hb, rfl⟩,
      hΨ b.1 b.2⟩

/-- **Statement (`prop:ising-admissible-perturbation`, first sentence, identification of the
contact functional with the infinite-height closed-contour correction; Proposition 6.24 [`prop:ising-admissible-perturbation`]; the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]).**

```lean
theorem isingContactRealization_at (hP: RootedPolymerConvergenceInput) {n Θ₁ Θ₂ : ℕ+}
 (hn: 3 ≤ (n: ℕ)) (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
 (I: PhysicalInterfaceRoot n Θ₁ Θ₂) (β : ℝ):
 (interfaceContactFunctional (isingEffectiveInterfacePerturbation hP).family β
 (interfacePhysicalContactWorld (isingEffectiveInterfacePerturbation hP) hn φ)).U
 (interfacePhysicalContactFaces (isingEffectiveInterfacePerturbation hP) hn φ hφ
 I.1.periodicSurface) = physicalRootClusterPotential β I
```
The left-hand side is the contact functional of the admissible perturbation
`isingEffectiveInterfacePerturbation hP` on the physical sector of an arbitrary `Γ`-compatible
matching `φ`, evaluated at the contact faces of a rooted bubble-free interface; the right-hand side
is the infinite-height closed-contour correction of the source (`eq:ising-U-clusters` on the
reference `Γ`-compatible matching). The identity holds for every `β`, with no summability
assumption: it is the termwise identification of ordered-cluster labels with ordered Ursell tuples
(`isingEffectiveContactFunctional_eq_clusterPotential`) together with the same-cylinder
identification of two presentations of one quotient (`InterfacePerturbation.sameCylinder`). The
premise `hP` enters only through the perturbation `isingEffectiveInterfacePerturbation hP`. -/
theorem isingContactRealization_at (hP : RootedPolymerConvergenceInput) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) (β : ℝ) :
    (interfaceContactFunctional (isingEffectiveInterfacePerturbation hP).family β
        (interfacePhysicalContactWorld (isingEffectiveInterfacePerturbation hP) hn φ)).U
      (interfacePhysicalContactFaces (isingEffectiveInterfacePerturbation hP) hn φ hφ
        I.1.periodicSurface) = physicalRootClusterPotential β I := by
  have hM₀ := physicalRootGammaMatching_mem n Θ₁ Θ₂
  have h0 := isingContactFunctional_faces_eq_clusterPotential hP hn
    (physicalRootGammaMatching n Θ₁ Θ₂) hM₀ I β
  have hlat : ((isingEffectiveInterfacePerturbation hP).sectorEquiv
        (interfaceMatchingSectorOf n Θ₁ Θ₂ hn φ)).periodLattice =
      ((isingEffectiveInterfacePerturbation hP).sectorEquiv
        (interfaceMatchingSectorOf n Θ₁ Θ₂ hn (physicalRootGammaMatching n Θ₁ Θ₂))).periodLattice :=
    (interfacePhysicalSector_periodLattice hn φ hφ).trans
      (interfacePhysicalSector_periodLattice hn _ hM₀).symm
  have hsame := interfaceContactEnergy_sameCylinder (isingEffectiveInterfacePerturbation hP) β
    (interfaceMatchingSectorOf n Θ₁ Θ₂ hn φ)
    (interfaceMatchingSectorOf n Θ₁ Θ₂ hn (physicalRootGammaMatching n Θ₁ Θ₂)) hlat
    (interfacePhysicalContactFaces (isingEffectiveInterfacePerturbation hP) hn φ hφ
      I.1.periodicSurface)
  rw [isingPhysicalContactFaces_sameCylinder hP hn φ (physicalRootGammaMatching n Θ₁ Θ₂) hφ hM₀ I
    hlat] at hsame
  exact hsame.symm.trans h0

/-- **Statement (`prop:ising-admissible-perturbation`, realization clause).**

```lean
theorem isingContactRealization (hP : RootedPolymerConvergenceInput) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
      (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
      (I : PhysicalInterfaceRoot n Θ₁ Θ₂),
        (interfaceContactFunctional (isingEffectiveInterfacePerturbation hP).family β
            (interfacePhysicalContactWorld (isingEffectiveInterfacePerturbation hP) hn φ)).U
          (interfacePhysicalContactFaces (isingEffectiveInterfacePerturbation hP) hn φ hφ
            I.1.periodicSurface) = physicalRootClusterPotential β I
```
This is `Transfer.IsingContactRealization (isingEffectiveInterfacePerturbation hP)` written out
(with `β₀ = 0`): the unconditional-in-`β` identification of the contact functional with the
infinite-height closed-contour correction. -/
theorem isingContactRealization (hP : RootedPolymerConvergenceInput) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
      (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
      (I : PhysicalInterfaceRoot n Θ₁ Θ₂),
        (interfaceContactFunctional (isingEffectiveInterfacePerturbation hP).family β
            (interfacePhysicalContactWorld (isingEffectiveInterfacePerturbation hP) hn φ)).U
          (interfacePhysicalContactFaces (isingEffectiveInterfacePerturbation hP) hn φ hφ
            I.1.periodicSurface) = physicalRootClusterPotential β I :=
  ⟨0, fun β _ n Θ₁ Θ₂ hn φ hφ I => isingContactRealization_at hP hn φ hφ I β⟩

end
end TiltedIsing.Impl.Ising

end
