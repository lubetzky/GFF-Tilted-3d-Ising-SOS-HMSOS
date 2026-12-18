-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedPositivePrimitive
public import TiltedIsing.Impl.Interface.InterfaceContactToggleLocality

/-! # The contact faces of the auxiliary and physical presentations agree

§3.3.7 [`sec:interface-perturbed-positive-completion`] ("the perturbation in this definition is evaluated on the
cylinder of the matching itself") against the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]; Proposition 4.15 [`prop:interface-perturbed-positive-completion`] (the physical contact
plaquettes of an actual periodic configuration). For `M ∈ M_Γ` with `s` the label of its sector,
the finite set `interfacePerturbedContactFaces U s σ` of the orbits of the disagreeing bonds of `σ`
under `Γ_M` coincides with `interfacePhysicalContactFaces U hn M hM σ` for every periodic surface
`σ`: both are the set of plaquettes `p` such that some (equivalently, every) bond representing `p`
is a disagreeing bond of `σ`. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

private def quotEq {G H : AddSubgroup Cube} (h : G = H) : Cube ⧸ G ≃ Cube ⧸ H := by rw [← h]

private theorem quotEq_mk {G H : AddSubgroup Cube} (h : G = H) (c : Cube) :
    quotEq h (QuotientAddGroup.mk c) = QuotientAddGroup.mk c := by
  subst H
  rfl

variable {n Θ₁ Θ₂ : ℕ+} {C₀ : ℕ} (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ))
  (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)

/-- The physical contact plaquette of a bond is the transport, along the contact-family identification
of the plaquettes of the sector of `M`, of the orbit of the bond in the cylinder `ℤ³/Γ_M`. -/
theorem interfaceBondPlaquette_eq_auxiliary (b : Bond) :
    interfaceBondPlaquette U hn M hM b =
      (U.auxiliaryPlaquetteEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))).symm
        (interfaceCylinderPlaquetteProjection
          (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))) b) := by
  let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)
  have hp : (U.sectorEquiv s).periodLattice =
      quotientPhysicalPeriods (tiltedTorusQuotientCarrier n Θ₁ Θ₂) := by
    simpa [s] using interfacePhysicalSector_periodLattice hn M hM
  change (U.auxiliaryPlaquetteEquiv s).symm (b.2, quotEq hp.symm (QuotientAddGroup.mk b.1)) = _
  rw [quotEq_mk]
  rfl

/-- **Face identification** (§3.3.7 [`sec:interface-perturbed-positive-completion`] against the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]). For a
physical-sector matching `M ∈ M_Γ` and any periodic surface `σ`, the contact faces of `σ` evaluated
on the cylinder of the matching itself (`interfacePerturbedContactFaces`, in the world of the label
of the sector of `M`) are the physical contact faces `interfacePhysicalContactFaces`. -/
theorem interfacePerturbedContactFaces_eq_physical (σ : PeriodicTorusSurface n Θ₁ Θ₂) :
    interfacePerturbedContactFaces U
        (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) σ.1 =
      interfacePhysicalContactFaces U hn M hM σ := by
  have hset : @Eq (Set (U.family.Plaquette (interfacePhysicalContactWorld U hn M)))
      ((U.auxiliaryPlaquetteEquiv
        (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))).symm ''
        auxiliaryInterfacePlaquettes
          (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))) σ.1)
      (↑(interfacePhysicalContactFaces U hn M hM σ)) := by
    ext p
    obtain ⟨β, rfl⟩ := interfaceBondPlaquette_surjective U hn M hM p
    rw [Finset.mem_coe, interfaceBondPlaquette_mem_contactFaces]
    constructor
    · rintro ⟨q, ⟨b, hb, rfl⟩, hq⟩
      have hb' : interfaceBondPlaquette U hn M hM b =
          interfaceBondPlaquette U hn M hM β := by
        rw [interfaceBondPlaquette_eq_auxiliary U hn M hM b]
        exact hq
      have := (interfaceBondPlaquette_mem_contactFaces U hn M hM σ b).mpr hb
      rw [hb', interfaceBondPlaquette_mem_contactFaces] at this
      exact this
    · intro hβ
      exact ⟨_, ⟨β, hβ, rfl⟩, (interfaceBondPlaquette_eq_auxiliary U hn M hM β).symm⟩
  have hfin : (auxiliaryInterfacePlaquettes
      (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))) σ.1).Finite := by
    have h1 := (Finset.finite_toSet (interfacePhysicalContactFaces U hn M hM σ))
    rw [← hset] at h1
    exact h1.of_finite_image
      ((U.auxiliaryPlaquetteEquiv (U.sectorEquiv.symm
        (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))).symm.injective.injOn)
  apply Finset.coe_injective
  rw [coe_interfacePerturbedContactFaces U _ σ.1 hfin]
  exact hset

end
end TiltedIsing.Impl.Interface
end

/-!
## Face identification (§3.3.7 [`sec:interface-perturbed-positive-completion`] against the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]; Proposition 4.15 [`prop:interface-perturbed-positive-completion`])

```lean
theorem interfacePerturbedContactFaces_eq_physical {n Θ₁ Θ₂ : ℕ+} {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (σ : PeriodicTorusSurface n Θ₁ Θ₂) :
    interfacePerturbedContactFaces U
        (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) σ.1 =
      interfacePhysicalContactFaces U hn M hM σ
```

* Quantifier order: positive integers `n Θ₁ Θ₂`, an admissible perturbation family `U` (any `C₀`), the
  local-embedding regime `3 ≤ n`, a matching `M` of the physical sector (`gammaCompatible`), then any
  periodic surface `σ`. No constants, no premise beyond the typing of the objects.
* The perturbed faces are evaluated in the world of the label of the sector of `M`; the physical faces
  in `interfacePhysicalContactWorld`, which is by definition the same world.
* Proof: both sets of plaquettes are the plaquettes represented by disagreeing bonds of `σ`
  (`interfaceBondPlaquette_mem_contactFaces` for the physical side,
  `interfaceBondPlaquette_eq_auxiliary` for the comparison of the two plaquette identifications,
  which differ by the cast `quotientEqEquiv` of the equal period subgroups
  `interfacePhysicalSector_periodLattice`), and finiteness of the cylinder side follows from the
  physical finite-area bound through the injective plaquette equivalence
  (`coe_interfacePerturbedContactFaces`).
-/
