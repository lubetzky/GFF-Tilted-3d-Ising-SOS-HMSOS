-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgePhysicalSites
public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeRelativeSites

/-! # Planar support of physical group observations

The joint-limit kernel records complete groups at each site (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).  This identifies the actual physical observation with the
finite planar record on the event that every observed group is planar.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open MeasureTheory TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- On the planar event the physical site record is the finite relative record. -/
theorem interfaceKernelLawPhysicalSites_eq_relative_of_planar
    {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (groups : Finset (InterfaceGroupOf M)) (A : Finset (ℤ × ℤ))
    (h : ∀ x : A, ∀ G ∈ groups.filter (fun G => InterfaceGroupMeets enl G x.1),
      PlanarAt (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl G) x.1) :
    interfaceKernelLawPhysicalSites enl groups A =
      interfaceKernelLawRelativeSiteObservation A groups (InterfaceGroupMeets enl)
        (interfaceGroupDatum enl) := by
  funext x
  have hx : ∀ G ∈ groups, InterfaceGroupMeets enl G x.1 →
      PlanarAt (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl G) x.1 := by
    intro G hG hm
    exact h x G (Finset.mem_filter.mpr ⟨hG, hm⟩)
  simp [interfaceKernelLawPhysicalSites, interfaceSurfaceDatum,
    interfaceKernelLawRelativeSiteObservation]
  exact hx

/-- A law of actual groups supported on the planar event has planar physical
site observations, as required by the joint-limit kernel consumer. -/
theorem interfaceKernelLawPhysicalSites_map_planar_of_ae
    {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (A : Finset (ℤ × ℤ)) (μ : Measure (Finset (InterfaceGroupOf M)))
    (hmeas : Measurable (fun groups => interfaceKernelLawPhysicalSites enl groups A))
    (h : ∀ᵐ groups ∂μ, ∀ x : A,
      ∀ G ∈ groups.filter (fun G => InterfaceGroupMeets enl G x.1),
        PlanarAt (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl G) x.1) :
    ∀ᵐ s ∂μ.map (fun groups => interfaceKernelLawPhysicalSites enl groups A),
      ∀ x : A, (s x).isSome := by
  apply (ae_map_iff hmeas.aemeasurable
    (Set.to_countable _).measurableSet).mpr
  filter_upwards [h] with groups hg x
  rw [interfaceKernelLawPhysicalSites_eq_relative_of_planar enl groups A hg]
  exact interfaceKernelLawRelativeSiteObservation_planar A groups _ _ x

end
end TiltedIsing.Impl.Interface
