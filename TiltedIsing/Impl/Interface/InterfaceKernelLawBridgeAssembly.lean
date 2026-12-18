-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgePlanarSupport
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionKernel

/-! # Physical observation of the restricted history law

The restricted weights and complete groups are those of §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`];
the site-relative observation is the carrier used at §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].
This is a preparation for the kernel-law assembly, not the asserted
independence of the period or a construction of the intrinsic planar kernel.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open MeasureTheory TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The actual finite-volume restricted group law, observed at the sites of `A`. -/
def interfaceKernelLawRestrictedSites {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ))
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M.1) → Prop)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (W : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (visible : Finset (InterfaceFaceOf n Θ₁ Θ₂) → Prop)
    (hf : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M)
      U β hn M.1 M.2 keep W ≠ ⊤) (A : Finset (ℤ × ℤ)) :
    PMF (A → InterfaceJointLimitSurface) :=
  (interfacePerturbedRestrictedKernelOfFiniteSum U β hn M.1 M.2 keep enl W visible hf).map
    (fun groups => interfaceKernelLawPhysicalSites enl groups A)

/-- If the actual restricted group law is supported on planar groups meeting
`A`, its site-relative observation has the support required by the consumer. -/
theorem interfaceKernelLawRestrictedSites_planar_of_ae {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ))
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M.1) → Prop)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (W : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (visible : Finset (InterfaceFaceOf n Θ₁ Θ₂) → Prop)
    (hf : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M)
      U β hn M.1 M.2 keep W ≠ ⊤) (A : Finset (ℤ × ℤ))
    (hm : Measurable (fun groups => interfaceKernelLawPhysicalSites enl groups A))
    (h : ∀ᵐ groups ∂(interfacePerturbedRestrictedKernelOfFiniteSum
      U β hn M.1 M.2 keep enl W visible hf).toMeasure, ∀ x : A,
      ∀ G ∈ groups.filter (fun G => InterfaceGroupMeets enl G x.1),
        PlanarAt (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl G) x.1) :
    ∀ᵐ s ∂(interfaceKernelLawRestrictedSites U β hn M keep enl W visible hf A).toMeasure,
      ∀ x : A, (s x).isSome := by
  rw [interfaceKernelLawRestrictedSites, ← PMF.toMeasure_map _ _ hm]
  exact interfaceKernelLawPhysicalSites_map_planar_of_ae enl A _ hm h

/-- Support-level form of planar observation: no measurability of the map from
physical group collections is needed. -/
theorem interfaceKernelLawRestrictedSites_planar_of_support {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ))
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M.1) → Prop)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (W : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (visible : Finset (InterfaceFaceOf n Θ₁ Θ₂) → Prop)
    (hf : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M)
      U β hn M.1 M.2 keep W ≠ ⊤) (A : Finset (ℤ × ℤ))
    (h : ∀ groups ∈ (interfacePerturbedRestrictedKernelOfFiniteSum
      U β hn M.1 M.2 keep enl W visible hf).support, ∀ x : A,
      ∀ G ∈ groups.filter (fun G => InterfaceGroupMeets enl G x.1),
        PlanarAt (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl G) x.1) :
    ∀ᵐ s ∂(interfaceKernelLawRestrictedSites U β hn M keep enl W visible hf A).toMeasure,
      ∀ x : A, (s x).isSome := by
  rw [ae_iff]
  apply (PMF.toMeasure_apply_eq_zero_iff
    (interfaceKernelLawRestrictedSites U β hn M keep enl W visible hf A)
    (Set.to_countable _).measurableSet).2
  rw [Set.disjoint_left]
  intro s hs hbad
  change s ∈ ((interfacePerturbedRestrictedKernelOfFiniteSum
    U β hn M.1 M.2 keep enl W visible hf).map
      (fun groups => interfaceKernelLawPhysicalSites enl groups A)).support at hs
  obtain ⟨groups, hg, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  apply hbad
  intro x
  rw [interfaceKernelLawPhysicalSites_eq_relative_of_planar enl groups A (h groups hg)]
  exact interfaceKernelLawRelativeSiteObservation_planar A groups _ _ x

end
end TiltedIsing.Impl.Interface
