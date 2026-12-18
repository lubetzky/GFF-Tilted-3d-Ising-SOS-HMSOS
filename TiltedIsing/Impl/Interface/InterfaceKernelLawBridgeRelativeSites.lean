-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalLimit

/-! # Site-relative observations of finite groups

The restricted law records complete groups meeting the window (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
The joint-limit coordinates record each group relative to the site (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
This module supplies the finite observation operation; constructing its inputs from
physical histories is a separate obligation.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open MeasureTheory TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- Record the groups meeting each site, using a site-dependent group record. -/
def interfaceKernelLawRelativeSiteObservation {G : Type*}
    (A : Finset (ℤ × ℤ)) (groups : Finset G)
    (meets : G → (ℤ × ℤ) → Prop) (record : G → (ℤ × ℤ) → InterfaceJointLimitGroup) :
    A → InterfaceJointSurface :=
  fun x => some ((groups.filter fun g => meets g x.1).image fun g => record g x.1)

/-- Each coordinate of a finite site-relative observation is planar. -/
theorem interfaceKernelLawRelativeSiteObservation_planar {G : Type*}
    (A : Finset (ℤ × ℤ)) (groups : Finset G)
    (meets : G → (ℤ × ℤ) → Prop) (record : G → (ℤ × ℤ) → InterfaceJointLimitGroup)
    (x : A) : (interfaceKernelLawRelativeSiteObservation A groups meets record x).isSome := by
  simp [interfaceKernelLawRelativeSiteObservation]

/-- Any law of finite group collections, observed through site-relative records,
charges only planar coordinates. -/
theorem interfaceKernelLawRelativeSiteObservation_map_planar {G : Type*} [Countable G]
    (A : Finset (ℤ × ℤ)) (μ : Measure (Finset G))
    (meets : G → (ℤ × ℤ) → Prop) (record : G → (ℤ × ℤ) → InterfaceJointLimitGroup) :
    ∀ᵐ s ∂μ.map (fun groups => interfaceKernelLawRelativeSiteObservation A groups meets record),
      ∀ x : A, (s x).isSome := by
  apply (ae_map_iff (measurable_of_countable _).aemeasurable
    (Set.to_countable _).measurableSet).mpr
  exact Filter.Eventually.of_forall (fun groups x =>
    interfaceKernelLawRelativeSiteObservation_planar A groups meets record x)

end
end TiltedIsing.Impl.Interface
