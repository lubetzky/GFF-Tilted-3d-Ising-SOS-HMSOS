-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ContactVariation

/-! # Reindexing the relative contact potential at its changed faces -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open scoped symmDiff

/-- The retained labels that can see a modification of the interface (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
The changed faces provide anchors, even when the reference surface is infinite. -/
def interfacePerturbedAnchoredLabels {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (w : Option F.Sector) (keep : F.Label w → Prop) (I ref : Set (F.Plaquette w)) :
    Set (F.Label w) :=
  {x | keep x ∧ ∃ p ∈ I ∆ ref, p ∈ F.carrier w x}

/-- The termwise relative contact potential uses the same sum on cylinders and on the plane.
On the plane it is the relative potential, even if the two absolute potentials diverge. -/
noncomputable def interfacePerturbedAnchoredPotential {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (β : ℝ) (w : Option F.Sector)
    (keep : F.Label w → Prop) (I ref : Set (F.Plaquette w)) : ℝ :=
  ∑' x : interfacePerturbedAnchoredLabels F w keep I ref,
    contactActivity F β w x.1 *
      (contactSetIndicator F w x.1 I - contactSetIndicator F w x.1 ref)

private theorem interfacePerturbed_contactSetIndicator_eq_of_no_anchor {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (w : Option F.Sector) (x : F.Label w)
    (I ref : Set (F.Plaquette w))
    (h : ¬ ∃ p ∈ I ∆ ref, p ∈ F.carrier w x) :
    contactSetIndicator F w x I = contactSetIndicator F w x ref := by
  classical
  have hc : (∃ p, p ∈ I ∧ p ∈ F.carrier w x) ↔
      ∃ p, p ∈ ref ∧ p ∈ F.carrier w x := by
    constructor
    · rintro ⟨p, hp, hx⟩
      refine ⟨p, ?_, hx⟩
      by_contra hp'
      exact h ⟨p, Set.mem_symmDiff.mpr (Or.inl ⟨hp, hp'⟩), hx⟩
    · rintro ⟨p, hp, hx⟩
      refine ⟨p, ?_, hx⟩
      by_contra hp'
      exact h ⟨p, Set.mem_symmDiff.mpr (Or.inr ⟨hp, hp'⟩), hx⟩
  simp only [contactSetIndicator, hc]

/-- On a cylinder, baseline subtraction cancels every label with no change anchor.
Absolute summability of each contact sum is given by the contact-norm estimate. -/
theorem interfacePerturbedAnchoredPotential_eq_sub {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) (hβ : U.threshold ≤ β)
    (w : Option U.family.Sector) (keep : U.family.Label w → Prop)
    (I ref : Finset (U.family.Plaquette w)) :
    interfacePerturbedAnchoredPotential U.family β w keep I ref =
      restrictedContactEnergy U.family β w keep I -
        restrictedContactEnergy U.family β w keep ref := by
  classical
  have hs (J K : Finset (U.family.Plaquette w)) :
      Summable (restrictedContactTerm U.family β w keep J) :=
    (interfaceContactVariation U.family U.normC U.normc U.threshold
      U.normC_pos U.normc_pos U.threshold_pos U.contactNorm β hβ w keep (fun _ => True)
      J K).2.2.2.2.2.1
  let term := fun x : U.family.Label w => contactActivity U.family β w x *
    (contactSetIndicator U.family w x I - contactSetIndicator U.family w x ref)
  unfold restrictedContactEnergy
  change (∑' x : interfacePerturbedAnchoredLabels U.family w keep I ref, term x.1) = _
  rw [tsum_subtype _ term, ← (hs I ref).tsum_sub (hs ref I)]
  apply tsum_congr
  intro x
  by_cases hk : keep x
  · by_cases htouch : ∃ p ∈ (I : Set _) ∆ (ref : Set _), p ∈ U.family.carrier w x
    · simp [interfacePerturbedAnchoredLabels, restrictedContactTerm, term, hk, htouch,
        contactSetIndicator, contactIndicator, mul_sub]
    · have he := interfacePerturbed_contactSetIndicator_eq_of_no_anchor U.family w x I ref htouch
      have he' : contactIndicator U.family w x I = contactIndicator U.family w x ref := by
        simpa only [contactSetIndicator, contactIndicator, Finset.mem_coe] using he
      simp [interfacePerturbedAnchoredLabels, restrictedContactTerm, term, hk, htouch, he']
  · simp [interfacePerturbedAnchoredLabels, restrictedContactTerm, term, hk]

/-- An anchored label bijection transports the relative contact weights if it preserves
coefficients, masses and the two contact predicates. It need only act on labels that meet an
actual changed face, so it also applies to the bulk lift (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfacePerturbedAnchoredPotential_eq_of_labelEquiv {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (β : ℝ) (w w' : Option F.Sector)
    (keep : F.Label w → Prop) (keep' : F.Label w' → Prop)
    (I ref : Set (F.Plaquette w)) (I' ref' : Set (F.Plaquette w'))
    (e : interfacePerturbedAnchoredLabels F w keep I ref ≃
      interfacePerturbedAnchoredLabels F w' keep' I' ref')
    (hmass : ∀ x, F.mass w x.1 = F.mass w' (e x).1)
    (hcoefficient : ∀ x, F.coefficient w x.1 = F.coefficient w' (e x).1)
    (hI : ∀ x, contactSetIndicator F w x.1 I = contactSetIndicator F w' (e x).1 I')
    (href : ∀ x, contactSetIndicator F w x.1 ref = contactSetIndicator F w' (e x).1 ref') :
    interfacePerturbedAnchoredPotential F β w keep I ref =
      interfacePerturbedAnchoredPotential F β w' keep' I' ref' := by
  unfold interfacePerturbedAnchoredPotential
  rw [← e.tsum_eq]
  exact tsum_congr fun x => by rw [contactActivity, contactActivity, hmass, hcoefficient, hI, href]

/-- On the plane the anchored sum is exactly the relative contact
potential of the two physical surfaces. Cancellation of unanchored
labels is termwise, including for an infinite reference. -/
theorem interfacePerturbedAnchoredPotential_eq_planeDifference {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (β : ℝ) (keep : F.Label none → Prop)
    (I ref : Set (F.Plaquette none)) :
    interfacePerturbedAnchoredPotential F β none keep I ref =
      restrictedPlaneContactDifferenceEnergy F β keep I ref := by
  classical
  let term := fun x : F.Label none => contactActivity F β none x *
    (contactSetIndicator F none x I - contactSetIndicator F none x ref)
  unfold restrictedPlaneContactDifferenceEnergy
  change (∑' x : interfacePerturbedAnchoredLabels F none keep I ref, term x.1) = _
  rw [tsum_subtype _ term]
  apply tsum_congr
  intro x
  by_cases hk : keep x
  · by_cases ht : ∃ p ∈ I ∆ ref, p ∈ F.carrier none x
    · simp [interfacePerturbedAnchoredLabels, restrictedPlaneContactDifferenceTerm, term, hk, ht]
    · have he := interfacePerturbed_contactSetIndicator_eq_of_no_anchor F none x I ref ht
      simp [interfacePerturbedAnchoredLabels, restrictedPlaneContactDifferenceTerm, hk, ht, he]
  · simp [interfacePerturbedAnchoredLabels, restrictedPlaneContactDifferenceTerm, hk]

end TiltedIsing.Impl.Interface
