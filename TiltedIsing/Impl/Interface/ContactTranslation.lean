-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.Perturbation
public import TiltedIsing.Impl.Interface.ContactVariation

/-! # Translation of contact energies
the proof of Proposition 6.19 [`prop:physical-interface-law`]. These results use only the
translation fields of the perturbation, not its planar coupling.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical

/-- Translation acts bijectively on contact labels, with inverse the opposite shift. -/
def InterfacePerturbation.contactLabelEquiv {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (w : Option U.family.Sector) (d : Cube) : U.family.Label w ≃ U.family.Label w where
  toFun := U.translation.shiftLabel w d
  invFun := U.translation.shiftLabel w (-d)
  left_inv x := by
    rw [← U.translation.shiftLabel_add, neg_add_cancel, U.translation.shiftLabel_zero]
  right_inv x := by
    rw [← U.translation.shiftLabel_add, add_neg_cancel, U.translation.shiftLabel_zero]

/-- The actual plaquette translation is a bijection in the plane and in each cylinder. -/
def InterfacePerturbation.contactPlaquetteEquiv {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (w : Option U.family.Sector) (d : Cube) :
    U.family.Plaquette w ≃ U.family.Plaquette w where
  toFun := interfacePlaquetteTranslate U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv w d
  invFun := interfacePlaquetteTranslate U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv w (-d)
  left_inv p := by
    cases w <;> simp [interfacePlaquetteTranslate, ← add_assoc]
  right_inv p := by
    cases w <;> simp [interfacePlaquetteTranslate, ← add_assoc]

/-- Translating the interface and label together preserves their contact test. -/
theorem contactIndicator_translate {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (w : Option U.family.Sector) (d : Cube) (x : U.family.Label w)
    (I : Finset (U.family.Plaquette w)) :
    contactIndicator U.family w (U.contactLabelEquiv w d x)
      (I.map (U.contactPlaquetteEquiv w d).toEmbedding) =
        contactIndicator U.family w x I := by
  have hi : (∃ p, p ∈ I.map (U.contactPlaquetteEquiv w d).toEmbedding ∧
      p ∈ U.family.carrier w (U.contactLabelEquiv w d x)) ↔
      ∃ p, p ∈ I ∧ p ∈ U.family.carrier w x := by
    constructor
    · rintro ⟨p, hp, hx⟩
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨r,hr,he⟩ := (U.translation.carrier_shift w d x _).mp hx
      exact ⟨q,hq, (U.contactPlaquetteEquiv w d).injective he ▸ hr⟩
    · rintro ⟨p,hp,hx⟩
      refine ⟨U.contactPlaquetteEquiv w d p, Finset.mem_map.mpr ⟨p,hp,rfl⟩, ?_⟩
      exact (U.translation.carrier_shift w d x _).mpr ⟨p,hx,rfl⟩
  simp only [contactIndicator, hi]

/-- The source contact energy is invariant under simultaneous translation of all faces.
No summability premise is required: reindexing is by an actual label equivalence. -/
theorem interfaceContactEnergy_translate {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (t : ℝ) (w : Option U.family.Sector) (d : Cube)
    (I : Finset (U.family.Plaquette w)) :
    (interfaceContactFunctional U.family t w).U
      (I.map (U.contactPlaquetteEquiv w d).toEmbedding) =
        (interfaceContactFunctional U.family t w).U I := by
  change (∑' x, contactActivity U.family t w x * contactIndicator U.family w x
      (I.map (U.contactPlaquetteEquiv w d).toEmbedding)) = _
  rw [← (U.contactLabelEquiv w d).tsum_eq]
  apply tsum_congr
  intro x
  rw [contactIndicator_translate]
  congr 1
  simp [contactActivity, InterfacePerturbation.contactLabelEquiv,
    U.translation.coefficient_shift, U.translation.mass_shift]

/-- Replacing a matching reference by another presentation of the same cylinder leaves the
contact energy unchanged after transporting its plaquettes through the common cylinder.
This is the C5.5 consequence. -/
theorem interfaceContactEnergy_sameCylinder {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (t : ℝ) (s s' : U.family.Sector)
    (h : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice)
    (I : Finset (U.family.Plaquette (some s))) :
    (interfaceContactFunctional U.family t (some s')).U
      (I.map (interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv
        U.auxiliaryPlaquetteEquiv s s' h).toEmbedding) =
    (interfaceContactFunctional U.family t (some s)).U I := by
  let e := interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv
    U.auxiliaryPlaquetteEquiv s s' h
  let f := U.sameCylinder s s' h
  have hIndicator (x : U.family.Label (some s)) :
      contactIndicator U.family (some s') (f x) (I.map e.toEmbedding) =
        contactIndicator U.family (some s) x I := by
    have hExists :
        (∃ p, p ∈ I.map e.toEmbedding ∧ p ∈ U.family.carrier (some s') (f x)) ↔
        ∃ q, q ∈ I ∧ q ∈ U.family.carrier (some s) x := by
      constructor
      · rintro ⟨p, hp, hcarrier⟩
        rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
        obtain ⟨q', hq', heq⟩ := (U.sameCylinder_carrier s s' h x (e q)).mp hcarrier
        have hqq' : q = q' := e.injective heq
        subst q'
        exact ⟨q, hq, hq'⟩
      · rintro ⟨q, hq, hcarrier⟩
        refine ⟨e q, Finset.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
        exact (U.sameCylinder_carrier s s' h x (e q)).mpr ⟨q, hcarrier, rfl⟩
    simp only [contactIndicator, hExists]
  change (∑' y, contactActivity U.family t (some s') y *
      contactIndicator U.family (some s') y (I.map e.toEmbedding)) = _
  rw [← f.tsum_eq]
  apply tsum_congr
  intro x
  rw [hIndicator]
  simp [contactActivity, f, U.sameCylinder_coefficient, U.sameCylinder_mass]

end
end TiltedIsing.Impl.Interface
