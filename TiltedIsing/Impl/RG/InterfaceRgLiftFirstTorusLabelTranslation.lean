-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusReferenceTranslation

/-! # Actual torus label transport across translated auxiliary references -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
noncomputable section

-- Statement (Definition 3.27 [`def:interface-perturbation`]; Definition 4.3 [`def:rg-admissible`]).
-- On the actual translated matching, the contact labels transport
-- bijectively on the unchanged cylinder. Their full carrier is translated,
-- and multiplicative activity and mass are preserved.
theorem auxiliaryLiftFirst_torusLabels_translate {C₀ : ℕ}
    (U : InterfacePerturbation C₀) {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (t : HexCoord) (M : HoneycombTorusMatching (diagonalLattice n a b)) :
    let S := interfaceMatchingSectorOf n a b hn M
    let N := auxiliaryLiftFirstTranslateTorusMatching t M
    let S₁ := interfaceMatchingSectorOf n a b hn N
    let s := U.sectorEquiv.symm S
    let s₁ := U.sectorEquiv.symm S₁
    ∃ u : Cube, diagProj u = -sortingTranslation t ∧
      (∀ c, auxiliaryReference S₁ c = auxiliaryReference S (c + u)) ∧
      ∃ h : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s₁).periodLattice,
        ∃ E : U.family.Label (some s) ≃ U.family.Label (some s₁),
          (∀ x p, p ∈ U.family.carrier (some s₁) (E x) ↔
            ∃ q ∈ U.family.carrier (some s) x,
              p = interfacePlaquetteTranslate U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
                (some s₁) (-u) (interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv
                  U.auxiliaryPlaquetteEquiv s s₁ h q)) ∧
          ∀ x, U.family.mass (some s₁) (E x) = U.family.mass (some s) x ∧
            ∀ β, contactActivity U.family β (some s₁) (E x) = contactActivity U.family β (some s) x := by
  intro S N S₁ s s₁
  obtain ⟨u, hu, href, hperiod⟩ := auxiliaryLiftFirst_torusReference_translate hn t M
  have hS : U.sectorEquiv s = S := U.sectorEquiv.apply_symm_apply _
  have hS₁ : U.sectorEquiv s₁ = S₁ := U.sectorEquiv.apply_symm_apply _
  have h : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s₁).periodLattice := by
    rw [hS, hS₁]
    exact (congrArg AddMonoidHom.range hperiod).symm
  let E₀ := U.sameCylinder s s₁ h
  let E₁ : U.family.Label (some s₁) ≃ U.family.Label (some s₁) :=
    { toFun := U.translation.shiftLabel (some s₁) (-u)
      invFun := U.translation.shiftLabel (some s₁) u
      left_inv := fun x => by
        rw [← U.translation.shiftLabel_add, add_neg_cancel, U.translation.shiftLabel_zero]
      right_inv := fun x => by
        rw [← U.translation.shiftLabel_add, neg_add_cancel, U.translation.shiftLabel_zero] }
  refine ⟨u, hu, href, h, E₀.trans E₁, ?_, ?_⟩
  · intro x p
    change p ∈ U.family.carrier (some s₁) (U.translation.shiftLabel (some s₁) (-u) (E₀ x)) ↔ _
    rw [U.translation.carrier_shift]
    constructor
    · rintro ⟨r, hr, he⟩
      obtain ⟨q, hq, rfl⟩ := (U.sameCylinder_carrier s s₁ h x r).mp hr
      exact ⟨q, hq, he⟩
    · rintro ⟨q, hq, he⟩
      refine ⟨_, (U.sameCylinder_carrier s s₁ h x _).mpr ⟨q, hq, rfl⟩, he⟩
  · intro x
    have mass : U.family.mass (some s₁) ((E₀.trans E₁) x) = U.family.mass (some s) x :=
      (U.translation.mass_shift (some s₁) (-u) (E₀ x)).trans (U.sameCylinder_mass s s₁ h x)
    have coeff : U.family.coefficient (some s₁) ((E₀.trans E₁) x) = U.family.coefficient (some s) x :=
      (U.translation.coefficient_shift (some s₁) (-u) (E₀ x)).trans (U.sameCylinder_coefficient s s₁ h x)
    refine ⟨mass, fun β => ?_⟩
    unfold contactActivity
    rw [mass, coeff]

end
end TiltedIsing.Impl.RG
