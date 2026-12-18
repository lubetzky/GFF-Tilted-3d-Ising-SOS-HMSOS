-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassMarkedConcrete
public import TiltedIsing.Impl.Interface.InterfaceInputCylinderTransport
import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualLabels

/-! # Translated contact labels between actual interface references -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open scoped Classical

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer

noncomputable section

/-- Move a contact label on the physical cylinder and read it in a second
reference's presentation of that cylinder (Definition 3.27 [`def:interface-perturbation`]). -/
def interfaceMarkedGas_shiftLabelEquiv
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (d : Cube) :
    InterfaceContactLabelOf U hn M ≃ InterfaceContactLabelOf U hn N := by
  let w := interfacePhysicalContactWorld U hn M.1
  let e : InterfaceContactLabelOf U hn M ≃ InterfaceContactLabelOf U hn M :=
    { toFun := U.translation.shiftLabel w d
      invFun := U.translation.shiftLabel w (-d)
      left_inv := fun x => by
        rw [← U.translation.shiftLabel_add, neg_add_cancel, U.translation.shiftLabel_zero]
      right_inv := fun x => by
        rw [← U.translation.shiftLabel_add, add_neg_cancel, U.translation.shiftLabel_zero] }
  exact e.trans (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2)

/-- The translated physical label has the same mass, signed activity, and
absolute envelope. In particular this applies to the diagonal face-window shift. -/
theorem interfaceMarkedGas_shiftLabelEquiv_weights
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (d : Cube) (t : ℝ)
    (x : InterfaceContactLabelOf U hn M) :
    let y := interfaceMarkedGas_shiftLabelEquiv U hn M N d x
    interfaceContactLabelMass U hn N y = interfaceContactLabelMass U hn M x ∧
      contactActivity U.family t (interfacePhysicalContactWorld U hn N.1) y =
        contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x ∧
      interfaceMarkEnvelopeWeight U hn N t y = interfaceMarkEnvelopeWeight U hn M t x := by
  let w := interfacePhysicalContactWorld U hn M.1
  let z := U.translation.shiftLabel w d x
  dsimp only
  have hm : interfaceContactLabelMass U hn N (interfaceMarkedGas_shiftLabelEquiv U hn M N d x) =
      interfaceContactLabelMass U hn M x :=
    (interfaceMarkedGas_actualLabel_mass_transport U hn M N z).trans
      (U.translation.mass_shift w d x)
  have ha : contactActivity U.family t (interfacePhysicalContactWorld U hn N.1)
      (interfaceMarkedGas_shiftLabelEquiv U hn M N d x) =
        contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x := by
    change contactActivity U.family t _ (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 z) = _
    rw [interfaceMarkedGas_actualLabel_activity_transport U hn M N t z]
    change contactActivity U.family t w (U.translation.shiftLabel w d x) = contactActivity U.family t w x
    rw [contactActivity, contactActivity, U.translation.mass_shift, U.translation.coefficient_shift]
  exact ⟨hm, ha, by simp only [interfaceMarkEnvelopeWeight, hm, ha]⟩

/-- After the shift, membership in the translated label carrier at a translated
physical plaquette is exactly membership in the original carrier. -/
theorem interfaceMarkedGas_shiftLabelEquiv_carrier
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (d : Cube)
    (x : InterfaceContactLabelOf U hn M)
    (q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :
    interfacePhysicalPlaquetteEquiv U hn N.1 N.2 (q.1 + QuotientAddGroup.mk d, q.2) ∈
      U.family.carrier (interfacePhysicalContactWorld U hn N.1)
        (interfaceMarkedGas_shiftLabelEquiv U hn M N d x) ↔
      interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q ∈
        U.family.carrier (interfacePhysicalContactWorld U hn M.1) x := by
  let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M.1)
  let w := some s
  let z := U.translation.shiftLabel w d x
  change _ ∈ U.family.carrier _ (interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 z) ↔ _
  rw [interfaceMarkedGas_actualLabel_carrier_transport U hn M N z]
  have he (p : U.family.Plaquette (some s)) :
      interfacePhysicalPlaquetteEquiv U hn M.1 M.2 (q.1 + QuotientAddGroup.mk d, q.2) =
        interfacePlaquetteTranslate U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv w d p ↔
      p = interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q := by
    obtain ⟨q, j⟩ := q
    induction q using Quotient.inductionOn with
    | h c =>
      rw [← QuotientAddGroup.mk_add, interfacePhysicalPlaquetteEquiv_mk,
        interfacePhysicalPlaquetteEquiv_mk]
      let e := U.auxiliaryPlaquetteEquiv s
      let π : Cube → Cube ⧸ (U.sectorEquiv s).periodLattice := QuotientAddGroup.mk
      change e.symm (j, π (c + d)) = e.symm ((e p).1, (e p).2 + π d) ↔
        p = e.symm (j, π c)
      have hadd : π (c + d) = π c + π d := QuotientAddGroup.mk_add _ c d
      rw [hadd]
      constructor
      · intro h
        have hp := e.symm.injective h
        have hj : j = (e p).1 := congrArg Prod.fst hp
        have hc : π c + π d = (e p).2 + π d := congrArg Prod.snd hp
        apply e.injective
        exact (Prod.ext hj.symm (add_right_cancel hc).symm).trans
          (e.apply_symm_apply (j, π c)).symm
      · rintro rfl
        simp only [e.apply_symm_apply]
  change _ ∈ U.family.carrier w (U.translation.shiftLabel w d x) ↔
    _ ∈ U.family.carrier w x
  have hcarrier := U.translation.carrier_shift w d x
    (interfacePhysicalPlaquetteEquiv U hn M.1 M.2 (q.1 + QuotientAddGroup.mk d, q.2))
  constructor
  · intro hx
    obtain ⟨p, hp, hq⟩ := hcarrier.mp hx
    exact (he p).mp hq ▸ hp
  · intro hp
    exact hcarrier.mpr ⟨_, hp, (he _).mpr rfl⟩

/-- Diagonal shifts fix the triangle projection of each physical plaquette. -/
theorem interfaceQuotientPlaquetteTriangles_diagonal
    {n Θ₁ Θ₂ : ℕ+} (K : ℤ)
    (q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :
    interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
        (q.1 + QuotientAddGroup.mk (K,K,K), q.2) =
      interfaceQuotientPlaquetteTriangles q := by
  obtain ⟨q, j⟩ := q
  induction q using Quotient.inductionOn with
  | h c =>
    rw [← QuotientAddGroup.mk_add,
      interfaceQuotientPlaquetteTriangles_mk (c + (K,K,K), j),
      interfaceQuotientPlaquetteTriangles_mk (c, j)]
    have h : plaquetteEdge (c + (K,K,K)) j = plaquetteEdge c j := by
      rw [plaquetteEdge_translate]
      simp [diagProj, translateHex, ← Prod.zero_eq_mk]
    simp only [quotientPlaquetteTriangles, h]

/-- The triangle set carried by a contact label is unchanged by diagonal transport. -/
theorem interfaceMarkedGas_shiftLabelEquiv_triangles
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (K : ℤ)
    (x : InterfaceContactLabelOf U hn M) :
    interfacePerturbedMarkTriangles U hn N.1 N.2
        (interfaceMarkedGas_shiftLabelEquiv U hn M N (K,K,K) x) =
      interfacePerturbedMarkTriangles U hn M.1 M.2 x := by
  let e := Equiv.prodCongr (Equiv.addRight (QuotientAddGroup.mk (K,K,K) :
    PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) (Equiv.refl (Fin 3))
  have htri (q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :
      interfaceQuotientPlaquetteTriangles (e q) = interfaceQuotientPlaquetteTriangles q :=
    interfaceQuotientPlaquetteTriangles_diagonal K q
  ext v
  simp only [interfacePerturbedMarkTriangles, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hv⟩
    obtain ⟨q, hq⟩ := e.surjective ((interfacePhysicalPlaquetteEquiv U hn N.1 N.2).symm p)
    have hqp := congrArg (interfacePhysicalPlaquetteEquiv U hn N.1 N.2) hq
    rw [Equiv.apply_symm_apply] at hqp
    rw [← hqp] at hp hv
    exact ⟨interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q,
      (interfaceMarkedGas_shiftLabelEquiv_carrier U hn M N (K,K,K) x q).mp hp,
      by simpa only [Equiv.symm_apply_apply, htri] using hv⟩
  · rintro ⟨p, hp, hv⟩
    let q := (interfacePhysicalPlaquetteEquiv U hn M.1 M.2).symm p
    exact ⟨interfacePhysicalPlaquetteEquiv U hn N.1 N.2 (e q),
      (interfaceMarkedGas_shiftLabelEquiv_carrier U hn M N (K,K,K) x q).mpr
        (by simpa only [q, Equiv.apply_symm_apply] using hp),
      by simpa only [Equiv.symm_apply_apply, htri] using hv⟩

end

end TiltedIsing.Impl.Interface
