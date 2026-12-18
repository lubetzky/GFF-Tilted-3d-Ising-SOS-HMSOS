-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusLabelTranslation
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryReference

/-! # Translation of reference marks, including their contact fractions -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
  TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s s' : U.family.Sector)
variable (h : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice) (u : Cube)

private theorem periodEquiv_mk {L L' : AddSubgroup Cube} (hL : L = L') (c : Cube) :
    interfaceCylinderPeriodEquiv hL (QuotientAddGroup.mk c) = QuotientAddGroup.mk c := by
  subst L'
  rfl

/-- Identify the cylinders and translate their actual unoriented contact plaquettes. -/
def auxiliaryLiftFirst_contactFaceShift :
    U.family.Plaquette (some s) ≃ U.family.Plaquette (some s') :=
  (interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv s s' h).trans
    ((U.auxiliaryPlaquetteEquiv s').trans
      ((Equiv.prodCongr (Equiv.refl (Fin 3)) (Equiv.addRight (QuotientAddGroup.mk u))).trans
        (U.auxiliaryPlaquetteEquiv s').symm))

/-- The contact-face equivalence agrees with the stipulated cylinder translation. -/
theorem auxiliaryLiftFirst_contactFaceShift_apply (p : U.family.Plaquette (some s)) :
    auxiliaryLiftFirst_contactFaceShift U s s' h u p =
      interfacePlaquetteTranslate U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
        (some s') u (interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv
          U.auxiliaryPlaquetteEquiv s s' h p) := rfl

private theorem contactFaceShift_mk (b : Bond) :
    auxiliaryLiftFirst_contactFaceShift U s s' h u ((U.auxiliaryPlaquetteEquiv s).symm
      (interfaceCylinderPlaquetteProjection (U.sectorEquiv s) b)) =
      (U.auxiliaryPlaquetteEquiv s').symm
        (interfaceCylinderPlaquetteProjection (U.sectorEquiv s') (b.1 + u, b.2)) := by
  apply (U.auxiliaryPlaquetteEquiv s').injective
  simp only [auxiliaryLiftFirst_contactFaceShift, interfaceSameCylinderPlaquetteEquiv,
    interfaceCylinderPlaquetteEquivOfPeriodEq, Equiv.trans_apply, Equiv.apply_symm_apply]
  change (b.2, interfaceCylinderPeriodEquiv h (QuotientAddGroup.mk b.1) + QuotientAddGroup.mk u) =
    (b.2, QuotientAddGroup.mk (b.1 + u))
  rw [periodEquiv_mk, QuotientAddGroup.mk_add]

/-- The actual contact incidences of a translated finite-area interface are the translated
contact incidences of the original interface. -/
theorem auxiliaryLiftFirst_contactFaces_translate
    (σ : Cube → Bool)
    (hfin : (auxiliaryInterfacePlaquettes (U.sectorEquiv s) σ).Finite)
    (hfin' : (auxiliaryInterfacePlaquettes (U.sectorEquiv s')
      (physicalInterfaceCubeTranslate u σ)).Finite) :
    interfacePerturbedContactFaces U s' (physicalInterfaceCubeTranslate u σ) =
      (interfacePerturbedContactFaces U s σ).map
        (auxiliaryLiftFirst_contactFaceShift U s s' h u).toEmbedding := by
  let e := auxiliaryLiftFirst_contactFaceShift U s s' h u
  have read (b : Bond) :
      physicalInterfaceCubeTranslate u σ b.1 ≠
        physicalInterfaceCubeTranslate u σ (b.1 + TiltedIsing.unitVec b.2) ↔
      σ (b.1 - u) ≠ σ (b.1 - u + TiltedIsing.unitVec b.2) := by
    change σ (b.1 - u) ≠ σ (b.1 + TiltedIsing.unitVec b.2 - u) ↔ _
    rw [add_sub_right_comm]
  apply Finset.ext
  intro p
  rw [← Finset.mem_coe, coe_interfacePerturbedContactFaces U s' _ hfin', Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    let q := (U.auxiliaryPlaquetteEquiv s).symm
      (interfaceCylinderPlaquetteProjection (U.sectorEquiv s) (b.1 - u, b.2))
    refine ⟨q, ?_, ?_⟩
    · rw [← Finset.mem_coe, coe_interfacePerturbedContactFaces U s _ hfin]
      exact ⟨_, ⟨(b.1 - u, b.2), (read b).mp hb, rfl⟩, rfl⟩
    · change e q = _
      rw [contactFaceShift_mk]
      simp only [sub_add_cancel]
  · rintro ⟨q, hq, rfl⟩
    rw [← Finset.mem_coe, coe_interfacePerturbedContactFaces U s _ hfin] at hq
    obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hq
    change e ((U.auxiliaryPlaquetteEquiv s).symm _) ∈ _
    rw [contactFaceShift_mk]
    refine ⟨_, ⟨(b.1 + u, b.2), (read (b.1 + u, b.2)).mpr ?_, rfl⟩, rfl⟩
    change σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) at hb
    simpa only [add_sub_cancel_right] using hb

-- Statement (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]; Definition 4.3 [`def:rg-admissible`]).
-- Translating the actual torus matching transports every reference mark,
-- including its individual face incidence and its share of the contact weight.
theorem auxiliaryLiftFirst_torusReferenceMarks_translate {n a b : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (t : HexCoord)
    (M : HoneycombTorusMatching (diagonalLattice n a b)) :
    let source := interfaceMatchingSectorOf n a b hn M
    let target := interfaceMatchingSectorOf n a b hn (auxiliaryLiftFirstTranslateTorusMatching t M)
    let x := U.sectorEquiv.symm source
    let y := U.sectorEquiv.symm target
    ∃ u : Cube, diagProj u = sortingTranslation t ∧
      ∃ hp : (U.sectorEquiv x).periodLattice = (U.sectorEquiv y).periodLattice,
      ∃ E : AuxiliaryReferenceMark U x ≃ AuxiliaryReferenceMark U y,
        ∀ m, (E m).2.val = auxiliaryLiftFirst_contactFaceShift U x y hp u m.2.val ∧
          ∀ β, auxiliaryReferenceMarkWeight U y β (E m) =
            auxiliaryReferenceMarkWeight U x β m := by
  intro source target x y
  obtain ⟨v, hv, href, hp, L, hcarrier, haction⟩ := auxiliaryLiftFirst_torusLabels_translate U hn t M
  let u := -v
  have hu : diagProj u = sortingTranslation t := by
    have h := congrArg Neg.neg hv
    simpa [u, diagProj, sub_eq_add_neg, add_comm] using h
  let e := auxiliaryLiftFirst_contactFaceShift U x y hp u
  have hσ : physicalInterfaceCubeTranslate u (auxiliaryReference (U.sectorEquiv x)) =
      auxiliaryReference (U.sectorEquiv y) := by
    rw [U.sectorEquiv.apply_symm_apply source, U.sectorEquiv.apply_symm_apply target]
    funext c
    simpa [u, physicalInterfaceCubeTranslate] using (href c).symm
  have hfin' : (auxiliaryInterfacePlaquettes (U.sectorEquiv y)
      (physicalInterfaceCubeTranslate u (auxiliaryReference (U.sectorEquiv x)))).Finite := by
    rw [hσ]
    exact auxiliaryReference_plaquettes_finite _
  have hf := auxiliaryLiftFirst_contactFaces_translate U x y hp u
    (auxiliaryReference (U.sectorEquiv x)) (auxiliaryReference_plaquettes_finite _) hfin'
  rw [hσ] at hf
  have read (l : U.family.Label (some x)) (p : U.family.Plaquette (some x)) :
      e p ∈ auxiliaryReferenceMarkSites U y (L l) ↔ p ∈ auxiliaryReferenceMarkSites U x l := by
    unfold auxiliaryReferenceMarkSites
    rw [Finset.mem_inter, Finset.mem_inter, hf]
    refine and_congr ?_ ?_
    · rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    · rw [hcarrier l (e p)]
      constructor
      · rintro ⟨q, hq, hqp⟩
        have hpq : p = q := e.injective (hqp.trans (auxiliaryLiftFirst_contactFaceShift_apply U x y hp u q).symm)
        exact hpq.symm ▸ hq
      · exact fun h => ⟨p, h, auxiliaryLiftFirst_contactFaceShift_apply U x y hp u p⟩
  let E : AuxiliaryReferenceMark U x ≃ AuxiliaryReferenceMark U y :=
    Equiv.sigmaCongr L (fun l => e.subtypeEquiv (fun p => (read l p).symm))
  refine ⟨u, hu, hp, E, fun m => ⟨rfl, ?_⟩⟩
  intro β
  have card : (auxiliaryReferenceMarkSites U x m.1).card =
      (auxiliaryReferenceMarkSites U y (L m.1)).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (e.subtypeEquiv (fun p => (read m.1 p).symm))
  unfold auxiliaryReferenceMarkWeight
  change contactActivity U.family β (some y) (L m.1) / (auxiliaryReferenceMarkSites U y (L m.1)).card =
    contactActivity U.family β (some x) m.1 / (auxiliaryReferenceMarkSites U x m.1).card
  rw [(haction m.1).2 β, card]

end
end TiltedIsing.Impl.RG
