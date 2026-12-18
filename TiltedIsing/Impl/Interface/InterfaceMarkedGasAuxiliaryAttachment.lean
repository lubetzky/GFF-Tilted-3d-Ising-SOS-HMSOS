-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryAbsoluteBudget

/-! # Attachment of actual auxiliary interaction marks

Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]. Use covering representatives of changed plaquettes to
find the common reference face in the matching cylinder.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical symmDiff
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
  (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))

local notation "S" => U.sectorEquiv s
local notation "P" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S
local notation "Blocks" => auxiliaryHistoryExpandedComponents X

/-- Read the block footprint on the same contact-plaquette carrier as the marks. -/
def auxiliaryBlockMarkFootprint (K : Finset (AuxiliaryHistoryBaseComponent X)) :
    Finset (U.family.Plaquette (some s)) :=
  auxiliaryWindowContactFaces U s (K.biUnion (auxiliaryHistoryExpandedFootprint X))

/-- Sharing a projected triangle with a carrier bond places the reference face
in the projected closure of the actual label. -/
theorem auxiliaryFace_meets_label
    (q : OrientedReferenceFace) (b : Bond) (x : U.family.Label (some s))
    (hb : (U.auxiliaryPlaquetteEquiv s).symm (interfaceCylinderPlaquetteProjection S b) ∈
      U.family.carrier (some s) x)
    (hv : (plaquetteEdge b.1 b.2).1 ∈ projectedPlaquetteTriangles q.1) :
    interfacePlaquetteMeetsProjectedCarrier U (some s)
      ((U.auxiliaryPlaquetteEquiv s).symm (interfaceCylinderPlaquetteProjection S q.1)) x := by
  let N := (U.family.carrier (some s) x).map (U.auxiliaryPlaquetteEquiv s).toEmbedding
  have hconn : ((interfaceCylinderPlaquetteGraph S).induce (N : Set _)).Connected := by
    let f : ((U.family.graph (some s)).induce
        (U.family.carrier (some s) x : Set _)) →g
        ((interfaceCylinderPlaquetteGraph S).induce (N : Set _)) :=
      { toFun := fun p => ⟨U.auxiliaryPlaquetteEquiv s p.1,
          Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩
        map_rel' := fun {p r} h => (U.auxiliaryGraph_matches s p.1 r.1).mp h }
    apply (U.family.carrier_connected (some s) x).map f
    intro p
    obtain ⟨r, hr, hpr⟩ := Finset.mem_map.mp p.2
    exact ⟨⟨r, hr⟩, Subtype.ext hpr⟩
  let a := InterfaceCylinderPlaquette.liftOne S (interfaceCylinderPlaquetteProjection S q.1)
  have hrel (r r' : Bond)
      (h : interfaceCylinderPlaquetteProjection S r = interfaceCylinderPlaquetteProjection S r') :
      r.1 - r'.1 ∈ (S).periodLattice ∧ interfaceTranslateBond (r.1 - r'.1) r' = r := by
    refine ⟨QuotientAddGroup.eq_iff_sub_mem.mp (congrArg Prod.snd h), Prod.ext ?_ ?_⟩
    · change r'.1 + (r.1 - r'.1) = r.1
      abel
    · exact (congrArg Prod.fst h).symm
  have hsite (root : InterfaceCylinderLiftRoot S N) :
      ∃ w ∈ projectedPlaquetteTriangles a, ∃ v ∈ interfaceConnectedCarrierProjection S N root,
        ∃ d : diagonalLattice (S).n (S).Θ₁ (S).Θ₂, translateHex d.val w = v := by
    have hbN : interfaceCylinderPlaquetteProjection S b ∈ N :=
      Finset.mem_map.mpr ⟨_, hb, (U.auxiliaryPlaquetteEquiv s).apply_symm_apply _⟩
    obtain ⟨b', hb', hproj⟩ := interfaceConnectedCarrierLift_projects_onto S N hconn root hbN
    obtain ⟨ht, ht'⟩ := hrel b' b hproj
    obtain ⟨hu, hu'⟩ := hrel q.1 a (interfaceCylinderPlaquetteProjection_liftOne S _).symm
    let v := (plaquetteEdge b.1 b.2).1
    have hvb : v ∈ projectedPlaquetteTriangles b := by simp [v, projectedPlaquetteTriangles]
    have hmem : v ∈ (projectedPlaquetteTriangles q.1 : Set HexVertex) := hv
    rw [← hu', projectedPlaquetteTriangles_translateBond] at hmem
    obtain ⟨w, hw, he⟩ := hmem
    have hdiag : ∀ z ∈ (S).periodLattice, diagProj z ∈ diagonalLattice (S).n (S).Θ₁ (S).Θ₂ := by
      intro z hz
      rw [InterfaceMatchingSector.periodLattice_eq_periodHom_range] at hz
      obtain ⟨d, e⟩ := hz
      change diagonalProjection z ∈ _
      rw [← e, matchingPeriodHom_projection]
      exact d.2
    let δ := diagProj (b'.1 - b.1)
    let ε := diagProj (q.1.1 - a.1)
    refine ⟨w, hw, translateHex δ v, ⟨b', hb', ?_⟩,
      ⟨δ + ε, (diagonalLattice (S).n (S).Θ₁ (S).Θ₂).add_mem (hdiag _ ht) (hdiag _ hu)⟩, ?_⟩
    · change translateHex δ v ∈ (projectedPlaquetteTriangles b' : Set HexVertex)
      rw [← ht', projectedPlaquetteTriangles_translateBond]
      exact ⟨v, hvb, rfl⟩
    · rw [show (⟨δ + ε, _⟩ : diagonalLattice (S).n (S).Θ₁ (S).Θ₂).val = δ + ε from rfl,
        interfaceTranslateHex_add, show translateHex ε w = v from he.symm]
  change ∃ w ∈ projectedPlaquetteTriangles (InterfaceCylinderPlaquette.liftOne S
      (U.auxiliaryPlaquetteEquiv s ((U.auxiliaryPlaquetteEquiv s).symm
        (interfaceCylinderPlaquetteProjection S q.1)))),
      ∃ v ∈ U.projectedCarrier (some s) x,
        ∃ d : diagonalLattice (S).n (S).Θ₁ (S).Θ₂, translateHex d.val w = v
  rw [(U.auxiliaryPlaquetteEquiv s).apply_symm_apply]
  exact hsite _

/-- Every block changing a plaquette of the carrier meets the corresponding interaction
mark footprint, on the actual matching cylinder. -/
theorem auxiliaryInteractionMark_meets_of_contacting
    (m : AuxiliaryInteractionMark U s X) {K : Finset (AuxiliaryHistoryBaseComponent X)}
    (hK : K ∈ auxiliaryContactingBlocks U s X m.2) :
    ¬ Disjoint (auxiliaryBlockMarkFootprint U s X K) (auxiliaryMarkFootprint U s X (.inr m)) := by
  obtain ⟨_, p, hp, hchange⟩ := Finset.mem_filter.mp hK
  let b := InterfaceCylinderPlaquette.liftOne S (U.auxiliaryPlaquetteEquiv s p)
  rw [← interfaceCylinderPlaquetteProjection_liftOne S (U.auxiliaryPlaquetteEquiv s p),
    Set.mem_symmDiff, auxiliaryInterfacePlaquettes_mem_projection_iff
      (auxiliaryRestrictedInterface_periodic X (· ∈ K)),
    auxiliaryInterfacePlaquettes_mem_projection_iff (auxiliaryReference_periodic S)] at hchange
  have hb : ¬ (IsReferencePlaquette (cylInterfaceRestrictedInterface X.history (· ∈ K)) b ↔
      IsReferencePlaquette ref b) := by
    change _ ∨ _ at hchange
    tauto
  obtain ⟨q, hq, hv, B, hBK, hqB⟩ :=
    auxiliaryRestrictedInterface_plaquetteChange_mem_footprint X (· ∈ K) b hb
  let r := (U.auxiliaryPlaquetteEquiv s).symm (interfaceCylinderPlaquetteProjection S q.1)
  have hr : r ∈ interfacePerturbedContactFaces U s ref := by
    rw [← Finset.mem_coe, coe_interfacePerturbedContactFaces U s _
      (auxiliaryReference_plaquettes_finite S)]
    exact ⟨_, ⟨q.1, hq.1, rfl⟩, rfl⟩
  have hbCarrier : (U.auxiliaryPlaquetteEquiv s).symm (interfaceCylinderPlaquetteProjection S b) ∈
      U.family.carrier (some s) m.2 := by
    simpa [b, interfaceCylinderPlaquetteProjection_liftOne] using hp
  refine Finset.not_disjoint_iff.mpr ⟨r, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨cylOrientedFace P q, Finset.mem_biUnion.mpr ⟨B, hBK, hqB⟩, rfl⟩
  · change r ∈ (interfaceContactClosurePattern U (some s)
      (interfacePerturbedContactFaces U s ref) m.2).image Subtype.val
    exact Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
      auxiliaryFace_meets_label U s q b m.2 hbCarrier hv⟩, rfl⟩

/-- Each block required by an actual nonzero auxiliary interaction mark is joined to it
by footprint overlap. -/
theorem auxiliaryInteractionMark_meets
    (hS : 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2) {t : ℝ}
    (m : AuxiliaryInteractionMark U s X) (hm : auxiliaryInteractionWeight U s X t m ≠ 0)
    {K : Finset (AuxiliaryHistoryBaseComponent X)} (hK : K ∈ m.1.1) :
    ¬ Disjoint (auxiliaryBlockMarkFootprint U s X K) (auxiliaryMarkFootprint U s X (.inr m)) := by
  apply auxiliaryInteractionMark_meets_of_contacting U s X m
  by_contra hn
  have hJ := Finset.mem_powerset.mp (Finset.mem_erase.mp m.1.2).2
  have hz := auxiliaryBlockMobius_eq_zero_of_irrelevant U s X hS m.2 hK hJ hn
  exact hm (by simp [auxiliaryInteractionWeight, hz])

end
end TiltedIsing.Impl.Interface
