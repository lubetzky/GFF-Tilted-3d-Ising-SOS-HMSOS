-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLabelClauseOfFaces
public import TiltedIsing.Impl.Interface.InterfaceMarkedInputsMarks

/-! # The carrier of a retained label, face by face

`lem:interface-perturbed-anchored-lifting` part 4, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] ("Thus the transported history has the same contacts"), and
`def:interface-perturbation` (Definition 3.27 [`def:interface-perturbation`]: for a trivial stabilizer the anchored labels over a connected
component of the planar lift are the finite planar labels, with the same carrier, mass and coefficient).

This module reduces the carrier-face Prop `InterfaceCarrierFaceCorrespondence` to one pointwise
agreement statement between the periodic interface `K.interface` and the planar interface `H.interface` near
the lifted component `P.liftComponent root` of the pattern (`hagree`), and proves that this agreement
holds for a history copied through a chart (`interfaceCopyChart_agree`).

The mathematical content: the planar carrier of the image `x'` of a retained label `x` is the translate by
the period `g_M(d)` of the connected lift of the carrier of `x`, where `d` is the diagonal period that puts
the projected carrier into `P.liftComponent root` (`planarLabelLift_carrier` of the perturbation, with the
anchoring translation `T0 + g_M(d)`, `T0` independent of `d`).  A translate by a period of `Gamma_M` has the
same contact status in every periodic configuration, and the copy chart reads the same cube in the plane as
in the cylinder as soon as that cube is not a nontrivial periodic translate of a cube of the chart sheet
(`diagonalPeriods_small`).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical symmDiff
noncomputable section

section Algebra

/-- Membership in a translated bond set. -/
theorem mem_interfaceTranslateBondSet_iff {t : Cube} {A : Set Bond} {b : Bond} :
    b ∈ interfaceTranslateBondSet t A ↔ ∃ a ∈ A, b = interfaceTranslateBond t a := Iff.rfl

/-- Translating by a sum translates twice. -/
theorem interfaceCarrier_translateBondSet_add (a b : Cube) (A : Set Bond) :
    interfaceTranslateBondSet (a + b) A =
      interfaceTranslateBondSet a (interfaceTranslateBondSet b A) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨interfaceTranslateBond b y, ⟨y, hy, rfl⟩, by
      simp only [interfaceTranslateBond, add_assoc, add_comm b a]⟩
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, by simp only [interfaceTranslateBond, add_assoc, add_comm b a]⟩

/-- Translating bond sets is injective. -/
theorem interfaceCarrier_translateBondSet_injective (a : Cube) :
    Function.Injective (interfaceTranslateBondSet a) := by
  intro A B h
  ext x
  have hx : ∀ C : Set Bond, x ∈ C ↔ interfaceTranslateBond a x ∈ interfaceTranslateBondSet a C := by
    intro C
    constructor
    · intro hxC
      exact ⟨x, hxC, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      rw [interfaceTranslateBond_injective a hyx]
      exact hy
  rw [hx A, hx B, h]

/-- The anchoring translation splits into the one at the trivial period and the period map. -/
theorem interfaceAnchoredPeriodTranslation_add_periodHom {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (p : HexCoord) (height : ℤ) (d : L) :
    interfaceAnchoredPeriodTranslation M p height d =
      interfaceAnchoredPeriodTranslation M p height 0 + matchingPeriodHom M d := by
  unfold interfaceAnchoredPeriodTranslation
  rw [map_zero]
  abel

/-- The diagonal projection is additive. -/
theorem interfaceCarrier_diagProj_add (a b : Cube) : diagProj (a + b) = diagProj a + diagProj b :=
  (diagonalProjection).map_add a b

/-- A unit vector projects to a vector with coordinates of absolute value at most one. -/
theorem interfaceCarrier_diagProj_unitVec_abs_le (j : Fin 3) :
    |(diagProj (TiltedIsing.unitVec j)).1| ≤ 1 ∧ |(diagProj (TiltedIsing.unitVec j)).2| ≤ 1 := by
  fin_cases j <;> simp [diagProj, TiltedIsing.unitVec]

/-- The period map projects to the diagonal period. -/
theorem interfaceCarrier_diagProj_matchingPeriodHom {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (e : L) : diagProj (matchingPeriodHom M e) = e.val :=
  matchingPeriodHom_projection M e

end Algebra

section Carrier

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
  (M : TorusTiling n Θ₁ Θ₂)

/-- The carrier of a label of an auxiliary sector, transported to the cylinder plaquettes, is edge-connected. -/
theorem interfaceCarrierN_connected (s : U.family.Sector) (x : U.family.Label (some s)) :
    ((interfaceCylinderPlaquetteGraph (U.sectorEquiv s)).induce
      (((U.family.carrier (some s) x).map (U.auxiliaryPlaquetteEquiv s).toEmbedding :
        Finset (InterfaceCylinderPlaquette (U.sectorEquiv s))) :
        Set (InterfaceCylinderPlaquette (U.sectorEquiv s)))).Connected := by
  have h := U.family.carrier_connected (some s) x
  let f : (U.family.graph (some s)).induce (U.family.carrier (some s) x : Set _) →g
      (interfaceCylinderPlaquetteGraph (U.sectorEquiv s)).induce
        (((U.family.carrier (some s) x).map (U.auxiliaryPlaquetteEquiv s).toEmbedding :
          Finset (InterfaceCylinderPlaquette (U.sectorEquiv s))) :
          Set (InterfaceCylinderPlaquette (U.sectorEquiv s))) :=
    { toFun := fun p => ⟨U.auxiliaryPlaquetteEquiv s p.1,
        Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_coe.mp p.2))⟩
      map_rel' := fun {a b} hab => (U.auxiliaryGraph_matches s a.1 b.1).mp hab }
  refine SimpleGraph.Connected.map f ?_ h
  rintro ⟨q, hq⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hq)
  exact ⟨⟨p, Finset.mem_coe.mpr hp⟩, rfl⟩

/-- **Every quotient plaquette of the carrier of a label has a face in the connected lift, and conversely**
(`interfaceConnectedCarrierLift_projects_onto`). -/
theorem interfaceLifted_exists_bond (x : U.family.Label (interfacePhysicalContactWorld U hn M))
    (p : U.family.Plaquette (interfacePhysicalContactWorld U hn M))
    (hp : p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M) x) :
    ∃ b ∈ interfaceLiftedCarrierOf U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
        (interfacePhysicalContactWorld U hn M) x,
      interfaceCylinderPlaquetteProjection
        (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))) b =
        U.auxiliaryPlaquetteEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) p := by
  obtain ⟨b, hb, hproj⟩ := interfaceConnectedCarrierLift_projects_onto
    (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)))
    ((U.family.carrier (interfacePhysicalContactWorld U hn M) x).map
      (U.auxiliaryPlaquetteEquiv
        (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))).toEmbedding)
    (interfaceCarrierN_connected U _ x)
    ⟨InterfaceCylinderPlaquette.liftOne
        (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)))
        (U.auxiliaryPlaquetteEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
          (Classical.choose (U.family.carrier_nonempty (interfacePhysicalContactWorld U hn M) x))), by
      rw [interfaceCylinderPlaquetteProjection_liftOne]
      exact Finset.mem_map_of_mem _ (Classical.choose_spec
        (U.family.carrier_nonempty (interfacePhysicalContactWorld U hn M) x))⟩
    (q := U.auxiliaryPlaquetteEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) p)
    (Finset.mem_map_of_mem _ hp)
  exact ⟨b, hb, hproj⟩

/-- **The planar carrier of the planar image of a retained label is the period translate of its connected
lift** (`planarLabelLift_carrier`, Definition 3.27 [`def:interface-perturbation`]): there is a diagonal period `d`
putting the projected carrier of `x` into `P.liftComponent root`, and the bonds of the carrier of the planar
label `U.planarLabelLift x` are the translates by `g_M(d)` of the bonds of the connected lift of the carrier
of `x`.  The anchoring translation `T0 + g_M(d)` of the lift is cancelled by `T0` on the planar side. -/
theorem interfaceKeep_planarCarrier_eq
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hMP : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M))
    (root : P.liftSupport) (height : ℤ) (htrivial : P.componentStabilizer root = ⊥)
    (x : {x // interfaceKeepOver U hn M P root x}) :
    ∃ d : diagonalLattice n Θ₁ Θ₂,
      (∀ u ∈ U.projectedCarrier (interfacePhysicalContactWorld U hn M) x.1,
        translateHex d.val u ∈ P.liftComponent root) ∧
      {b | ∃ p' ∈ U.family.carrier none
          (U.planarLabelLift n Θ₁ Θ₂ hn M P hconn hMP root height htrivial x).1,
          U.family.planarPlaquetteEquiv p' = b} =
        interfaceTranslateBondSet
          (matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) d)
          (interfaceLiftedCarrierOf U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
            (interfacePhysicalContactWorld U hn M) x.1) := by
  refine ⟨Classical.choose x.2, fun u hu => (Classical.choose_spec x.2) ⟨u, hu, rfl⟩, ?_⟩
  have hc := U.planarLabelLift_carrier n Θ₁ Θ₂ hn M P hconn hMP root height htrivial x
  unfold interfaceAnchoredLiftedLabelCarrier interfaceAnchoredPlanarLabelCarrier at hc
  rw [interfaceAnchoredPeriodTranslation_add_periodHom,
    interfaceCarrier_translateBondSet_add] at hc
  exact (interfaceCarrier_translateBondSet_injective _ hc).symm

/-- The period map of the tiling lands in the period lattice of the physical sector. -/
theorem interfaceCarrier_periodHom_mem (d : diagonalLattice n Θ₁ Θ₂) :
    matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) d ∈
      (U.sectorEquiv (U.sectorEquiv.symm
        (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))).periodLattice := by
  rw [U.sectorEquiv.apply_symm_apply]
  exact AddMonoidHom.mem_range.mpr ⟨d, rfl⟩

/-- **Contact status of a physical plaquette through any covering bond**: a physical plaquette is a contact
plaquette of a periodic configuration `σ` iff `σ` disagrees across any covering bond of it. -/
theorem interfacePhysicalContactFaces_mem_iff_of_lift (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (σ : PeriodicTorusSurface n Θ₁ Θ₂)
    (p : U.family.Plaquette (interfacePhysicalContactWorld U hn M)) (b : Bond)
    (hb : b ∈ InterfaceCylinderPlaquette.lift
      (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)))
      (U.auxiliaryPlaquetteEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
        p)) :
    p ∈ interfacePhysicalContactFaces U hn M hM σ ↔
      σ.1 b.1 ≠ σ.1 (b.1 + TiltedIsing.unitVec b.2) := by
  have hsymm := interfacePhysicalPlaquetteEquiv_symm_of_lift U hn M hM p b hb
  have hpe : p = interfacePhysicalPlaquetteEquiv U hn M hM
      (QuotientAddGroup.mk b.1, b.2) := (Equiv.symm_apply_eq _).mp hsymm
  rw [← Finset.mem_coe, coe_interfacePhysicalContactFaces]
  constructor
  · rintro ⟨q, hq, hqp⟩
    have hq1 : q.1 = (QuotientAddGroup.mk b.1, b.2) := by
      rw [← hsymm]; exact ((Equiv.symm_apply_eq _).mpr hqp.symm).symm
    have hqe : q = quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) (b, q.2) := by
      apply Prod.ext
      · exact hq1
      · rfl
    rw [hqe, mem_interfaceQuotientFaces_iff n Θ₁ Θ₂ _ σ.1 σ.2.choose_spec] at hq
    exact hq.1
  · intro h
    refine ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) (b, σ.1 b.1), ?_, ?_⟩
    · rw [mem_interfaceQuotientFaces_iff n Θ₁ Θ₂ _ σ.1 σ.2.choose_spec]
      exact ⟨h, rfl⟩
    · exact hpe.symm

/-- Every face of the connected lift of the carrier of a label projects to a plaquette of the carrier. -/
theorem interfaceLifted_exists_plaquette (x : U.family.Label (interfacePhysicalContactWorld U hn M))
    (b : Bond)
    (hb : b ∈ interfaceLiftedCarrierOf U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
        (interfacePhysicalContactWorld U hn M) x) :
    ∃ p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M) x,
      U.auxiliaryPlaquetteEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) p =
        interfaceCylinderPlaquetteProjection
          (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))) b := by
  obtain ⟨hbN, -⟩ := hb
  obtain ⟨p, hp, hpe⟩ := Finset.mem_map.mp hbN
  exact ⟨p, hp, hpe⟩

variable {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- **The contact status of a carrier face is the same in the periodic and the planar world** (the core of
`InterfaceCarrierFaceCorrespondence`).  Let `b₁` be a face of the connected lift of the carrier of the
retained label `x` over the plaquette `p`, and `p'` the planar plaquette at the translate of `b₁` by the
period `g_M(d)`, where `d` puts the projected carrier into `P.liftComponent root`.  If the periodic interface
`K.interface` and the planar interface `H.interface` agree on the cubes whose diagonal projection is within
distance two of `P.liftComponent root` (`hagree`) and the planar reference is `φ`, then `p` and `p'` have the
same membership in the contact faces of the interface and of the reference. -/
theorem interfaceCarrier_status_core (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂)) (root : P.liftSupport)
    (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) {ψ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory ψ) (href : ψ.spin = φ.1)
    (hagree : ∀ c : Cube, ∀ v ∈ P.liftComponent root,
      |(diagProj c).1 - v.1.1| ≤ 2 → |(diagProj c).2 - v.1.2| ≤ 2 →
        K.interface c = H.interface.1 c)
    (x : U.family.Label (interfacePhysicalContactWorld U hn M)) (d : diagonalLattice n Θ₁ Θ₂)
    (hd : ∀ u ∈ U.projectedCarrier (interfacePhysicalContactWorld U hn M) x,
      translateHex d.val u ∈ P.liftComponent root)
    (p : U.family.Plaquette (interfacePhysicalContactWorld U hn M))
    (p' : U.family.Plaquette none) (b₁ : Bond)
    (hb₁ : b₁ ∈ interfaceLiftedCarrierOf U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
      (interfacePhysicalContactWorld U hn M) x)
    (hp : U.auxiliaryPlaquetteEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) p =
      interfaceCylinderPlaquetteProjection
        (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))) b₁)
    (hp' : U.family.planarPlaquetteEquiv p' = interfaceTranslateBond
      (matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) d) b₁) :
    (p ∈ interfacePhysicalContactFaces U hn M hM K.periodicInterface ↔
        p' ∈ interfacePerturbedPlanarContactFaces U.family H.interface.1) ∧
      (p ∈ interfacePhysicalContactFaces U hn M hM φ ↔
        p' ∈ interfacePerturbedPlanarContactFaces U.family ψ.spin) := by
  have hper := interfaceCarrier_periodHom_mem U hn M d
  have hdg := interfaceCarrier_diagProj_matchingPeriodHom
    (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) d
  generalize matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) d = g at hper hdg hp'
  have h1 := interfaceCylinderPlaquetteProjection_translate
    (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))) hper b₁
  have hlift : interfaceTranslateBond g b₁ ∈
      InterfaceCylinderPlaquette.lift
        (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)))
        (U.auxiliaryPlaquetteEquiv
          (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) p) := by
    rw [hp]
    exact ⟨(Prod.ext_iff.mp h1).1, (Prod.ext_iff.mp h1).2⟩
  have hI := interfacePhysicalContactFaces_mem_iff_of_lift U hn M hM K.periodicInterface p _ hlift
  have hR := interfacePhysicalContactFaces_mem_iff_of_lift U hn M hM φ p _ hlift
  -- the cubes at which the interfaces are compared
  have hv : (plaquetteEdge b₁.1 b₁.2).1 ∈ projectedPlaquetteTriangles b₁ := by
    simp [projectedPlaquetteTriangles]
  have hw := hd _ (show (plaquetteEdge b₁.1 b₁.2).1 ∈
    U.projectedCarrier (interfacePhysicalContactWorld U hn M) x from ⟨b₁, hb₁, hv⟩)
  have hnear := plaquetteEdge_diag_near b₁.1 b₁.2 (plaquetteEdge b₁.1 b₁.2).1 (Or.inl rfl)
  have hdp : diagProj (interfaceTranslateBond g b₁).1 = diagProj b₁.1 + d.val := by
    change diagProj (b₁.1 + g) = _
    rw [interfaceCarrier_diagProj_add, hdg]
  have hu := interfaceCarrier_diagProj_unitVec_abs_le (interfaceTranslateBond g b₁).2
  have hA := hagree (interfaceTranslateBond g b₁).1 _ hw
    (by rw [hdp]; simp only [translateHex, Prod.fst_add]
        have := hnear.1
        rw [abs_le] at this ⊢
        constructor <;> linarith [this.1, this.2])
    (by rw [hdp]; simp only [translateHex, Prod.snd_add]
        have := hnear.2
        rw [abs_le] at this ⊢
        constructor <;> linarith [this.1, this.2])
  have hB := hagree ((interfaceTranslateBond g b₁).1 +
      TiltedIsing.unitVec (interfaceTranslateBond g b₁).2) _ hw
    (by rw [interfaceCarrier_diagProj_add, hdp]; simp only [translateHex, Prod.fst_add]
        have h2 := hnear.1
        have h3 := hu.1
        rw [abs_le] at h2 h3 ⊢
        constructor <;> linarith [h2.1, h2.2, h3.1, h3.2])
    (by rw [interfaceCarrier_diagProj_add, hdp]; simp only [translateHex, Prod.snd_add]
        have h2 := hnear.2
        have h3 := hu.2
        rw [abs_le] at h2 h3 ⊢
        constructor <;> linarith [h2.1, h2.2, h3.1, h3.2])
  have hIp : p' ∈ interfacePerturbedPlanarContactFaces U.family H.interface.1 ↔
      H.interface.1 (interfaceTranslateBond g b₁).1 ≠
        H.interface.1 ((interfaceTranslateBond g b₁).1 +
          TiltedIsing.unitVec (interfaceTranslateBond g b₁).2) := by
    change H.interface.1 (U.family.planarPlaquetteEquiv p').1 ≠
      H.interface.1 ((U.family.planarPlaquetteEquiv p').1 +
        TiltedIsing.unitVec (U.family.planarPlaquetteEquiv p').2) ↔ _
    rw [hp']
  have hRp : p' ∈ interfacePerturbedPlanarContactFaces U.family ψ.spin ↔
      φ.1 (interfaceTranslateBond g b₁).1 ≠
        φ.1 ((interfaceTranslateBond g b₁).1 +
          TiltedIsing.unitVec (interfaceTranslateBond g b₁).2) := by
    change ψ.spin (U.family.planarPlaquetteEquiv p').1 ≠
      ψ.spin ((U.family.planarPlaquetteEquiv p').1 +
        TiltedIsing.unitVec (U.family.planarPlaquetteEquiv p').2) ↔ _
    rw [hp', href]
  refine ⟨?_, ?_⟩
  · rw [hIp]
    exact hI.trans (by rw [show K.periodicInterface.1 = K.interface from rfl, hA, hB])
  · rw [hRp]
    exact hR

/-- **Forward face matching for one retained label**: every plaquette of the carrier of `x` has a partner in the
carrier of its planar image with the same contact status on the interface and on the reference
(`interfaceKeep_planarCarrier_eq`, `interfaceCarrier_status_core`; hypotheses as in
`interfaceCarrierFaceCorrespondence_of_agree`). -/
theorem interfaceCarrierFaces_fwd (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hMP : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M))
    (root : P.liftSupport) (height : ℤ) (htrivial : P.componentStabilizer root = ⊥)
    (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) {ψ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory ψ) (href : ψ.spin = φ.1)
    (hagree : ∀ c : Cube, ∀ v ∈ P.liftComponent root,
      |(diagProj c).1 - v.1.1| ≤ 2 → |(diagProj c).2 - v.1.2| ≤ 2 →
        K.interface c = H.interface.1 c)
    (x : {x // interfaceKeepOver U hn M P root x})
    (p : U.family.Plaquette (interfacePhysicalContactWorld U hn M))
    (hp : p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M) x.1) :
    ∃ p' ∈ U.family.carrier none
        (U.planarLabelLift n Θ₁ Θ₂ hn M P hconn hMP root height htrivial x).1,
      (p ∈ interfacePhysicalContactFaces U hn M hM K.periodicInterface ↔
        p' ∈ interfacePerturbedPlanarContactFaces U.family H.interface.1) ∧
      (p ∈ interfacePhysicalContactFaces U hn M hM φ ↔
        p' ∈ interfacePerturbedPlanarContactFaces U.family ψ.spin) := by
  obtain ⟨d, hd, hPc⟩ := interfaceKeep_planarCarrier_eq U hn M P hconn hMP root height htrivial x
  obtain ⟨b₁, hb₁, hproj⟩ := interfaceLifted_exists_bond U hn M x.1 p hp
  have hmem : interfaceTranslateBond
      (matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) d) b₁ ∈
      {b | ∃ p' ∈ U.family.carrier none
        (U.planarLabelLift n Θ₁ Θ₂ hn M P hconn hMP root height htrivial x).1,
        U.family.planarPlaquetteEquiv p' = b} := by
    rw [hPc]
    exact ⟨b₁, hb₁, rfl⟩
  obtain ⟨p', hp'c, hp'e⟩ := hmem
  exact ⟨p', hp'c, interfaceCarrier_status_core U hn M hM P root K H href hagree x.1 d
    (fun u hu => hd u hu) p p' b₁ hb₁ hproj.symm hp'e⟩

/-- **Backward face matching for one retained label**: every plaquette of the carrier of the planar image of `x`
has a partner in the carrier of `x` with the same contact status. -/
theorem interfaceCarrierFaces_bwd (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hMP : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M))
    (root : P.liftSupport) (height : ℤ) (htrivial : P.componentStabilizer root = ⊥)
    (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) {ψ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory ψ) (href : ψ.spin = φ.1)
    (hagree : ∀ c : Cube, ∀ v ∈ P.liftComponent root,
      |(diagProj c).1 - v.1.1| ≤ 2 → |(diagProj c).2 - v.1.2| ≤ 2 →
        K.interface c = H.interface.1 c)
    (x : {x // interfaceKeepOver U hn M P root x})
    (p' : U.family.Plaquette none)
    (hp' : p' ∈ U.family.carrier none
      (U.planarLabelLift n Θ₁ Θ₂ hn M P hconn hMP root height htrivial x).1) :
    ∃ p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M) x.1,
      (p ∈ interfacePhysicalContactFaces U hn M hM K.periodicInterface ↔
        p' ∈ interfacePerturbedPlanarContactFaces U.family H.interface.1) ∧
      (p ∈ interfacePhysicalContactFaces U hn M hM φ ↔
        p' ∈ interfacePerturbedPlanarContactFaces U.family ψ.spin) := by
  obtain ⟨d, hd, hPc⟩ := interfaceKeep_planarCarrier_eq U hn M P hconn hMP root height htrivial x
  have hmem : U.family.planarPlaquetteEquiv p' ∈
      {b | ∃ p' ∈ U.family.carrier none
        (U.planarLabelLift n Θ₁ Θ₂ hn M P hconn hMP root height htrivial x).1,
        U.family.planarPlaquetteEquiv p' = b} := ⟨p', hp', rfl⟩
  rw [hPc] at hmem
  obtain ⟨b₁, hb₁, hb₁e⟩ := hmem
  obtain ⟨p, hpc, hpe⟩ := interfaceLifted_exists_plaquette U hn M x.1 b₁ hb₁
  exact ⟨p, hpc, interfaceCarrier_status_core U hn M hM P root K H href hagree x.1 d
    (fun u hu => hd u hu) p p' b₁ hb₁ hpe hb₁e⟩

/-- **`InterfaceCarrierFaceCorrespondence` from the pointwise agreement of the interfaces** (PROVEN UNDER
FURTHER ASSUMPTIONS: `hagree`, the agreement of `K.interface` and `H.interface` on the cubes within diagonal
distance two of `P.liftComponent root`, and `href : ψ.spin = φ.1`; both are discharged for the planar lift of
a window history by `interfaceCopyChart_agree`).  The carrier of the planar image is the period translate of
the connected lift of the carrier (`interfaceKeep_planarCarrier_eq`), so every carrier face has a partner of
the same contact status (`interfaceCarrier_status_core`). -/
theorem interfaceCarrierFaceCorrespondence_of_agree (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hMP : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M))
    (root : P.liftSupport) (height : ℤ) (htrivial : P.componentStabilizer root = ⊥)
    (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) {ψ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory ψ) (href : ψ.spin = φ.1)
    (hagree : ∀ c : Cube, ∀ v ∈ P.liftComponent root,
      |(diagProj c).1 - v.1.1| ≤ 2 → |(diagProj c).2 - v.1.2| ≤ 2 →
        K.interface c = H.interface.1 c) :
    InterfaceCarrierFaceCorrespondence U hn M hM P hconn hMP root height htrivial K H :=
  ⟨fun x p hp => interfaceCarrierFaces_fwd U hn M hM P hconn hMP root height htrivial K H href
      hagree x p hp,
    fun x p' hp' => interfaceCarrierFaces_bwd U hn M hM P hconn hMP root height htrivial K H href
      hagree x p' hp'⟩

/-- **The face-level correspondence for an arbitrary retained-label predicate over the pattern.**  Let `keep` be a
predicate on the labels of the physical sector all of whose labels lie over the lifted component
(`hkeep`; for the consumer's `interfacePerturbedRetainClosedContactInWindow` this is the statement that the
closure of the projected carrier lies in the window pattern `P`).  Then the image of `keep` under the planar
label lift is a retained-label predicate on the plane for which the faces of the carriers correspond, with
mass and coefficient preserved (PROVEN UNDER FURTHER ASSUMPTIONS: `hkeep`, `hagree`, `href`). -/
theorem interfaceLabelFaceCorrespondence_of_keep (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hMP : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M))
    (root : P.liftSupport) (height : ℤ) (htrivial : P.componentStabilizer root = ⊥)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (hkeep : ∀ x, keep x → interfaceKeepOver U hn M P root x)
    (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) {ψ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory ψ) (href : ψ.spin = φ.1)
    (hagree : ∀ c : Cube, ∀ v ∈ P.liftComponent root,
      |(diagProj c).1 - v.1.1| ≤ 2 → |(diagProj c).2 - v.1.2| ≤ 2 →
        K.interface c = H.interface.1 c) :
    InterfaceLabelFaceCorrespondence U hn M hM keep
      (fun x' => x' ∈ Set.range (fun x : {x // keep x} =>
        (U.planarLabelLift n Θ₁ Θ₂ hn M P hconn hMP root height htrivial
          ⟨x.1, hkeep x.1 x.2⟩).1)) K H := by
  let f : {x // keep x} → U.family.Label none := fun x =>
    (U.planarLabelLift n Θ₁ Θ₂ hn M P hconn hMP root height htrivial ⟨x.1, hkeep x.1 x.2⟩).1
  have hf : Function.Injective f := by
    intro a b h
    have hab := (U.planarLabelLift n Θ₁ Θ₂ hn M P hconn hMP root height htrivial).injective
      (Subtype.ext h)
    have hab' := congrArg Subtype.val hab
    exact Subtype.ext hab'
  refine ⟨Equiv.ofInjective f hf, fun x => ?_, fun x => ?_, fun x p hp => ?_, fun x p' hp' => ?_⟩
  · exact U.planarLabelLift_mass n Θ₁ Θ₂ hn M P hconn hMP root height htrivial ⟨x.1, hkeep x.1 x.2⟩
  · exact U.planarLabelLift_coefficient n Θ₁ Θ₂ hn M P hconn hMP root height htrivial
      ⟨x.1, hkeep x.1 x.2⟩
  · exact interfaceCarrierFaces_fwd U hn M hM P hconn hMP root height htrivial K H href hagree
      ⟨x.1, hkeep x.1 x.2⟩ p hp
  · exact interfaceCarrierFaces_bwd U hn M hM P hconn hMP root height htrivial K H href hagree
      ⟨x.1, hkeep x.1 x.2⟩ p' hp'

end Carrier

section Copy

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- **The copy reads the cube itself** as soon as no other cube of the sheet has the same image: the value of
the copied state at the image of `c` is the value of the lifted state at `c`. -/
theorem interfaceCopy_apply_of_unique {X Y : Type*} (π : X → Y) (f : Y → Bool) (S : Set X)
    (σ : LocalCopy.LiftedState π f S) (c : X) (huniq : ∀ c₀ ∈ S, π c₀ = π c → c₀ = c) :
    (LocalCopy.copy π f S σ).1 (π c) = σ.1 c := by
  by_cases hh : ∃ x ∈ S, π x = π c
  · simp only [LocalCopy.copy, hh, ↓reduceDIte]
    exact congrArg σ.1 (huniq _ (Classical.choose_spec hh).1 (Classical.choose_spec hh).2)
  · have hc : c ∉ S := fun hc => hh ⟨c, hc, rfl⟩
    simp only [LocalCopy.copy, hh, ↓reduceDIte]
    exact (σ.2 c hc).symm

/-- **Distinct periodic translates of a bounded region are far apart** (`diagonalPeriods_small`): two cubes
with the same image in the cylinder and diagonal projections within `K`, `2 K < n`, coordinatewise,
coincide. -/
theorem interfaceCopy_unique_of_diam (K : ℤ) (hK : 2 * K < ((n : ℕ) : ℤ)) (c c₀ : Cube)
    (h1 : |(diagProj c).1 - (diagProj c₀).1| ≤ K) (h2 : |(diagProj c).2 - (diagProj c₀).2| ≤ K)
    (hq : (QuotientAddGroup.mk c₀ : Cube ⧸ physicalLattice n Θ₁ Θ₂) = QuotientAddGroup.mk c) :
    c₀ = c := by
  obtain ⟨p, hp⟩ := QuotientAddGroup.eq.mp hq
  have hc : c = c₀ + physicalPeriods n Θ₁ Θ₂ p := by
    rw [hp]; abel
  have hd := diagProj_add_physicalPeriods n Θ₁ Θ₂ c₀ p
  rw [← hc] at hd
  have e1 : (diagProj c).1 - (diagProj c₀).1 = (diagonalPeriods n Θ₁ Θ₂ p).1 := by
    rw [hd]; simp
  have e2 : (diagProj c).2 - (diagProj c₀).2 = (diagonalPeriods n Θ₁ Θ₂ p).2 := by
    rw [hd]; simp
  have hp0 := diagonalPeriods_small n Θ₁ Θ₂ K hK p (by rw [← e1]; exact h1) (by rw [← e2]; exact h2)
  rw [hp0, map_zero] at hc
  simpa using hc.symm

/-- **The copied history agrees with its planar copy near the lifted component** (`hagree` of
`interfaceCarrierFaceCorrespondence_of_agree`): `K.interface` is the copy through the sheet `S` of the planar
interface `H.interface`, and every cube whose diagonal projection is within distance two of `C` has diagonal
projection within `Kb + 2`, `2 (Kb + 2) < n`, of that of every cube of the sheet, so the copy reads it itself. -/
theorem interfaceCopyChart_agree {ψ : PlanarFootprintReference}
    (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) (H : InterfaceFinitePlanarHistory ψ)
    (S : Set Cube)
    (lifted : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (hlift : lifted.1 = H.interface.1)
    (hcopy : K.interface = fun c => (LocalCopy.copy
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S lifted).1 (QuotientAddGroup.mk c))
    (C : Set HexVertex) (Kb : ℤ) (hKb : 2 * (Kb + 2) < ((n : ℕ) : ℤ))
    (hdiam : ∀ v ∈ C, ∀ c₀ ∈ S, |v.1.1 - (diagProj c₀).1| ≤ Kb ∧ |v.1.2 - (diagProj c₀).2| ≤ Kb) :
    ∀ c : Cube, ∀ v ∈ C, |(diagProj c).1 - v.1.1| ≤ 2 → |(diagProj c).2 - v.1.2| ≤ 2 →
      K.interface c = H.interface.1 c := by
  intro c v hv h1 h2
  have huniq : ∀ c₀ ∈ S, (QuotientAddGroup.mk c₀ : Cube ⧸ physicalLattice n Θ₁ Θ₂) =
      QuotientAddGroup.mk c → c₀ = c := by
    intro c₀ hc₀ hq
    obtain ⟨d1, d2⟩ := hdiam v hv c₀ hc₀
    refine interfaceCopy_unique_of_diam (Kb + 2) hKb c c₀ ?_ ?_ hq
    · rw [abs_le] at h1 d1 ⊢
      constructor <;> linarith [h1.1, h1.2, d1.1, d1.2]
    · rw [abs_le] at h2 d2 ⊢
      constructor <;> linarith [h2.1, h2.2, d2.1, d2.2]
  rw [hcopy]
  exact (interfaceCopy_apply_of_unique _ _ S lifted c huniq).trans (congrFun hlift c)

end Copy

section Window

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- **The anchored history identification for window histories on the box chart, with the retained labels over
the lifted pattern component** (`lem:interface-perturbed-anchored-lifting` the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], part 4 the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`];
`InterfacePerturbedPlanarAnchoredHistoryIdentification`, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).  PROVEN UNDER FURTHER ASSUMPTIONS:
the premises are the source's smallness and the choices of the consumer: the enlargement covers the expanded
patterns (`hcover`), every face of the window is the quotient of a reference face based in the box (`hWbox`),
`P` is a connected partial matching contained in the tiling `M` with trivial stabilizer of the component of
`root` (`hMP`, `htrivial`: the embedded case `H_P = {0}`, Definition 3.27 [`def:interface-perturbation`]), and the lifted component lies within
diagonal distance `Kb`, `2 (Kb + 2) < n`, of every cube of the chart sheet (`hdiam`: the component has
diameter `O(r)` and the sheet is a box of width `O(r)`, `r <= c_* n`).  The retained labels are those over
`P` (`interfaceKeepOver`, `interfaceKeepPlaneOver`). -/
theorem interfacePerturbedPlanarAnchoredHistoryIdentification_of_box_carrier {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (hn3 : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hMP : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn3 M))
    (root : P.liftSupport) (height : ℤ) (htrivial : P.componentStabilizer root = ⊥)
    (visible : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) → Prop)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hθ₁ : c * (n : ℝ) ≤ Θ₁) (hθ₂ : c * (n : ℝ) ≤ Θ₂) (Lb Ub : Fin 3 → ℤ) (ω : ℤ) (hω0 : 0 ≤ ω)
    (hω : ∀ j, Ub j - Lb j ≤ ω) (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWbox : ∀ q ∈ W, ∃ r ∈ orientedReferenceFaces φ.1, r.1.1 ∈ planarHistory_cubeBox Lb Ub ∧
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r = q)
    (Kb : ℤ) (hKb : 2 * (Kb + 2) < ((n : ℕ) : ℤ))
    (hdiam : ∀ v ∈ P.liftComponent root, ∀ c₀ ∈
      (interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn).W,
      |v.1.1 - (diagProj c₀).1| ≤ Kb ∧ |v.1.2 - (diagProj c₀).2| ≤ Kb) :
    ∃ (retain : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ) → Prop)
      (e : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W ≃ {H // retain H})
      (observe : {H // retain H} → Finset (Finset (Finset
        (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)))),
      InterfacePerturbedPlanarAnchoredHistoryIdentification U hn3 M hM
        (interfaceKeepOver U hn3 M P root) enlarge W visible retain
        (interfaceKeepPlaneOver U P root) e observe := by
  refine interfacePerturbedPlanarAnchoredHistoryIdentification_of_box U hn3 M hM
    (interfaceKeepOver U hn3 M P root) (interfaceKeepPlaneOver U P root) visible c hc hc1 hθ₁ hθ₂
    Lb Ub ω hω0 hω hn enlarge hcover W hWbox (fun X => ?_)
  have hloc := interfaceWindowHistory_localized_box c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn enlarge hcover
    W hWbox X
  have hs : ∀ c', c' ∉ ((interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn).W :
      Set Cube) → (interfacePlanarHistoryLift
        (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1
        (interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn) hloc).interface.1 c' =
        (planarHistory_reference φ hφ).spin c' := fun c' hc' => interfaceLiftSpin_of_notMem hc'
  have hcopy := interfacePlanarHistoryLift_copy
    (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1
    (interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn) hloc hs
  exact interfaceLabelFaceCorrespondence_of_planarLift U hn3 M hM P hconn hMP root height htrivial _ _
    (interfaceCarrierFaceCorrespondence_of_agree U hn3 M hM P hconn hMP root height htrivial _ _ rfl
      (interfaceCopyChart_agree _ _ _ _ rfl hcopy (P.liftComponent root : Set HexVertex) Kb hKb
        (fun v hv c₀ hc₀ => hdiam v hv c₀ (Finset.mem_coe.mp hc₀))))

/-- **The anchored history identification for window histories with an arbitrary retained-label predicate over
the pattern** (the form for the consumer's `keep`, e.g. `interfacePerturbedRetainClosedContactInWindow`).  As
`interfacePerturbedPlanarAnchoredHistoryIdentification_of_box_carrier`, with `keep` any predicate whose labels
lie over the lifted component (`hkeep`) and the retained planar labels the image of `keep` under the planar
label lift.  PROVEN UNDER FURTHER ASSUMPTIONS: `hcover`, `hWbox`, `hMP`, `htrivial`, `hkeep`, `hdiam` (the
source's smallness `r <= c_* n` and the consumer's choice of `P`, `root`, `Lb`, `Ub`, `ω`). -/
theorem interfacePerturbedPlanarAnchoredHistoryIdentification_of_box_keep {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (hn3 : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hMP : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn3 M))
    (root : P.liftSupport) (height : ℤ) (htrivial : P.componentStabilizer root = ⊥)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn3 M) → Prop)
    (hkeep : ∀ x, keep x → interfaceKeepOver U hn3 M P root x)
    (visible : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) → Prop)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hθ₁ : c * (n : ℝ) ≤ Θ₁) (hθ₂ : c * (n : ℝ) ≤ Θ₂) (Lb Ub : Fin 3 → ℤ) (ω : ℤ) (hω0 : 0 ≤ ω)
    (hω : ∀ j, Ub j - Lb j ≤ ω) (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWbox : ∀ q ∈ W, ∃ r ∈ orientedReferenceFaces φ.1, r.1.1 ∈ planarHistory_cubeBox Lb Ub ∧
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r = q)
    (Kb : ℤ) (hKb : 2 * (Kb + 2) < ((n : ℕ) : ℤ))
    (hdiam : ∀ v ∈ P.liftComponent root, ∀ c₀ ∈
      (interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn).W,
      |v.1.1 - (diagProj c₀).1| ≤ Kb ∧ |v.1.2 - (diagProj c₀).2| ≤ Kb) :
    ∃ (keepPlane : U.family.Label none → Prop)
      (retain : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ) → Prop)
      (e : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W ≃ {H // retain H})
      (observe : {H // retain H} → Finset (Finset (Finset
        (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)))),
      InterfacePerturbedPlanarAnchoredHistoryIdentification U hn3 M hM keep enlarge W visible
        retain keepPlane e observe := by
  refine ⟨fun x' => x' ∈ Set.range (fun x : {x // keep x} =>
    (U.planarLabelLift n Θ₁ Θ₂ hn3 M P hconn hMP root height htrivial
      ⟨x.1, hkeep x.1 x.2⟩).1), ?_⟩
  refine interfacePerturbedPlanarAnchoredHistoryIdentification_of_box U hn3 M hM keep _ visible c hc
    hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn enlarge hcover W hWbox (fun X => ?_)
  have hloc := interfaceWindowHistory_localized_box c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn enlarge hcover
    W hWbox X
  have hs : ∀ c', c' ∉ ((interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn).W :
      Set Cube) → (interfacePlanarHistoryLift
        (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1
        (interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn) hloc).interface.1 c' =
        (planarHistory_reference φ hφ).spin c' := fun c' hc' => interfaceLiftSpin_of_notMem hc'
  have hcopy := interfacePlanarHistoryLift_copy
    (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1
    (interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn) hloc hs
  exact interfaceLabelFaceCorrespondence_of_keep U hn3 M hM P hconn hMP root height htrivial keep
    hkeep _ _ rfl
    (interfaceCopyChart_agree _ _ _ _ rfl hcopy (P.liftComponent root : Set HexVertex) Kb hKb
      (fun v hv c₀ hc₀ => hdiam v hv c₀ (Finset.mem_coe.mp hc₀)))

end Window

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `InterfaceCarrierFaces`

Source: `lem:interface-perturbed-anchored-lifting` part 4 (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], "Thus the transported history has the same contacts"), `def:interface-perturbation`
(Definition 3.27 [`def:interface-perturbation`]: for `H_P = {0}` the anchored labels over a lifted component are the finite planar labels, same
carrier, mass, coefficient), and `InterfacePerturbedPlanarAnchoredHistoryIdentification` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).

* `interfaceKeep_planarCarrier_eq` (PROVEN): for a retained torus label `x` over the pattern `P` (`interfaceKeepOver`)
 there is a diagonal period `d` with `translateHex d (projected carrier) ⊆ P.liftComponent root`, and the bonds of
 the carrier of the planar image `U.planarLabelLift x` are exactly the `g_M(d)`-translates of the connected lift of
 the carrier of `x`. Inputs: the field `planarLabelLift_carrier` of the perturbation and the splitting
 `T0 + g_M(d)` of the anchoring translation. No premise beyond the displayed ones; `height` is arbitrary.
* `interfacePhysicalContactFaces_mem_iff_of_lift` (PROVEN): a physical plaquette is a contact plaquette of a periodic
 surface `σ` iff `σ` disagrees across any covering bond of it.
* `interfaceCarrier_status_core`, `interfaceCarrierFaces_fwd`, `interfaceCarrierFaces_bwd` (PROVEN under
 `hagree` and `href: ψ.spin = φ.1`): a carrier plaquette of `x` and the planar plaquette at the corresponding
 translated bond have the same membership in the contact faces of the interface (`K` resp. `H`) and of the reference.
 `hagree`: `K.interface c = H.interface.1 c` whenever `|diagProj c - v| ≤ 2` coordinatewise for some `v` in
 `P.liftComponent root`.
* `interfaceCarrierFaceCorrespondence_of_agree` (PROVEN under `hagree`, `href`): `InterfaceCarrierFaceCorrespondence`.
* `interfaceLabelFaceCorrespondence_of_keep` (PROVEN under `hkeep`, `hagree`, `href`): for any retained-label predicate
 `keep` whose labels lie over `P` (`hkeep`), `InterfaceLabelFaceCorrespondence` with the image of `keep` under the
 planar label lift as retained planar labels.
* `interfaceCopy_apply_of_unique`, `interfaceCopy_unique_of_diam`, `interfaceCopyChart_agree` (PROVEN): if
 `K.interface` is the copy through a sheet `S` of the planar interface and every cube of `S` has diagonal
 projection within `Kb` (coordinatewise) of every vertex of `C`, with `2 (Kb + 2) < n`, then `hagree` holds for `C`.
 The proof is `diagonalPeriods_small`: two cubes with the same image in the cylinder and nearby diagonal
 projections coincide, so the copy reads the cube itself.
* `interfacePerturbedPlanarAnchoredHistoryIdentification_of_box_carrier` (PROVEN UNDER FURTHER ASSUMPTIONS) and
 `interfacePerturbedPlanarAnchoredHistoryIdentification_of_box_keep` (PROVEN UNDER FURTHER ASSUMPTIONS): the full
 `InterfacePerturbedPlanarAnchoredHistoryIdentification` for every window history on the box chart
 `interfaceWindowBoxChart`. Quantifier order: perturbation `U`, torus (`n, Θ₁, Θ₂`, `hn3`, `M`, `hM`), the pattern
 `P` with `hconn`, `hMP`, `root`, `height`, `htrivial`, (`keep`, `hkeep`), `visible`, the chart constants
 `c, hc, hc1, hθ₁, hθ₂, Lb, Ub, ω, hω0, hω, hn` (`4 ω + 16 < c n`: the source's `r ≤ c_* n`), `enlarge` with `hcover`,
 the window `W` with `hWbox`, `Kb, hKb` (`2 (Kb + 2) < n`) and `hdiam`; then `∃ retain e observe`. The consumer
 discharges: `hcover` (the `cover` field of `InterfaceEnlargementProps`), `hWbox` (every face of the window is
 the quotient of a reference face of `φ` whose base cube lies in the coordinate box `[Lb, Ub]`; the box is the
 coordinate hull of the reference faces over the lift of the ball `B(o, r)`, of width `O(r)` since the monotone
 reference is Lipschitz), `hkeep` (the closure of the projected carrier lies in the window pattern `P`, so the
 carrier projection lies in one lifted component of `P`), `hdiam` (the lifted component has diameter `O(r)` and the
 sheet is a box of width `O(r)`), and `hMP`, `htrivial`, `hconn` (the embedded case `H_P = {0}`, Definition 3.27 [`def:interface-perturbation`]).
 `retain` is the range of `interfacePlanarHistoryLift`; that it is the source's planar window class (surjectivity of
 the lift) is NOT proved here.
-/
