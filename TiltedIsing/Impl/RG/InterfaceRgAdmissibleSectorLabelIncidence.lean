-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorLabelEligibility

/-! # Reference incidences of anchored auxiliary labels -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

/-- The actual face over the black triangle `p`, after reanchoring the
reference at `p₀` to height `height` (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
def auxiliaryRootedReferenceFace {Λ : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching Λ)
    (p₀ : HexCoord) (height : ℤ) (p : HexCoord) : Bond :=
  let k := height - matchingHeight M p₀
  interfaceTranslateBond (k, k, k) (matchingFaceCube M p, M.val (blackVertex p))

/-- A common lifted pattern fixes every actual reference face after aligning
the initial height, including on a winding component (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryRootedReferenceFace_eq_on_component {Λ : AddSubgroup HexCoord}
    (M N : PeriodicHoneycombMatching Λ) (P : TorusPartialMatching Λ)
    (hM : P.ContainedIn M) (hN : P.ContainedIn N) (root : P.liftSupport) (height : ℤ)
    (p : HexCoord) (hp : blackVertex p ∈ P.liftComponent root) :
    auxiliaryRootedReferenceFace M root.val.1 height p = auxiliaryRootedReferenceFace N root.val.1 height p := by
  have hh := P.height_difference_on_component M N hM hN root hp
  change matchingHeight M root.val.1 - matchingHeight N root.val.1 =
    matchingHeight M p - matchingHeight N p at hh
  obtain ⟨i, hi⟩ := hp.1
  have hor := (hM (blackVertex p) i hi).trans (hN (blackVertex p) i hi).symm
  have hcube : matchingCube p (matchingHeight M p) +
      (height - matchingHeight M root.val.1, height - matchingHeight M root.val.1,
        height - matchingHeight M root.val.1) =
    matchingCube p (matchingHeight N p) +
      (height - matchingHeight N root.val.1, height - matchingHeight N root.val.1,
        height - matchingHeight N root.val.1) := by
    ext <;> simp [matchingCube, Prod.add_def] <;> omega
  unfold auxiliaryRootedReferenceFace interfaceTranslateBond matchingFaceCube
  rw [← hor]
  exact Prod.ext (by simpa only [add_right_comm] using congrArg (· + _) hcube) rfl

private theorem auxiliaryRootedReferenceFace_periodic {Λ : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching Λ) (p₀ : HexCoord) (height : ℤ) (p : HexCoord) (d : Λ) :
    auxiliaryRootedReferenceFace M p₀ height (p + d.val) =
      interfaceTranslateBond (matchingPeriodHom M d) (auxiliaryRootedReferenceFace M p₀ height p) := by
  have hor : M.val (blackVertex (p + d.val)) = M.val (blackVertex p) :=
    M.choice_translate d d.property (blackVertex p)
  unfold auxiliaryRootedReferenceFace interfaceTranslateBond
  rw [hor, matchingFaceCube_translate M d p]
  exact Prod.ext (add_right_comm _ _ _) rfl

private theorem auxiliaryRootedReferenceFace_projection {Λ : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching Λ) (p₀ : HexCoord) (height : ℤ) (p : HexCoord) :
    blackVertex p ∈ projectedPlaquetteTriangles (auxiliaryRootedReferenceFace M p₀ height p) := by
  let k := height - matchingHeight M p₀
  have hd : diagProj (k, k, k) = 0 := by simp [diagProj]
  change _ ∈ (projectedPlaquetteTriangles (interfaceTranslateBond (k, k, k)
    (matchingFaceCube M p, M.val (blackVertex p))) : Set HexVertex)
  rw [projectedPlaquetteTriangles_translateBond, hd]
  refine ⟨blackVertex p, ?_, ?_⟩
  · simp [projectedPlaquetteTriangles, matchingFaceCube_edge]
  · simp [translateHex]

private theorem anchoredCarrier_projects_into_component {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport) (height : ℤ)
    (x : InterfaceLabelsOverPattern U.family
      (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))
      (U.projectedCarrier (some (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))))
      P root)
    {b' : Bond} (hb' : b' ∈ interfaceAnchoredLiftedLabelCarrier U.family U.sectorEquiv
      U.auxiliaryPlaquetteEquiv n a b hn M P root height x)
    {v : HexVertex} (hv : v ∈ projectedPlaquetteTriangles b') :
    v ∈ P.liftComponent root := by
  let m := honeycombTorusMatchingEquiv n a b hn M
  let d := Classical.choose x.property
  let t := interfaceAnchoredPeriodTranslation m root.val.1 height d
  obtain ⟨g, hg, rfl⟩ := hb'
  change v ∈ (projectedPlaquetteTriangles (interfaceTranslateBond t g) : Set HexVertex) at hv
  rw [projectedPlaquetteTriangles_translateBond, diagProj_anchoredPeriodTranslation] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  exact Classical.choose_spec x.property ⟨u, ⟨g, hg, hu⟩, rfl⟩

/-- The common-window copy preserves the projected black-triangle orbits
of the contact incidences in the anchored lift, including on winding windows.
The reference face here is the actual unit face at its matching height. -/
private theorem auxiliaryLabelLift_anchoredIncidenceOrbits_eq {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M N : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hconn : ((quotientHoneycomb (diagonalLattice n a b)).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn N))
    (root : P.liftSupport) (height : ℤ)
    (x : InterfaceLabelsOverPattern U.family
      (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))
      (U.projectedCarrier (some (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))))
      P root) :
    let y := U.labelLift n a b hn M N P hconn hM hN root height x
    let carrier := interfaceAnchoredLiftedLabelCarrier U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
    quotientHex (diagonalLattice n a b) '' {v | ∃ p,
      v = blackVertex p ∧ auxiliaryRootedReferenceFace (honeycombTorusMatchingEquiv n a b hn N)
        root.val.1 height p ∈ carrier n a b hn N P root height y} =
    quotientHex (diagonalLattice n a b) '' {v | ∃ p,
      v = blackVertex p ∧ auxiliaryRootedReferenceFace (honeycombTorusMatchingEquiv n a b hn M)
        root.val.1 height p ∈ carrier n a b hn M P root height x} := by
  intro y carrier
  let m := honeycombTorusMatchingEquiv n a b hn M
  let m' := honeycombTorusMatchingEquiv n a b hn N
  obtain ⟨d, hc, hd⟩ := U.labelLift_carrier n a b hn M N P hconn hM hN root height x
  change carrier n a b hn N P root height y =
    interfaceTranslateBondSet (matchingPeriodHom m d.val) (carrier n a b hn M P root height x) at hc
  have hshift (p : HexCoord) :
      auxiliaryRootedReferenceFace m' root.val.1 height p ∈ carrier n a b hn N P root height y ↔
        auxiliaryRootedReferenceFace m' root.val.1 height (p - d.val.val) ∈ carrier n a b hn M P root height x := by
    have hp := auxiliaryRootedReferenceFace_periodic m' root.val.1 height (p - d.val.val) d.val
    rw [sub_add_cancel, ← hd] at hp
    rw [hc, hp]
    constructor
    · rintro ⟨g, hg, he⟩
      exact (interfaceTranslateBond_injective _ he).symm ▸ hg
    · intro hg
      exact ⟨_, hg, rfl⟩
  ext q
  constructor
  · rintro ⟨_, ⟨p, rfl, hp⟩, rfl⟩
    have hv := anchoredCarrier_projects_into_component U hn N P root height y hp
      (auxiliaryRootedReferenceFace_projection m' root.val.1 height p)
    have hw : blackVertex (p - d.val.val) ∈ P.liftComponent root := by
      apply (d.property _).mp
      have he : translateHex d.val.val (blackVertex (p - d.val.val)) = blackVertex p :=
        Prod.ext (sub_add_cancel _ _) rfl
      rwa [he]
    have he := auxiliaryRootedReferenceFace_eq_on_component m m' P hM hN root height _ hw
    have hq : quotientHex (diagonalLattice n a b) (blackVertex (p - d.val.val)) =
        quotientHex (diagonalLattice n a b) (blackVertex p) := by
      apply (quotientHex_eq_iff _ _ _).mpr
      refine ⟨?_, rfl⟩
      change (p - d.val.val) - p ∈ _
      rw [show (p - d.val.val) - p = -d.val.val by abel]
      exact (diagonalLattice n a b).neg_mem d.val.property
    refine ⟨blackVertex (p - d.val.val), ⟨_, rfl, ?_⟩, hq⟩
    rw [he]
    exact (hshift p).mp hp
  · rintro ⟨_, ⟨p, rfl, hp⟩, rfl⟩
    have hv := anchoredCarrier_projects_into_component U hn M P root height x hp
      (auxiliaryRootedReferenceFace_projection m root.val.1 height p)
    have he := auxiliaryRootedReferenceFace_eq_on_component m m' P hM hN root height p hv
    refine ⟨blackVertex (p + d.val.val), ⟨_, rfl, (hshift _).mpr ?_⟩,
      quotientHex_translate_period d.val.property (blackVertex p)⟩
    rw [add_sub_cancel_right]
    exact he ▸ hp

private theorem auxiliaryReferenceSites_eq_lift_ncard {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (x : U.family.Label (some s)) :
    let S := U.sectorEquiv s
    let A := interfaceLiftedCarrierOf U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv (some s) x
    (auxiliaryReferenceMarkSites U s x).card =
      (quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂) '' {v | ∃ p,
        v = blackVertex p ∧ (matchingFaceCube S.planeMatching p,
          S.planeMatching.val (blackVertex p)) ∈ A}).ncard := by
  intro S A
  let Λ := diagonalLattice S.n S.Θ₁ S.Θ₂
  let ref := interfacePerturbedContactFaces U s (auxiliaryReference S)
  let sites := auxiliaryReferenceMarkSites U s x
  let orbit := (auxiliaryContactReferenceEquiv U s).trans (auxiliaryReferenceFaceOrbitEquiv S).symm
  let f (q : ↥ref) : QuotientHexVertex Λ := (orbit q, true)
  let Q := quotientHex Λ '' {v | ∃ p, v = blackVertex p ∧
    (matchingFaceCube S.planeMatching p, S.planeMatching.val (blackVertex p)) ∈ A}
  have hsites : sites ⊆ ref := Finset.inter_subset_left
  have hf : Function.Injective f := fun _ _ h => orbit.injective (congrArg Prod.fst h)
  have hf' (q : ↥ref) (p : HexCoord)
      (he : U.auxiliaryPlaquetteEquiv s q.val = auxiliaryMatchingFace S p) :
      f q = quotientHex Λ (blackVertex p) := by
    have ho : auxiliaryReferenceFaceOrbitEquiv S (QuotientAddGroup.mk p) =
        auxiliaryContactReferenceEquiv U s q := by
      apply Subtype.ext
      change auxiliaryMatchingFace S ((QuotientAddGroup.mk p : HexCoord ⧸ Λ).out) =
        U.auxiliaryPlaquetteEquiv s q.val
      rw [he]
      let u := (QuotientAddGroup.mk p : HexCoord ⧸ Λ).out
      have hd : u - p ∈ Λ := QuotientAddGroup.eq_iff_sub_mem.mp (QuotientAddGroup.out_eq' _)
      have hu : p + (u - p) = u := by abel
      change auxiliaryMatchingFace S u = auxiliaryMatchingFace S p
      exact (congrArg (auxiliaryMatchingFace S) hu.symm).trans
        (auxiliaryMatchingFace_periodic S p ⟨_, hd⟩)
    exact Prod.ext ((auxiliaryReferenceFaceOrbitEquiv S).symm_apply_eq.mpr ho.symm) rfl
  have hproj (q : U.family.Plaquette (some s)) :
      q ∈ U.family.carrier (some s) x ↔ ∃ b ∈ A,
        interfaceCylinderPlaquetteProjection S b = U.auxiliaryPlaquetteEquiv s q := by
    let N := (U.family.carrier (some s) x).map (U.auxiliaryPlaquetteEquiv s).toEmbedding
    have funfold : ∃ root : InterfaceCylinderLiftRoot S N, A = interfaceConnectedCarrierLift S N root :=
      ⟨_, rfl⟩
    obtain ⟨root, hr⟩ := funfold
    have hconn : ((interfaceCylinderPlaquetteGraph S).induce (N : Set _)).Connected := by
      let e : ((U.family.graph (some s)).induce (U.family.carrier (some s) x : Set _)) →g
          ((interfaceCylinderPlaquetteGraph S).induce (N : Set _)) :=
        { toFun := fun p => ⟨U.auxiliaryPlaquetteEquiv s p.val, Finset.mem_map_of_mem _ p.property⟩
          map_rel' := fun {a b} hab => (U.auxiliaryGraph_matches s a.val b.val).mp hab }
      apply (U.family.carrier_connected (some s) x).map e
      rintro ⟨p, hp⟩
      obtain ⟨q, hq, he⟩ := Finset.mem_map.mp hp
      exact ⟨⟨q, hq⟩, Subtype.ext he⟩
    rw [hr]
    constructor
    · intro hq
      exact interfaceConnectedCarrierLift_projects_onto S N hconn
        root (Finset.mem_map_of_mem _ hq)
    · rintro ⟨b, hb, he⟩
      obtain ⟨p, hp, hpq⟩ := Finset.mem_map.mp hb.1
      exact ((U.auxiliaryPlaquetteEquiv s).injective (hpq.trans he)) ▸ hp
  have hset : f '' (sites.subtype (· ∈ ref) : Set ↥ref) = Q := by
    ext v
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hm := (Finset.mem_inter.mp (Finset.mem_subtype.mp (Finset.mem_coe.mp hq)))
      obtain ⟨b, hb, hq⟩ := (hproj q.val).mp hm.2
      have hsurf := (auxiliaryContactFace_equiv_mem U s _ (auxiliaryReference_plaquettes_finite S) q.val).mp hm.1
      rw [← hq, auxiliaryInterfacePlaquettes_mem_projection_iff (auxiliaryReference_periodic S)] at hsurf
      have hpos := (orientedReferenceFace_positive_of_monotone (auxiliaryReference S)
        (auxiliaryReference_isMonotone S) (b, auxiliaryReference S b.1) ⟨hsurf, rfl⟩).2
      obtain ⟨p, hi, hcp⟩ := matchingSurface_face S.planeMatching b.1 b.2 hpos
      have hbond : (matchingFaceCube S.planeMatching p, S.planeMatching.val (blackVertex p)) = b :=
        Prod.ext hcp.symm hi
      refine ⟨blackVertex p, ⟨p, rfl, hbond.symm ▸ hb⟩, (hf' q p ?_).symm⟩
      rw [← hq, ← hbond]
      rfl
    · rintro ⟨_, ⟨p, rfl, hp⟩, rfl⟩
      let q := (auxiliaryContactReferenceEquiv U s).symm
        ⟨auxiliaryMatchingFace S p, auxiliaryMatchingFace_mem S p⟩
      have he : U.auxiliaryPlaquetteEquiv s q.val = auxiliaryMatchingFace S p :=
        congrArg Subtype.val ((auxiliaryContactReferenceEquiv U s).apply_symm_apply
          ⟨auxiliaryMatchingFace S p, auxiliaryMatchingFace_mem S p⟩)
      refine ⟨q, Finset.mem_coe.mpr (Finset.mem_subtype.mpr (Finset.mem_inter.mpr
        ⟨q.property, (hproj q.val).mpr ⟨_, hp, he.symm⟩⟩)), hf' q p he⟩
  change sites.card = Q.ncard
  rw [← hset, Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset,
    ← Finset.card_map (f := Function.Embedding.subtype (· ∈ ref)), Finset.subtype_map_of_mem hsites]

private theorem auxiliaryRootedReferenceFace_anchoredPeriod {Λ : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching Λ) (p₀ : HexCoord) (height : ℤ) (p : HexCoord) (d : Λ) :
    auxiliaryRootedReferenceFace M p₀ height (p + d.val) =
      interfaceTranslateBond (interfaceAnchoredPeriodTranslation M p₀ height d)
        (matchingFaceCube M p, M.val (blackVertex p)) := by
  have ht : interfaceAnchoredPeriodTranslation M p₀ height d =
      ((height - matchingHeight M p₀, height - matchingHeight M p₀,
        height - matchingHeight M p₀) : Cube) + matchingPeriodHom M d := by
    unfold interfaceAnchoredPeriodTranslation matchingFaceCube matchingCube
    ext <;> simp [Prod.add_def, Prod.sub_def] <;> ring
  rw [ht, auxiliaryRootedReferenceFace_periodic]
  unfold auxiliaryRootedReferenceFace interfaceTranslateBond
  simp only [add_assoc]

private theorem auxiliaryReferenceSites_eq_anchored_ncard {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport) (height : ℤ)
    (x : InterfaceLabelsOverPattern U.family
      (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))
      (U.projectedCarrier (some (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))))
      P root) :
    let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)
    let carrier := interfaceAnchoredLiftedLabelCarrier U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
    (auxiliaryReferenceMarkSites U s x.val).card =
    (quotientHex (diagonalLattice n a b) '' {v | ∃ p,
      v = blackVertex p ∧ auxiliaryRootedReferenceFace (honeycombTorusMatchingEquiv n a b hn M)
        root.val.1 height p ∈ carrier n a b hn M P root height x}).ncard := by
  intro s carrier
  let Λ := diagonalLattice n a b
  let m := honeycombTorusMatchingEquiv n a b hn M
  let A := interfaceLiftedCarrierOf U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv (some s) x.val
  let d := Classical.choose x.property
  let t := interfaceAnchoredPeriodTranslation m root.val.1 height d
  have hbase := auxiliaryReferenceSites_eq_lift_ncard U s x.val
  let count (S : InterfaceMatchingSector) :=
    (quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂) '' {v | ∃ p,
      v = blackVertex p ∧ (matchingFaceCube S.planeMatching p, S.planeMatching.val (blackVertex p)) ∈ A}).ncard
  change (auxiliaryReferenceMarkSites U s x.val).card = count (U.sectorEquiv s) at hbase
  have hs : U.sectorEquiv s = interfaceMatchingSectorOf n a b hn M := U.sectorEquiv.apply_symm_apply _
  rw [hs] at hbase
  rw [hbase]
  apply congrArg Set.ncard
  ext q
  change (q ∈ quotientHex Λ '' {v | ∃ p, v = blackVertex p ∧
      (matchingFaceCube m p, m.val (blackVertex p)) ∈ A}) ↔
    q ∈ quotientHex Λ '' {v | ∃ p, v = blackVertex p ∧
      auxiliaryRootedReferenceFace m root.val.1 height p ∈ interfaceTranslateBondSet t A}
  constructor
  · rintro ⟨_, ⟨p, rfl, hp⟩, rfl⟩
    refine ⟨blackVertex (p + d.val), ⟨_, rfl, ?_⟩,
      quotientHex_translate_period d.property (blackVertex p)⟩
    rw [auxiliaryRootedReferenceFace_anchoredPeriod]
    exact ⟨_, hp, rfl⟩
  · rintro ⟨_, ⟨p, rfl, hp⟩, rfl⟩
    have he := auxiliaryRootedReferenceFace_anchoredPeriod m root.val.1 height (p - d.val) d
    rw [sub_add_cancel] at he
    rw [he] at hp
    obtain ⟨g, hg, hge⟩ := hp
    have hq : quotientHex Λ (blackVertex (p - d.val)) = quotientHex Λ (blackVertex p) := by
      apply (quotientHex_eq_iff Λ _ _).mpr
      refine ⟨?_, rfl⟩
      change (p - d.val) - p ∈ Λ
      rw [show (p - d.val) - p = -d.val by abel]
      exact Λ.neg_mem d.property
    exact ⟨blackVertex (p - d.val), ⟨_, rfl, (interfaceTranslateBond_injective t hge).symm ▸ hg⟩, hq⟩

/-- The actual reference-site multiplicity of an anchored label is unchanged
under the common-pattern lift, so both cylinders use the same contact
denominator (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryLabelLift_referenceSites_card_eq {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M N : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hconn : ((quotientHoneycomb (diagonalLattice n a b)).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn N))
    (root : P.liftSupport) (height : ℤ)
    (x : InterfaceLabelsOverPattern U.family
      (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))
      (U.projectedCarrier (some (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))))
      P root) :
    let y := U.labelLift n a b hn M N P hconn hM hN root height x
    (auxiliaryReferenceMarkSites U (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn N)) y.val).card =
      (auxiliaryReferenceMarkSites U (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)) x.val).card := by
  intro y
  rw [auxiliaryReferenceSites_eq_anchored_ncard U hn M P root height x,
    auxiliaryReferenceSites_eq_anchored_ncard U hn N P root height y,
    auxiliaryLabelLift_anchoredIncidenceOrbits_eq U hn M N P hconn hM hN root height x]

end
end TiltedIsing.Impl.RG
