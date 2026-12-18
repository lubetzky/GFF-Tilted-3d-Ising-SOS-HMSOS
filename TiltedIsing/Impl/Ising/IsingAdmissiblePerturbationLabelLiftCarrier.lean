-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLabelLift

import Mathlib.Tactic

/-!
# The anchored carriers of corresponding labels

`prop:ising-admissible-perturbation#lift-compatibility` (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]): after both matchings are re-anchored to the same root height, the lifted 3D
carrier of the copied label is the lifted carrier of the original label translated by the
period-map image of an element of the stabilizer `H_P`, on which the two period maps agree.
The connected lift of the copied carrier is identified with the copied connected lift by walking
in the two covering graphs; two connected lifts of one carrier differ by a period, and a period
which moves `P̃` into itself lies in `H_P`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder

noncomputable section

theorem interfaceTranslateBondSet_comp (a b : Cube) (A : Set Bond) :
    interfaceTranslateBondSet a (interfaceTranslateBondSet b A) =
      interfaceTranslateBondSet (b + a) A := by
  ext c
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨d, hd, by rw [interfaceTranslateBond_add]⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨_, ⟨d, hd, rfl⟩, by rw [interfaceTranslateBond_add]⟩

theorem interfaceTranslateBond_comm (a b : Cube) (c : Bond) :
    interfaceTranslateBond a (interfaceTranslateBond b c) =
      interfaceTranslateBond b (interfaceTranslateBond a c) := by
  rw [interfaceTranslateBond_add, interfaceTranslateBond_add, add_comm]

section Carrier

variable {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
  (M N : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
  (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
  (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
  (hM : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M))
  (hN : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn N)) (root : P.liftSupport)

/-- A `W`-face over the carrier of `x` is copied to a face over the carrier of the copy. -/
theorem copied_face_mem (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) {b : Bond}
    (hbW : IsWBond (P.liftComponent root) b)
    (hbN : interfaceCylinderPlaquetteProjection (sectorOf hn M) b ∈
      labelCarrierN (sectorOf hn M) x.1) :
    interfaceCylinderPlaquetteProjection (sectorOf hn N)
        (interfaceTranslateBond (isingLiftShift hn M N P root) b) ∈
      labelCarrierN (sectorOf hn N) (isingLabelLift hn M N P hconn hM hN root x).1 := by
  let R : ContourTransferRegion (sectorLattice (sectorOf hn M)) (sectorLattice (sectorOf hn N)) :=
    patternTransferRegion n Θ₁ Θ₂ hn M N P hconn hM hN root
  obtain ⟨q, hq, hbq⟩ := (mem_labelCarrierN_iff _ x.1 _).mp hbN
  have hq' : project (sectorLattice (sectorOf hn M)) b = q := iota_injective _ hbq
  apply (mem_labelCarrierN_iff _ _ _).mpr
  refine ⟨transferPlaquette R.W (sectorLattice (sectorOf hn M)) (sectorLattice (sectorOf hn N))
    (isingLiftShift hn M N P root) q, ?_, ?_⟩
  · exact (ContourTransferRegion.mem_copyTuple_carrier (S₁ := sectorOf hn M)
      (S₂ := sectorOf hn N) R (isingLiftShift hn M N P root)
      (isingLiftShift_vertical hn M N P root) x.1.1 (overPattern_clusterHasWLift hn M x) _).mpr
      ⟨q, hq, rfl⟩
  · rw [← hq', R.transferPlaquette_eq hbW]
    rfl

include hconn hM hN in
/-- For `W`-faces, equality of projections is the same on both cylinders. -/
theorem copied_face_proj_iff {b b' : Bond} (hbW : IsWBond (P.liftComponent root) b)
    (hb'W : IsWBond (P.liftComponent root) b') :
    interfaceCylinderPlaquetteProjection (sectorOf hn N)
        (interfaceTranslateBond (isingLiftShift hn M N P root) b) =
      interfaceCylinderPlaquetteProjection (sectorOf hn N)
        (interfaceTranslateBond (isingLiftShift hn M N P root) b') ↔
      interfaceCylinderPlaquetteProjection (sectorOf hn M) b =
        interfaceCylinderPlaquetteProjection (sectorOf hn M) b' := by
  let R : ContourTransferRegion (sectorLattice (sectorOf hn M)) (sectorLattice (sectorOf hn N)) :=
    patternTransferRegion n Θ₁ Θ₂ hn M N P hconn hM hN root
  constructor
  · intro h
    have h' : transferPlaquette R.W (sectorLattice (sectorOf hn M))
          (sectorLattice (sectorOf hn N)) (isingLiftShift hn M N P root)
          (project (sectorLattice (sectorOf hn M)) b) =
        transferPlaquette R.W (sectorLattice (sectorOf hn M))
          (sectorLattice (sectorOf hn N)) (isingLiftShift hn M N P root)
          (project (sectorLattice (sectorOf hn M)) b') := by
      rw [R.transferPlaquette_eq hbW, R.transferPlaquette_eq hb'W]
      exact iota_injective (sectorOf hn N) h
    have := R.transferPlaquette_injective hbW hb'W _ h'
    exact congrArg (isingEffectiveContourSectorPlaquetteEquiv (sectorOf hn M)) this
  · intro h
    have h' : project (sectorLattice (sectorOf hn M)) b =
        project (sectorLattice (sectorOf hn M)) b' := iota_injective _ h
    have := congrArg (transferPlaquette R.W (sectorLattice (sectorOf hn M))
      (sectorLattice (sectorOf hn N)) (isingLiftShift hn M N P root)) h'
    rw [R.transferPlaquette_eq hbW, R.transferPlaquette_eq hb'W] at this
    exact congrArg (isingEffectiveContourSectorPlaquetteEquiv (sectorOf hn N)) this

/-- The connected lift of the copied carrier, rooted at the copy of a face of the
`W`-translate of the original lift, is the copy of that translate. -/
theorem copied_connectedLift (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root)
    (g : Cube) (hg : g ∈ (sectorOf hn M).periodLattice)
    (rt : InterfaceCylinderLiftRoot (sectorOf hn M) (labelCarrierN (sectorOf hn M) x.1))
    (hW : ∀ b ∈ interfaceConnectedCarrierLift (sectorOf hn M)
      (labelCarrierN (sectorOf hn M) x.1) rt,
        IsWBond (P.liftComponent root) (interfaceTranslateBond g b))
    (hrt₁ : interfaceCylinderPlaquetteProjection (sectorOf hn N)
        (interfaceTranslateBond (isingLiftShift hn M N P root) (interfaceTranslateBond g rt.val)) ∈
      labelCarrierN (sectorOf hn N) (isingLabelLift hn M N P hconn hM hN root x).1) :
    interfaceConnectedCarrierLift (sectorOf hn N)
        (labelCarrierN (sectorOf hn N) (isingLabelLift hn M N P hconn hM hN root x).1)
        ⟨interfaceTranslateBond (isingLiftShift hn M N P root) (interfaceTranslateBond g rt.val),
          hrt₁⟩ =
      interfaceTranslateBondSet (isingLiftShift hn M N P root)
        (interfaceTranslateBondSet g (interfaceConnectedCarrierLift (sectorOf hn M)
          (labelCarrierN (sectorOf hn M) x.1) rt)) := by
  let R : ContourTransferRegion (sectorLattice (sectorOf hn M)) (sectorLattice (sectorOf hn N)) :=
    patternTransferRegion n Θ₁ Θ₂ hn M N P hconn hM hN root
  let t := isingLiftShift hn M N P root
  have ht : diagProj t = 0 := isingLiftShift_vertical hn M N P root
  let SM := sectorOf hn M
  let SN := sectorOf hn N
  let NX := labelCarrierN SM x.1
  let NY := labelCarrierN SN (isingLabelLift hn M N P hconn hM hN root x).1
  let rt₁ : InterfaceCylinderLiftRoot SM NX := ⟨interfaceTranslateBond g rt.val, by
    rw [interfaceCylinderPlaquetteProjection_translate SM hg]
    exact rt.property⟩
  have hGX : interfaceTranslateBondSet g (interfaceConnectedCarrierLift SM NX rt) =
      interfaceConnectedCarrierLift SM NX rt₁ :=
    (interfaceConnectedCarrierLift_translate SM NX hg rt).symm
  have hGXW : ∀ b ∈ interfaceConnectedCarrierLift SM NX rt₁, IsWBond (P.liftComponent root) b := by
    intro b hb
    rw [← hGX] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact hW a ha
  change interfaceConnectedCarrierLift SN NY _ =
    interfaceTranslateBondSet t (interfaceTranslateBondSet g (interfaceConnectedCarrierLift SM NX rt))
  rw [hGX]
  ext c
  constructor
  · -- walks in the copied cover come from walks in the original cover
    rintro ⟨hcN, hreach⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    suffices IsWBond (P.liftComponent root) c ∧
        interfaceTranslateBond (-t) c ∈ interfaceConnectedCarrierLift SM NX rt₁ by
      exact ⟨_, this.2, by rw [interfaceTranslateBond_add, neg_add_cancel,
        interfaceTranslateBond_zero]⟩
    clear hcN
    induction hreach with
    | refl =>
        refine ⟨(hGXW _ ⟨rt₁.property, SimpleGraph.Reachable.refl _⟩).vertical ht, ?_⟩
        rw [interfaceTranslateBond_neg_cancel]
        exact ⟨rt₁.property, SimpleGraph.Reachable.refl _⟩
    | @tail a c' _ hstep ih =>
        obtain ⟨haW, ha⟩ := ih
        obtain ⟨-, hc'N, hne, hadj⟩ := hstep
        obtain ⟨q', hq', hc'q'⟩ := (mem_labelCarrierN_iff _ _ _).mp hc'N
        obtain ⟨q, hq, rfl⟩ := (ContourTransferRegion.mem_copyTuple_carrier (S₁ := SM) (S₂ := SN)
          R t ht x.1.1 (overPattern_clusterHasWLift hn M x) q').mp hq'
        obtain ⟨hwq, hwqW⟩ := wLiftBond_spec (W := R.W) (overPattern_clusterHasWLift hn M x q hq)
        have hc'proj : interfaceCylinderPlaquetteProjection SN c' =
            interfaceCylinderPlaquetteProjection SN
              (interfaceTranslateBond t (wLiftBond R.W q)) := by
          rw [hc'q']
          change _ = isingEffectiveContourSectorPlaquetteEquiv SN
            (project (sectorLattice SN) (interfaceTranslateBond t (wLiftBond R.W q)))
          rw [← R.transferPlaquette_eq hwqW, hwq]
        obtain ⟨y, hy, hc'y⟩ := interfaceProjection_eq_iff_translate.mp hc'proj
        have hmeet := R.adj_meets haW (Or.inl hadj) (hwqW.vertical ht) (Or.inr hy) hc'y
        rw [hc'y] at hmeet
        obtain ⟨hc'W, hy₁⟩ := R.translate_wbond (hwqW.vertical ht) (Or.inr hy) hmeet
        have hyM : y ∈ sectorLattice SM := hy₁.mpr hy
        rw [← hc'y] at hc'W
        refine ⟨hc'W, ?_⟩
        have hback : interfaceTranslateBond (-t) c' = interfaceTranslateBond y (wLiftBond R.W q) := by
          rw [hc'y, interfaceTranslateBond_comm, interfaceTranslateBond_neg_cancel]
        obtain ⟨haN, hareach⟩ := ha
        have hc'NX : interfaceCylinderPlaquetteProjection SM (interfaceTranslateBond (-t) c') ∈ NX := by
          rw [hback, interfaceCylinderPlaquetteProjection_translate SM hyM]
          apply (mem_labelCarrierN_iff _ _ _).mpr
          exact ⟨q, hq, by rw [interfaceProjection_eq_iota, hwq]⟩
        refine ⟨hc'NX, hareach.trans (SimpleGraph.Adj.reachable ?_)⟩
        refine ⟨haN, hc'NX, ?_, plaquetteAdj_interfaceTranslate (-t) hadj⟩
        intro heq
        apply hne
        have haW' : IsWBond (P.liftComponent root) (interfaceTranslateBond (-t) a) :=
          haW.vertical (by rw [show diagProj (-t) = -diagProj t by
            simp [diagProj]; constructor <;> ring, ht, neg_zero])
        have hc'W' : IsWBond (P.liftComponent root) (interfaceTranslateBond (-t) c') :=
          hc'W.vertical (by rw [show diagProj (-t) = -diagProj t by
            simp [diagProj]; constructor <;> ring, ht, neg_zero])
        have := (copied_face_proj_iff hn M N P hconn hM hN root haW' hc'W').mpr heq
        rwa [interfaceTranslateBond_comm, interfaceTranslateBond_neg_cancel,
          interfaceTranslateBond_comm, interfaceTranslateBond_neg_cancel] at this
  · -- walks in the original cover are copied
    rintro ⟨a, ha, rfl⟩
    obtain ⟨haN, hreach⟩ := ha
    have haW := hGXW a ⟨haN, hreach⟩
    refine ⟨copied_face_mem hn M N P hconn hM hN root x haW haN, ?_⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach ⊢
    induction hreach with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c' hrb hstep ih =>
        have hbmem : b ∈ interfaceConnectedCarrierLift SM NX rt₁ :=
          ⟨hstep.1, (SimpleGraph.reachable_iff_reflTransGen _ _).mpr hrb⟩
        have hbW := hGXW b hbmem
        have hc'W := hGXW c' ⟨hstep.2.1,
          ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr hrb).trans hstep.reachable⟩
        refine Relation.ReflTransGen.tail (ih hstep.1 hbW) ?_
        refine ⟨copied_face_mem hn M N P hconn hM hN root x hbW hstep.1,
          copied_face_mem hn M N P hconn hM hN root x hc'W hstep.2.1, ?_,
          plaquetteAdj_interfaceTranslate t hstep.2.2.2⟩
        intro heq
        exact hstep.2.2.1 ((copied_face_proj_iff hn M N P hconn hM hN root hbW hc'W).mp heq)

/-- **Carrier compatibility of the label correspondence** (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). After re-anchoring both matchings at the same root height, the anchored lifted
carrier of the copied label is the anchored lifted carrier of the original label translated by
the period-map image of an element of `H_P`, on which the two period maps agree. -/
theorem isingLabelLift_carrier (height : ℤ) (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    ∃ h : P.componentStabilizer root,
      interfaceAnchoredLiftedLabelCarrier isingEffectiveInterfaceContactFamily (Equiv.refl _)
          (fun _ => Equiv.refl _) n Θ₁ Θ₂ hn N P root height
          (isingLabelLift hn M N P hconn hM hN root x) =
        interfaceTranslateBondSet
          (matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) h.val)
          (interfaceAnchoredLiftedLabelCarrier isingEffectiveInterfaceContactFamily
            (Equiv.refl _) (fun _ => Equiv.refl _) n Θ₁ Θ₂ hn M P root height x) ∧
      matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) h.val =
        matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn N) h.val := by
  classical
  let PM := honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M
  let PN := honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn N
  let y := isingLabelLift hn M N P hconn hM hN root x
  let SM := sectorOf hn M
  let SN := sectorOf hn N
  let W := P.liftComponent root
  let dx := Classical.choose x.2
  let dy := Classical.choose y.2
  have hdx := Classical.choose_spec x.2
  have hdy := Classical.choose_spec y.2
  let gx := matchingPeriodHom PM dx
  let gy := matchingPeriodHom PN dy
  let t := isingLiftShift hn M N P root
  let CX := interfaceConnectedCarrierLift SM (labelCarrierN SM x.1) (labelRoot SM x.1)
  let CY := interfaceConnectedCarrierLift SN (labelCarrierN SN y.1) (labelRoot SN y.1)
  have hWx : ∀ b ∈ CX, IsWBond W (interfaceTranslateBond gx b) :=
    overPattern_lift_wbond hn M x.1 dx hdx _ (projectedCarrier_eq _ _)
  have hWy : ∀ b ∈ CY, IsWBond W (interfaceTranslateBond gy b) :=
    overPattern_lift_wbond hn N y.1 dy hdy _ (projectedCarrier_eq _ _)
  let rt := labelRoot SM x.1
  have hrtX : rt.val ∈ CX := ⟨rt.property, SimpleGraph.Reachable.refl _⟩
  have hr₁W : IsWBond W (interfaceTranslateBond gx rt.val) := hWx _ hrtX
  have hgx : gx ∈ SM.periodLattice := sectorOf_periodLattice_mem hn M dx
  have hr₁N : interfaceCylinderPlaquetteProjection SM (interfaceTranslateBond gx rt.val) ∈
      labelCarrierN SM x.1 := by
    rw [interfaceCylinderPlaquetteProjection_translate SM hgx]
    exact rt.property
  have hrt₁ := copied_face_mem hn M N P hconn hM hN root x hr₁W hr₁N
  have hA := copied_connectedLift hn M N P hconn hM hN root x gx hgx rt hWx hrt₁
  obtain ⟨z, hz, hCY⟩ := interfaceConnectedCarrierLift_unique_up_to_period_of_connected SN
    (labelCarrierN SN y.1) (labelCarrierN_connected SN y.1) ⟨_, hrt₁⟩ (labelRoot SN y.1)
  obtain ⟨ez, hez⟩ : ∃ ez : diagonalLattice n Θ₁ Θ₂, matchingPeriodHom PN ez = z :=
    AddMonoidHom.mem_range.mp hz
  -- the stabilizer element
  obtain ⟨u, hu⟩ := projectedPlaquetteTriangles_nonempty (interfaceTranslateBond gx rt.val)
  have huW : u ∈ W := hr₁W u hu
  have hc₀ : interfaceTranslateBond z (interfaceTranslateBond t (interfaceTranslateBond gx rt.val))
      ∈ CY := by
    change _ ∈ interfaceConnectedCarrierLift SN (labelCarrierN SN y.1) (labelRoot SN y.1)
    rw [hCY]
    refine ⟨_, ?_, rfl⟩
    exact ⟨hrt₁, SimpleGraph.Reachable.refl _⟩
  have hc₀W := hWy _ hc₀
  have hmove : translateHex (dy.val + ez.val) u ∈ W := by
    apply hc₀W
    rw [mem_projectedPlaquetteTriangles_translate]
    refine ⟨_, ?_, by
      rw [diagProj_matchingPeriodHom, interfaceTranslateHex_add]⟩
    rw [mem_projectedPlaquetteTriangles_translate]
    refine ⟨_, ?_, by rw [← hez, diagProj_matchingPeriodHom]⟩
    rw [mem_projectedPlaquetteTriangles_translate]
    exact ⟨u, hu, by rw [isingLiftShift_vertical, translateHex_zero']⟩
  have hH : (dy + ez) ∈ P.componentStabilizer root :=
    mem_componentStabilizer_of_meet P root (dy + ez).2 huW hmove
  have hstab := periodMapStabilizer P hconn PM PN hM hN root ⟨dy + ez, hH⟩
  refine ⟨⟨dy + ez, hH⟩, ?_, hstab⟩
  have hhom : matchingPeriodHom PM (dy + ez) = gy + z := by
    rw [hstab, map_add, hez]
  show interfaceTranslateBondSet (interfaceAnchoredPeriodTranslation PN root.val.1 height dy) CY =
    interfaceTranslateBondSet (matchingPeriodHom PM (dy + ez))
      (interfaceTranslateBondSet (interfaceAnchoredPeriodTranslation PM root.val.1 height dx) CX)
  have hCY' : CY = interfaceTranslateBondSet z (interfaceTranslateBondSet t
      (interfaceTranslateBondSet gx CX)) := by
    change interfaceConnectedCarrierLift SN (labelCarrierN SN y.1) (labelRoot SN y.1) = _
    rw [hCY]
    change interfaceTranslateBondSet z _ = _
    rw [hA]
  rw [hCY', interfaceAnchoredPeriodTranslation_eq, interfaceAnchoredPeriodTranslation_eq, hhom]
  simp only [interfaceTranslateBondSet_comp]
  congr 1
  change gx + (matchingHeight PN root.val.1 - matchingHeight PM root.val.1) • ((1, 1, 1) : Cube) +
      z + ((height - matchingHeight PN root.val.1) • ((1, 1, 1) : Cube) + gy) =
    (height - matchingHeight PM root.val.1) • ((1, 1, 1) : Cube) + gx + (gy + z)
  have hsum : (matchingHeight PN root.val.1 - matchingHeight PM root.val.1) • ((1, 1, 1) : Cube) +
      (height - matchingHeight PN root.val.1) • ((1, 1, 1) : Cube) =
      (height - matchingHeight PM root.val.1) • ((1, 1, 1) : Cube) := by
    rw [← add_smul]
    congr 1
    ring
  rw [← hsum]
  abel

end Carrier

end
end TiltedIsing.Impl.Ising

end
