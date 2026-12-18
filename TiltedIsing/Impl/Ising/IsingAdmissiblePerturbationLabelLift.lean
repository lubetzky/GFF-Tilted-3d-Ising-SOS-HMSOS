-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationClusterCopy

import Mathlib.Tactic

/-!
# The label correspondence between two matchings containing a pattern

`prop:ising-admissible-perturbation#lift-compatibility` (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]): for a connected partial matching `P` contained in torus matchings `M` and `N`
and a component `P̃` of its planar lift, an ordered cluster on `ℤ³/Γ_M` whose carrier projection
lies (after a diagonal period) in `P̃` is copied to `ℤ³/Γ_N`, shifted vertically so that the two
surfaces agree at the root face. Copying back is the inverse. The anchored lifted carriers agree
modulo the common period-map image of `H_P`, and masses and coefficients are preserved.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.RGExternalDraft

noncomputable section

/-! ### Carriers of cylinder labels in interface coordinates -/

/-- The carrier of a cylinder label in the interface coordinates used by
`interfaceProjectedCarrierOf` and `interfaceLiftedCarrierOf`. -/
abbrev labelCarrierN (S : InterfaceMatchingSector) (x : IsingEffectiveCylinderLabel S) :
    Finset (InterfaceCylinderPlaquette S) :=
  (isingEffectiveInterfaceContactFamily.carrier (some S) x).map (Equiv.refl _).toEmbedding

theorem mem_labelCarrierN_iff (S : InterfaceMatchingSector) (x : IsingEffectiveCylinderLabel S)
    (r : InterfaceCylinderPlaquette S) :
    r ∈ labelCarrierN S x ↔ ∃ q ∈ isingMatchingClusterContactCarrier x.1,
      r = isingEffectiveContourSectorPlaquetteEquiv S q := by
  constructor
  · intro hr
    rcases Finset.mem_map.mp hr with ⟨r', hr', rfl⟩
    change r' ∈ (isingMatchingClusterContactCarrier x.1).map
      (isingEffectiveContourSectorPlaquetteEquiv S).toEmbedding at hr'
    rcases Finset.mem_map.mp hr' with ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine Finset.mem_map.mpr ⟨isingEffectiveContourSectorPlaquetteEquiv S q, ?_, rfl⟩
    exact Finset.mem_map.mpr ⟨q, hq, rfl⟩

theorem labelCarrierN_connected (S : InterfaceMatchingSector)
    (x : IsingEffectiveCylinderLabel S) :
    ((interfaceCylinderPlaquetteGraph S).induce (labelCarrierN S x : Set _)).Connected := by
  have h := isingEffectiveInterfaceContactFamily.carrier_connected (some S) x
  have heq : labelCarrierN S x = isingEffectiveInterfaceContactFamily.carrier (some S) x := by
    ext r
    constructor
    · intro hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hr
      exact ha
    · intro hr
      exact Finset.mem_map.mpr ⟨r, hr, rfl⟩
  rw [heq]
  exact h

theorem iota_injective (S : InterfaceMatchingSector) :
    Function.Injective (isingEffectiveContourSectorPlaquetteEquiv S) :=
  (isingEffectiveContourSectorPlaquetteEquiv S).injective

/-! ### Labels over the pattern -/

/-- The cylinder labels over a pattern component, for the effective interaction. -/
abbrev IsingLabelsOverPattern (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂)) (root : P.liftSupport) :=
  InterfaceLabelsOverPattern isingEffectiveInterfaceContactFamily
    (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)
    (interfaceProjectedCarrierOf isingEffectiveInterfaceContactFamily (Equiv.refl _)
      (fun _ => Equiv.refl _) (some (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)))
    P root

section OverPattern

variable {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
  {P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂)} {root : P.liftSupport}

/-- The sector of a torus matching. -/
abbrev sectorOf (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    InterfaceMatchingSector := interfaceMatchingSectorOf n Θ₁ Θ₂ hn M

theorem sectorOf_periodLattice_mem (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (e : diagonalLattice n Θ₁ Θ₂) :
    matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) e ∈
      (sectorOf hn M).periodLattice :=
  AddMonoidHom.mem_range.mpr ⟨e, rfl⟩

/-- Every connected-lift face of a label over the pattern projects into `P̃` after the
chosen diagonal period. -/
theorem overPattern_lift_wbond (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (x : IsingEffectiveCylinderLabel (sectorOf hn M)) (d : diagonalLattice n Θ₁ Θ₂)
    (hd : {v | ∃ u ∈ interfaceProjectedCarrierOf isingEffectiveInterfaceContactFamily
        (Equiv.refl _) (fun _ => Equiv.refl _) (some (sectorOf hn M)) x,
          v = translateHex d.val u} ⊆ P.liftComponent root)
    (rt : InterfaceCylinderLiftRoot (sectorOf hn M) (labelCarrierN (sectorOf hn M) x))
    (hrt : interfaceProjectedCarrierOf isingEffectiveInterfaceContactFamily
        (Equiv.refl _) (fun _ => Equiv.refl _) (some (sectorOf hn M)) x =
      interfaceConnectedCarrierProjection (sectorOf hn M) (labelCarrierN (sectorOf hn M) x) rt)
    (b : Bond) (hb : b ∈ interfaceConnectedCarrierLift (sectorOf hn M)
      (labelCarrierN (sectorOf hn M) x) rt) :
    IsWBond (P.liftComponent root) (interfaceTranslateBond
      (matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) d) b) := by
  intro v hv
  rw [mem_projectedPlaquetteTriangles_translate, diagProj_matchingPeriodHom] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  apply hd
  refine ⟨u, ?_, rfl⟩
  rw [hrt]
  exact ⟨b, hb, hu⟩

/-- The root used by `interfaceProjectedCarrierOf` for a cylinder label. -/
def labelRoot (S : InterfaceMatchingSector) (x : IsingEffectiveCylinderLabel S) :
    InterfaceCylinderLiftRoot S (labelCarrierN S x) :=
  ⟨InterfaceCylinderPlaquette.liftOne S
      (Classical.choose (isingEffectiveInterfaceContactFamily.carrier_nonempty (some S) x)), by
    rw [interfaceCylinderPlaquetteProjection_liftOne]
    exact Finset.mem_map.mpr ⟨_, Classical.choose_spec
      (isingEffectiveInterfaceContactFamily.carrier_nonempty (some S) x), rfl⟩⟩

theorem projectedCarrier_eq (S : InterfaceMatchingSector) (x : IsingEffectiveCylinderLabel S) :
    interfaceProjectedCarrierOf isingEffectiveInterfaceContactFamily (Equiv.refl _)
        (fun _ => Equiv.refl _) (some S) x =
      interfaceConnectedCarrierProjection S (labelCarrierN S x) (labelRoot S x) :=
  rfl

theorem liftedCarrier_eq (S : InterfaceMatchingSector) (x : IsingEffectiveCylinderLabel S) :
    interfaceLiftedCarrierOf isingEffectiveInterfaceContactFamily (Equiv.refl _)
        (fun _ => Equiv.refl _) (some S) x =
      interfaceConnectedCarrierLift S (labelCarrierN S x) (labelRoot S x) :=
  rfl

/-- A label over the pattern has `W`-faces over its whole carrier. -/
theorem overPattern_clusterHasWLift (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    ClusterHasWLift (P.liftComponent root) x.1.1 := by
  intro q hq
  obtain ⟨d, hd⟩ := x.2
  have hr : isingEffectiveContourSectorPlaquetteEquiv (sectorOf hn M) q ∈
      labelCarrierN (sectorOf hn M) x.1 :=
    (mem_labelCarrierN_iff _ x.1 _).mpr ⟨q, hq, rfl⟩
  obtain ⟨b, hb, hbq⟩ := interfaceConnectedCarrierLift_projects_onto (sectorOf hn M)
    (labelCarrierN (sectorOf hn M) x.1) (labelCarrierN_connected _ x.1)
    (labelRoot (sectorOf hn M) x.1) hr
  refine ⟨interfaceTranslateBond
    (matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) d) b, ?_, ?_⟩
  · apply iota_injective (sectorOf hn M)
    have h1 : interfaceCylinderPlaquetteProjection (sectorOf hn M) (interfaceTranslateBond
        (matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) d) b) =
        interfaceCylinderPlaquetteProjection (sectorOf hn M) b :=
      interfaceCylinderPlaquetteProjection_translate _ (sectorOf_periodLattice_mem hn M d) b
    exact h1.trans hbq
  · exact overPattern_lift_wbond hn M x.1 d hd _ (projectedCarrier_eq _ x.1) b hb

/-- Conversely, a label whose carrier has `W`-faces lies over the pattern. -/
theorem overPattern_of_clusterHasWLift {L₁ L₂ : AddSubgroup Cube}
    (R : ContourTransferRegion L₁ L₂) (hRW : R.W = P.liftComponent root)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hΓ : ∀ x ∈ (sectorOf hn M).periodLattice, x ∈ L₁ ∨ x ∈ L₂)
    (y : IsingEffectiveCylinderLabel (sectorOf hn M))
    (hy : ClusterHasWLift (P.liftComponent root) y.1) :
    ∃ d : diagonalLattice n Θ₁ Θ₂,
      {v | ∃ u ∈ interfaceProjectedCarrierOf isingEffectiveInterfaceContactFamily
        (Equiv.refl _) (fun _ => Equiv.refl _) (some (sectorOf hn M)) y,
          v = translateHex d.val u} ⊆ P.liftComponent root := by
  obtain ⟨g, hg, hgW⟩ := connectedCarrierLift_wbond_exists R (sectorOf hn M) hΓ
    (labelCarrierN (sectorOf hn M) y) (labelRoot (sectorOf hn M) y) (by
      intro r hr
      obtain ⟨q, hq, rfl⟩ := (mem_labelCarrierN_iff _ y r).mp hr
      obtain ⟨w, hw, hwW⟩ := hy q hq
      refine ⟨w, ?_, hRW ▸ hwW⟩
      rw [interfaceProjection_eq_iota, hw])
  obtain ⟨e, rfl⟩ := AddMonoidHom.mem_range.mp hg
  refine ⟨e, ?_⟩
  rintro v ⟨u, ⟨b, hb, hu⟩, rfl⟩
  have hbW := hgW b hb
  rw [hRW] at hbW
  apply hbW
  rw [mem_projectedPlaquetteTriangles_translate]
  refine ⟨u, hu, ?_⟩
  rw [diagProj_matchingPeriodHom]

end OverPattern

/-! ### The label correspondence -/

section Lift

variable {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
  (M N : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
  (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
  (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
  (hM : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M))
  (hN : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn N)) (root : P.liftSupport)

/-- The vertical shift aligning the surface of `N` with that of `M` at the root face. -/
def isingLiftShift : Cube :=
  (matchingHeight (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn N) root.val.1 -
    matchingHeight (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) root.val.1) • ((1, 1, 1) : Cube)

theorem isingLiftShift_vertical : diagProj (isingLiftShift hn M N P root) = 0 :=
  diagProj_diagonal _

theorem isingLiftShift_swap : isingLiftShift hn N M P root = -isingLiftShift hn M N P root := by
  unfold isingLiftShift
  rw [← neg_smul, neg_sub]

/-- The copied cluster of a label over the pattern. -/
def isingLabelLiftTuple (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    MatchingSectorUrsellTuple (sectorOf hn N).n (sectorOf hn N).Θ₁ (sectorOf hn N).Θ₂
      (sectorOf hn N).matching :=
  copyTuple (S₁ := sectorOf hn M) (S₂ := sectorOf hn N)
    (patternTransferRegion n Θ₁ Θ₂ hn M N P hconn hM hN root) (isingLiftShift hn M N P root)
    (isingLiftShift_vertical hn M N P root) x.1.1 (overPattern_clusterHasWLift hn M x)

theorem isingLabelLiftTuple_coefficient (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    matchingSectorUrsellCoefficient (isingLabelLiftTuple hn M N P hconn hM hN root x) =
      matchingSectorUrsellCoefficient x.1.1 :=
  ContourTransferRegion.copyTuple_coefficient (S₁ := sectorOf hn M) (S₂ := sectorOf hn N)
    (patternTransferRegion n Θ₁ Θ₂ hn M N P hconn hM hN root) (isingLiftShift hn M N P root)
    (isingLiftShift_vertical hn M N P root) x.1.1 (overPattern_clusterHasWLift hn M x)

theorem isingLabelLiftTuple_hasWLift (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    ClusterHasWLift (P.liftComponent root) (isingLabelLiftTuple hn M N P hconn hM hN root x) :=
  ContourTransferRegion.copyTuple_hasWLift (S₁ := sectorOf hn M) (S₂ := sectorOf hn N)
    (patternTransferRegion n Θ₁ Θ₂ hn M N P hconn hM hN root) (isingLiftShift hn M N P root)
    (isingLiftShift_vertical hn M N P root) x.1.1 (overPattern_clusterHasWLift hn M x)

theorem isingLabelLiftTuple_mass (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    matchingSectorUrsellTupleMass (isingLabelLiftTuple hn M N P hconn hM hN root x) =
      matchingSectorUrsellTupleMass x.1.1 :=
  ContourTransferRegion.copyTuple_mass (S₁ := sectorOf hn M) (S₂ := sectorOf hn N)
    (patternTransferRegion n Θ₁ Θ₂ hn M N P hconn hM hN root) (isingLiftShift hn M N P root)
    (isingLiftShift_vertical hn M N P root) x.1.1 (overPattern_clusterHasWLift hn M x)

/-- The copied label. -/
def isingLabelLiftLabel (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    IsingEffectiveCylinderLabel (sectorOf hn N) :=
  ⟨isingLabelLiftTuple hn M N P hconn hM hN root x, by
    rw [isingLabelLiftTuple_coefficient]
    exact x.1.2⟩

/-- **The label correspondence** (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). -/
def isingLabelLift (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    IsingLabelsOverPattern n Θ₁ Θ₂ hn N P root :=
  ⟨isingLabelLiftLabel hn M N P hconn hM hN root x,
    overPattern_of_clusterHasWLift hn (patternTransferRegion n Θ₁ Θ₂ hn M N P hconn hM hN root)
      rfl N (fun _ hx => Or.inr hx) _ (isingLabelLiftTuple_hasWLift hn M N P hconn hM hN root x)⟩

theorem isingLabelLift_val (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    (isingLabelLift hn M N P hconn hM hN root x).1.1 =
      isingLabelLiftTuple hn M N P hconn hM hN root x :=
  rfl

theorem isingLabelLift_symm (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    isingLabelLift hn N M P hconn hN hM root (isingLabelLift hn M N P hconn hM hN root x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  rw [isingLabelLift_val]
  exact ContourTransferRegion.copyTuple_copyTuple (S₁ := sectorOf hn M) (S₂ := sectorOf hn N)
    (patternTransferRegion n Θ₁ Θ₂ hn M N P hconn hM hN root) (isingLiftShift hn M N P root)
    (isingLiftShift_vertical hn M N P root)
    (patternTransferRegion n Θ₁ Θ₂ hn N M P hconn hN hM root) rfl
    (isingLiftShift hn N M P root) (isingLiftShift_vertical hn N M P root)
    (isingLiftShift_swap hn M N P root) x.1.1 (overPattern_clusterHasWLift hn M x)
    (overPattern_clusterHasWLift hn N (isingLabelLift hn M N P hconn hM hN root x))

/-- The label correspondence as an equivalence. -/
def isingLabelLiftEquiv :
    IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root ≃ IsingLabelsOverPattern n Θ₁ Θ₂ hn N P root where
  toFun := isingLabelLift hn M N P hconn hM hN root
  invFun := isingLabelLift hn N M P hconn hN hM root
  left_inv := isingLabelLift_symm hn M N P hconn hM hN root
  right_inv := isingLabelLift_symm hn N M P hconn hN hM root

theorem isingLabelLift_mass (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    isingMatchingClusterMass x.1.1 =
      isingMatchingClusterMass (isingLabelLift hn M N P hconn hM hN root x).1.1 :=
  (isingLabelLiftTuple_mass hn M N P hconn hM hN root x).symm

theorem isingLabelLift_coefficient (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    isingMatchingClusterCoefficient x.1.1 =
      isingMatchingClusterCoefficient (isingLabelLift hn M N P hconn hM hN root x).1.1 := by
  rw [isingLabelLift_val]
  unfold isingMatchingClusterCoefficient
  rw [isingLabelLiftTuple_coefficient]
  rfl

end Lift

end
end TiltedIsing.Impl.Ising

end
