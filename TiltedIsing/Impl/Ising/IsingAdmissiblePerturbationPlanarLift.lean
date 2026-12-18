-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPlanarBridge
public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLabelLiftCarrier

import Mathlib.Tactic

/-!
# The planar label correspondence for a pattern with trivial stabilizer

`prop:ising-admissible-perturbation#lift-compatibility`, last clause (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]): "For `H_P={0}` this is the plane correspondence." When the stabilizer of the chosen component `P̃` is trivial, ordered clusters on
`ℤ³/Γ_M` over the pattern correspond to finite planar clusters whose carrier projection lies in
`P̃`; the planar carrier is the anchored lift of the cylinder carrier, and masses and coefficients
are preserved.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.RGExternalDraft

noncomputable section

/-- Planar incompatibility read on the trivial quotient. -/
theorem planarContourIncompatible_iff_bot (A B : PlanarContour) :
    planarContourIncompatible A B ↔
      ∃ p ∈ planarToBotSupport A, ∃ q ∈ planarToBotSupport B,
        p = q ∨ (graph botLat).Adj p q := by
  constructor
  · rintro ⟨p, hp, q, hq, h⟩
    refine ⟨_, (mem_planarToBotSupport A p).mpr hp, _, (mem_planarToBotSupport B q).mpr hq, ?_⟩
    rcases h with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr ((graph_bot_adj_iff p q).mpr h)
  · rintro ⟨p, hp, q, hq, h⟩
    rw [← project_botBond p] at hp h
    rw [← project_botBond q] at hq h
    refine ⟨botBond p, (mem_planarToBotSupport A _).mp hp, botBond q,
      (mem_planarToBotSupport B _).mp hq, ?_⟩
    rcases h with h | h
    · exact Or.inl (project_bot_injective h)
    · exact Or.inr ((graph_bot_adj_iff _ _).mp h)

theorem planarContourSize_eq_bot (A : PlanarContour) :
    planarContourSize A = (planarToBotSupport A).card := by
  classical
  rw [← planarContourBoundarySupport_card]
  unfold planarToBotSupport
  rw [Finset.card_image_of_injective _ project_bot_injective]

section Planar

variable {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
  (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
  (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂)) (root : P.liftSupport)
  (htrivial : P.componentStabilizer root = ⊥)

/-- The planar copying region. -/
def planarRegion : ContourTransferRegion (sectorLattice (sectorOf hn M)) botLat :=
  patternPlanarTransferRegion n Θ₁ Θ₂ hn M P root htrivial

theorem planar_zero_vertical : diagProj (0 : Cube) = 0 := rfl

/-- The cylinder lattice of the sector. -/
abbrev cylLat : AddSubgroup Cube := sectorLattice (sectorOf hn M)

/-- Contours of the sector. -/
abbrev CylContour := MatchingSectorContour (sectorOf hn M).n (sectorOf hn M).Θ₁ (sectorOf hn M).Θ₂
  (sectorOf hn M).matching

/-- Ordered clusters of the sector. -/
abbrev CylTuple := MatchingSectorUrsellTuple (sectorOf hn M).n (sectorOf hn M).Θ₁
  (sectorOf hn M).Θ₂ (sectorOf hn M).matching

/-! ### Specializations of the copying lemmas to `W = P̃` -/

section Wrappers

variable {hn M P root}

include htrivial in
theorem planar_transferPlaquette_eq {b : Bond} (hb : IsWBond (P.liftComponent root) b) :
    transferPlaquette (P.liftComponent root) (cylLat hn M) botLat 0 (project (cylLat hn M) b) =
      project botLat b := by
  have := (planarRegion hn M P root htrivial).transferPlaquette_eq hb 0
  rw [interfaceTranslateBond_zero] at this
  exact this

include htrivial in
theorem planar_closedNeighbors_transfer {q : Plaquette (cylLat hn M)}
    (hN : ∀ r ∈ closedNeighbors q, HasWLift (P.liftComponent root) r) (r' : Plaquette botLat) :
    r' ∈ closedNeighbors (transferPlaquette (P.liftComponent root) (cylLat hn M) botLat 0 q) ↔
      ∃ r ∈ closedNeighbors q,
        r' = transferPlaquette (P.liftComponent root) (cylLat hn M) botLat 0 r :=
  (planarRegion hn M P root htrivial).closedNeighbors_transfer hN 0 planar_zero_vertical r'

include htrivial in
theorem planar_transfer_touch_iff {S T : Finset (Plaquette (cylLat hn M))}
    (hS : ∀ q ∈ S, HasWLift (P.liftComponent root) q)
    (hT : ∀ q ∈ T, HasWLift (P.liftComponent root) q) :
    (∃ p ∈ transferSupport (P.liftComponent root) (cylLat hn M) botLat 0 S,
      ∃ q ∈ transferSupport (P.liftComponent root) (cylLat hn M) botLat 0 T,
        p = q ∨ (graph botLat).Adj p q) ↔ (∃ p ∈ S, ∃ q ∈ T, p = q ∨ (graph _).Adj p q) :=
  (planarRegion hn M P root htrivial).transfer_touch_iff hS hT 0 planar_zero_vertical

include htrivial in
theorem planar_transferSupport_card {S : Finset (Plaquette (cylLat hn M))}
    (hS : ∀ q ∈ S, HasWLift (P.liftComponent root) q) :
    (transferSupport (P.liftComponent root) (cylLat hn M) botLat 0 S).card = S.card :=
  (planarRegion hn M P root htrivial).transferSupport_card hS 0

include htrivial in
theorem planar_transferSupport_symm {S : Finset (Plaquette (cylLat hn M))}
    (hS : ∀ q ∈ S, HasWLift (P.liftComponent root) q) :
    transferSupport (P.liftComponent root) botLat (cylLat hn M) 0
      (transferSupport (P.liftComponent root) (cylLat hn M) botLat 0 S) = S := by
  have := (planarRegion hn M P root htrivial).transferSupport_symm hS 0 planar_zero_vertical
  rw [neg_zero] at this
  exact this

include htrivial in
theorem bot_transfer_touch_iff {S T : Finset (Plaquette botLat)}
    (hS : ∀ q ∈ S, HasWLift (P.liftComponent root) q)
    (hT : ∀ q ∈ T, HasWLift (P.liftComponent root) q) :
    (∃ p ∈ transferSupport (P.liftComponent root) botLat (cylLat hn M) 0 S,
      ∃ q ∈ transferSupport (P.liftComponent root) botLat (cylLat hn M) 0 T,
        p = q ∨ (graph _).Adj p q) ↔ (∃ p ∈ S, ∃ q ∈ T, p = q ∨ (graph botLat).Adj p q) :=
  (planarRegion hn M P root htrivial).symm.transfer_touch_iff hS hT 0 planar_zero_vertical

include htrivial in
theorem bot_closedNeighbors_transfer {q : Plaquette botLat}
    (hN : ∀ r ∈ closedNeighbors q, HasWLift (P.liftComponent root) r) (r' : Plaquette (cylLat hn M)) :
    r' ∈ closedNeighbors (transferPlaquette (P.liftComponent root) botLat (cylLat hn M) 0 q) ↔
      ∃ r ∈ closedNeighbors q,
        r' = transferPlaquette (P.liftComponent root) botLat (cylLat hn M) 0 r :=
  (planarRegion hn M P root htrivial).symm.closedNeighbors_transfer hN 0 planar_zero_vertical r'

include htrivial in
theorem bot_transferPlaquette_hasWLift {q : Plaquette botLat}
    (hq : HasWLift (P.liftComponent root) q) :
    HasWLift (P.liftComponent root)
      (transferPlaquette (P.liftComponent root) botLat (cylLat hn M) 0 q) :=
  (planarRegion hn M P root htrivial).symm.transferPlaquette_hasWLift hq 0 planar_zero_vertical

include htrivial in
theorem bot_transferSupport_symm {S : Finset (Plaquette botLat)}
    (hS : ∀ q ∈ S, HasWLift (P.liftComponent root) q) :
    transferSupport (P.liftComponent root) (cylLat hn M) botLat 0
      (transferSupport (P.liftComponent root) botLat (cylLat hn M) 0 S) = S := by
  have := (planarRegion hn M P root htrivial).symm.transferSupport_symm hS 0 planar_zero_vertical
  rw [neg_zero] at this
  exact this

end Wrappers

/-! ### Cylinder contours to planar contours -/

include htrivial in
/-- The copied filling of a cylinder contour in the plane has finite support. -/
theorem planarCopy_filling_finite (γ : CylContour hn M) :
    {c : Cube | transferFilling (P.liftComponent root) (cylLat hn M) botLat 0
      (filling γ) (QuotientAddGroup.mk c) = true}.Finite := by
  classical
  apply (filledWCubes_finite (diagonalHeightHom n Θ₁ Θ₂ M)
    (contourSectorHeight_mk_hom _ _ _ _) (diagonalHeightHom_diag _ _ _ _) (filling_spec γ)
    (liftComponent_finite_of_trivial P root htrivial)).subset
  intro c hc
  simp only [Set.mem_setOf_eq, transferFilling, decide_eq_true_eq] at hc
  obtain ⟨c'', hc'', hc''W, hmk⟩ := hc
  rw [add_zero] at hmk
  rw [← botMk_injective hmk]
  exact ⟨hc'', hc''W⟩

/-- The planar copy of a cylinder contour whose plaquettes have faces over `P̃`. -/
def planarCopyContour (γ : CylContour hn M)
    (hγ : ∀ q ∈ γ.val, HasWLift (P.liftComponent root) q) : PlanarContour :=
  botToPlanar (transferSupport (P.liftComponent root) (cylLat hn M) botLat 0 γ.val)
    (transferFilling (P.liftComponent root) (cylLat hn M) botLat 0 (filling γ))
    ((planarRegion hn M P root htrivial).transfer_isContour (diagonalHeightHom n Θ₁ Θ₂ M)
      (contourSectorHeight_mk_hom _ _ _ _) (diagonalHeightHom_diag _ _ _ _) planarHeightHom
      botHeight_mk planarHeightHom_unitVec_nonneg planarHeightHom_diag planarHeightHom_bot 0
      planar_zero_vertical γ.property hγ)
    ⟨(planarRegion hn M P root htrivial).transferFilling_zeroEnd
        (diagonalHeightHom n Θ₁ Θ₂ M) (contourSectorHeight_mk_hom _ _ _ _)
        (diagonalHeightHom_diag _ _ _ _) (filling_spec γ) hγ planarHeightHom
        planarHeightHom_unitVec_nonneg planarHeightHom_diag planarHeightHom_bot 0 botHeight_mk
        γ.property.1,
      (planarRegion hn M P root htrivial).transferFilling_disagreement
        (diagonalHeightHom n Θ₁ Θ₂ M) (contourSectorHeight_mk_hom _ _ _ _)
        (diagonalHeightHom_diag _ _ _ _) (filling_spec γ) hγ 0 planar_zero_vertical⟩
    (planarCopy_filling_finite hn M P root htrivial γ)

theorem planarToBotSupport_planarCopyContour (γ : CylContour hn M)
    (hγ : ∀ q ∈ γ.val, HasWLift (P.liftComponent root) q) :
    planarToBotSupport (planarCopyContour hn M P root htrivial γ hγ) =
      transferSupport (P.liftComponent root) (cylLat hn M) botLat 0 γ.val :=
  planarToBotSupport_botToPlanar _ _ _ _ _

/-- The planar copy of a cylinder cluster. -/
def planarCopyTuple (K : CylTuple hn M) (hK : ClusterHasWLift (P.liftComponent root) K) :
    PlanarIsingContourCluster :=
  ⟨K.1, fun i => planarCopyContour hn M P root htrivial (K.2 i) (hK.support i)⟩

theorem planarCopyTuple_coefficient (K : CylTuple hn M)
    (hK : ClusterHasWLift (P.liftComponent root) K) :
    planarIsingClusterUrsellCoefficient (planarCopyTuple hn M P root htrivial K hK) =
      matchingSectorUrsellCoefficient K := by
  apply ursellCoefficient_congr
  intro i j
  change planarContourIncompatible (planarCopyContour hn M P root htrivial (K.2 i) (hK.support i))
    (planarCopyContour hn M P root htrivial (K.2 j) (hK.support j)) ↔ _
  rw [planarContourIncompatible_iff_bot, planarToBotSupport_planarCopyContour,
    planarToBotSupport_planarCopyContour]
  exact planar_transfer_touch_iff htrivial (hK.support i) (hK.support j)

theorem planarCopyTuple_mass (K : CylTuple hn M) (hK : ClusterHasWLift (P.liftComponent root) K) :
    planarIsingClusterMass (planarCopyTuple hn M P root htrivial K hK) =
      matchingSectorUrsellTupleMass K := by
  unfold planarIsingClusterMass matchingSectorUrsellTupleMass
  apply Finset.sum_congr rfl
  intro i _
  change planarContourSize (planarCopyContour hn M P root htrivial (K.2 i) (hK.support i)) = _
  rw [planarContourSize_eq_bot, planarToBotSupport_planarCopyContour]
  exact planar_transferSupport_card htrivial (hK.support i)

/-- The carrier of the planar copy is the copy of the cylinder carrier. -/
theorem mem_planarCopyTuple_carrier (K : CylTuple hn M)
    (hK : ClusterHasWLift (P.liftComponent root) K) (b : Bond) :
    b ∈ planarIsingClusterContactCarrier (planarCopyTuple hn M P root htrivial K hK) ↔
      ∃ r ∈ isingMatchingClusterContactCarrier K,
        project botLat b = transferPlaquette (P.liftComponent root) (cylLat hn M) botLat 0 r := by
  classical
  obtain ⟨k, xs⟩ := K
  constructor
  · intro hb
    rcases Finset.mem_biUnion.mp hb with ⟨i, _, hi⟩
    rcases Finset.mem_biUnion.mp hi with ⟨q, hq, hbq⟩
    have hq' : project botLat q ∈ planarToBotSupport
        (planarCopyContour hn M P root htrivial (xs i) (hK.support i)) :=
      (mem_planarToBotSupport _ q).mpr ((mem_planarContourBoundarySupport _ q).mp hq)
    rw [planarToBotSupport_planarCopyContour] at hq'
    obtain ⟨q₀, hq₀, hq₀q⟩ := mem_transferSupport.mp hq'
    have hbN : project botLat b ∈ closedNeighbors (project botLat q) :=
      (mem_closedNeighbors_bot_iff q b).mpr hbq
    rw [← hq₀q] at hbN
    obtain ⟨r, hr, hrb⟩ := (planar_closedNeighbors_transfer htrivial
      (hK.neighbors i hq₀) _).mp hbN
    exact ⟨r, (mem_isingMatchingClusterContactCarrier_iff' _ r).mpr ⟨i, q₀, hq₀, hr⟩, hrb⟩
  · rintro ⟨r, hr, hrb⟩
    obtain ⟨i, q₀, hq₀, hr'⟩ := (mem_isingMatchingClusterContactCarrier_iff' _ r).mp hr
    have hbN : project botLat b ∈ closedNeighbors
        (transferPlaquette (P.liftComponent root) (cylLat hn M) botLat 0 q₀) := by
      rw [hrb]
      exact (planar_closedNeighbors_transfer htrivial (hK.neighbors i hq₀) _).mpr ⟨r, hr', rfl⟩
    let q := botBond (transferPlaquette (P.liftComponent root) (cylLat hn M) botLat 0 q₀)
    have hq : q ∈ planarContourBoundarySupport
        (planarCopyContour hn M P root htrivial (xs i) (hK.support i)) := by
      apply (mem_planarContourBoundarySupport _ q).mpr
      apply (mem_planarToBotSupport _ q).mp
      rw [planarToBotSupport_planarCopyContour, project_botBond]
      exact mem_transferSupport.mpr ⟨q₀, hq₀, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨q, hq, ?_⟩⟩
    apply (mem_closedNeighbors_bot_iff q b).mp
    rw [project_botBond]
    exact hbN

/-- A carrier face of the planar copy is the chosen `W`-face of its cylinder plaquette. -/
theorem planarCopyTuple_carrier_eq (K : CylTuple hn M)
    (hK : ClusterHasWLift (P.liftComponent root) K) {b : Bond}
    (hb : b ∈ planarIsingClusterContactCarrier (planarCopyTuple hn M P root htrivial K hK)) :
    ∃ r ∈ isingMatchingClusterContactCarrier K, b = wLiftBond (P.liftComponent root) r := by
  obtain ⟨r, hr, hrb⟩ := (mem_planarCopyTuple_carrier hn M P root htrivial K hK b).mp hb
  obtain ⟨hw, hwW⟩ := wLiftBond_spec (hK r hr)
  have := planar_transferPlaquette_eq (hn := hn) (M := M) htrivial hwW
  rw [hw] at this
  rw [this] at hrb
  exact ⟨r, hr, project_bot_injective hrb⟩

theorem planarCopyTuple_carrier_wbond (K : CylTuple hn M)
    (hK : ClusterHasWLift (P.liftComponent root) K) {b : Bond}
    (hb : b ∈ planarIsingClusterContactCarrier (planarCopyTuple hn M P root htrivial K hK)) :
    IsWBond (P.liftComponent root) b := by
  obtain ⟨r, hr, rfl⟩ := planarCopyTuple_carrier_eq hn M P root htrivial K hK hb
  exact (wLiftBond_spec (hK r hr)).2

/-- The planar label of a cylinder label over the pattern. -/
def planarCopyLabel (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    InterfacePlanarLabelsOverPattern isingEffectiveInterfaceContactFamily P root :=
  ⟨⟨planarCopyTuple hn M P root htrivial x.1.1 (overPattern_clusterHasWLift hn M x), by
      rw [planarCopyTuple_coefficient]
      exact x.1.2⟩, by
    rintro v ⟨p, hp, hv⟩
    exact planarCopyTuple_carrier_wbond hn M P root htrivial x.1.1
      (overPattern_clusterHasWLift hn M x) hp v hv⟩

/-! ### Planar contours to cylinder contours -/

/-- Every face of the carrier of a planar cluster projects into `P̃`. -/
def PlanarCarrierW (X : PlanarIsingContourCluster) : Prop :=
  ∀ b ∈ planarIsingClusterContactCarrier X, IsWBond (P.liftComponent root) b

theorem planarCarrier_mem (X : PlanarIsingContourCluster) (i : Fin (X.1 + 1)) {q c : Bond}
    (hq : q ∈ planarFillingBoundary (X.2 i).filling) (hc : c ∈ planarClosedPlaquetteNeighbors q) :
    c ∈ planarIsingClusterContactCarrier X := by
  classical
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
    ⟨q, (mem_planarContourBoundarySupport _ q).mpr hq, hc⟩⟩

theorem planarCarrierW_support {X : PlanarIsingContourCluster} (hX : PlanarCarrierW P root X)
    (i : Fin (X.1 + 1)) :
    ∀ q ∈ planarToBotSupport (X.2 i), HasWLift (P.liftComponent root) q := by
  intro q hq
  rw [← project_botBond q, mem_planarToBotSupport] at hq
  exact ⟨botBond q, project_botBond q, hX _ (planarCarrier_mem X i hq
    ((mem_planarClosedPlaquetteNeighbors _ _).mpr (Or.inl rfl)))⟩

theorem planarCarrierW_neighbors {X : PlanarIsingContourCluster} (hX : PlanarCarrierW P root X)
    (i : Fin (X.1 + 1)) {q : Plaquette botLat} (hq : q ∈ planarToBotSupport (X.2 i)) :
    ∀ r ∈ closedNeighbors q, HasWLift (P.liftComponent root) r := by
  intro r hr
  rw [← project_botBond q, mem_planarToBotSupport] at hq
  rw [← project_botBond q, ← project_botBond r, mem_closedNeighbors_bot_iff] at hr
  exact ⟨botBond r, project_botBond r, hX _ (planarCarrier_mem X i hq hr)⟩

/-- The cylinder copy of a planar contour. -/
def cylinderCopyContour (γ : PlanarContour)
    (hγ : ∀ q ∈ planarToBotSupport γ, HasWLift (P.liftComponent root) q) : CylContour hn M :=
  ⟨transferSupport (P.liftComponent root) botLat (cylLat hn M) 0 (planarToBotSupport γ),
    (planarRegion hn M P root htrivial).symm.transfer_isContour planarHeightHom botHeight_mk
      planarHeightHom_diag (diagonalHeightHom n Θ₁ Θ₂ M) (contourSectorHeight_mk_hom _ _ _ _)
      (diagonalHeightHom_unitVec_nonneg _ _ _ _) (diagonalHeightHom_diag _ _ _ _)
      (diagonalHeightHom_period _ _ _ _) 0 planar_zero_vertical (planarToBot_isContour γ) hγ⟩

/-- The cylinder copy of a planar cluster. -/
def cylinderCopyTuple (X : PlanarIsingContourCluster) (hX : PlanarCarrierW P root X) :
    CylTuple hn M :=
  ⟨X.1, fun i => cylinderCopyContour hn M P root htrivial (X.2 i) (planarCarrierW_support P root hX i)⟩

theorem cylinderCopyTuple_coefficient (X : PlanarIsingContourCluster)
    (hX : PlanarCarrierW P root X) :
    matchingSectorUrsellCoefficient (cylinderCopyTuple hn M P root htrivial X hX) =
      planarIsingClusterUrsellCoefficient X := by
  apply ursellCoefficient_congr
  intro i j
  change (∃ p ∈ transferSupport (P.liftComponent root) botLat (cylLat hn M) 0
      (planarToBotSupport (X.2 i)), ∃ q ∈ transferSupport (P.liftComponent root) botLat
      (cylLat hn M) 0 (planarToBotSupport (X.2 j)), p = q ∨ _) ↔ _
  rw [bot_transfer_touch_iff htrivial (planarCarrierW_support P root hX i)
    (planarCarrierW_support P root hX j), ← planarContourIncompatible_iff_bot]

theorem cylinderCopyTuple_hasWLift (X : PlanarIsingContourCluster) (hX : PlanarCarrierW P root X) :
    ClusterHasWLift (P.liftComponent root) (cylinderCopyTuple hn M P root htrivial X hX) := by
  intro p hp
  obtain ⟨i, q', hq', hp'⟩ := (mem_isingMatchingClusterContactCarrier_iff' _ p).mp hp
  obtain ⟨q, hq, rfl⟩ := mem_transferSupport.mp hq'
  obtain ⟨r, hr, rfl⟩ := (bot_closedNeighbors_transfer htrivial
    (planarCarrierW_neighbors P root hX i hq) p).mp hp'
  exact bot_transferPlaquette_hasWLift htrivial (planarCarrierW_neighbors P root hX i hq r hr)

/-- The cylinder label of a planar label over the pattern. -/
def cylinderCopyLabel
    (X : InterfacePlanarLabelsOverPattern isingEffectiveInterfaceContactFamily P root) :
    IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root :=
  ⟨⟨cylinderCopyTuple hn M P root htrivial X.1.1 (fun b hb v hv => X.2 ⟨b, hb, hv⟩),
      fun hzero => X.1.2 (by
        rw [← cylinderCopyTuple_coefficient hn M P root htrivial X.1.1
          (fun b hb v hv => X.2 ⟨b, hb, hv⟩)]
        exact hzero)⟩,
    overPattern_of_clusterHasWLift hn (planarRegion hn M P root htrivial) rfl M
      (fun _ hx => Or.inl hx) _ (cylinderCopyTuple_hasWLift hn M P root htrivial X.1.1
        (fun b hb v hv => X.2 ⟨b, hb, hv⟩))⟩

theorem cylinderCopyTuple_planarCopyTuple (K : CylTuple hn M)
    (hK : ClusterHasWLift (P.liftComponent root) K) (hX : PlanarCarrierW P root
      (planarCopyTuple hn M P root htrivial K hK)) :
    cylinderCopyTuple hn M P root htrivial (planarCopyTuple hn M P root htrivial K hK) hX = K := by
  obtain ⟨k, xs⟩ := K
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  apply Subtype.ext
  change transferSupport (P.liftComponent root) botLat (cylLat hn M) 0
      (planarToBotSupport (planarCopyContour hn M P root htrivial (xs i) (hK.support i))) =
    (xs i).val
  rw [planarToBotSupport_planarCopyContour]
  exact planar_transferSupport_symm htrivial (hK.support i)

theorem planarCopyContour_cylinderCopyContour (γ : PlanarContour)
    (hγ : ∀ q ∈ planarToBotSupport γ, HasWLift (P.liftComponent root) q)
    (hγ' : ∀ q ∈ (cylinderCopyContour hn M P root htrivial γ hγ).val,
      HasWLift (P.liftComponent root) q) :
    planarCopyContour hn M P root htrivial (cylinderCopyContour hn M P root htrivial γ hγ) hγ' =
      γ := by
  apply planarContour_eq_of_boundary_eq
  ext b
  rw [← mem_planarToBotSupport, ← mem_planarToBotSupport, planarToBotSupport_planarCopyContour]
  change project botLat b ∈ transferSupport (P.liftComponent root) (cylLat hn M) botLat 0
    (transferSupport (P.liftComponent root) botLat (cylLat hn M) 0 (planarToBotSupport γ)) ↔ _
  rw [bot_transferSupport_symm htrivial hγ]

theorem planarCopyTuple_cylinderCopyTuple (X : PlanarIsingContourCluster)
    (hX : PlanarCarrierW P root X)
    (hK : ClusterHasWLift (P.liftComponent root) (cylinderCopyTuple hn M P root htrivial X hX)) :
    planarCopyTuple hn M P root htrivial (cylinderCopyTuple hn M P root htrivial X hX) hK = X := by
  obtain ⟨k, xs⟩ := X
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  exact planarCopyContour_cylinderCopyContour hn M P root htrivial (xs i)
    (planarCarrierW_support P root hX i) (hK.support i)

/-- **The planar label correspondence** for `H_P = {0}` (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). -/
def isingPlanarLabelLift :
    IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root ≃
      InterfacePlanarLabelsOverPattern isingEffectiveInterfaceContactFamily P root where
  toFun := planarCopyLabel hn M P root htrivial
  invFun := cylinderCopyLabel hn M P root htrivial
  left_inv := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    exact cylinderCopyTuple_planarCopyTuple hn M P root htrivial x.1.1
      (overPattern_clusterHasWLift hn M x)
      (fun b hb v hv => (planarCopyLabel hn M P root htrivial x).2 ⟨b, hb, hv⟩)
  right_inv := by
    intro X
    apply Subtype.ext
    apply Subtype.ext
    exact planarCopyTuple_cylinderCopyTuple hn M P root htrivial X.1.1
      (fun b hb v hv => X.2 ⟨b, hb, hv⟩)
      (overPattern_clusterHasWLift hn M (cylinderCopyLabel hn M P root htrivial X))

theorem isingPlanarLabelLift_tuple (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    (isingPlanarLabelLift hn M P root htrivial x).1.1 =
      planarCopyTuple hn M P root htrivial x.1.1 (overPattern_clusterHasWLift hn M x) :=
  rfl

theorem isingPlanarLabelLift_mass (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    isingMatchingClusterMass x.1.1 =
      planarIsingClusterMass (isingPlanarLabelLift hn M P root htrivial x).1.1 := by
  rw [isingPlanarLabelLift_tuple, planarCopyTuple_mass]
  rfl

theorem isingPlanarLabelLift_coefficient (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    isingMatchingClusterCoefficient x.1.1 =
      planarIsingClusterCoefficient (isingPlanarLabelLift hn M P root htrivial x).1.1 := by
  rw [isingPlanarLabelLift_tuple]
  unfold isingMatchingClusterCoefficient planarIsingClusterCoefficient
  rw [planarCopyTuple_coefficient]
  rfl

/-- The planar carrier of the copied label is the chosen period translate of the connected
lift of the cylinder carrier. -/
theorem planarCopy_carrier_eq_lift (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    interfaceTranslateBondSet
        (matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) (Classical.choose x.2))
        (interfaceConnectedCarrierLift (sectorOf hn M) (labelCarrierN (sectorOf hn M) x.1)
          (labelRoot (sectorOf hn M) x.1)) =
      {b | ∃ p ∈ planarIsingClusterContactCarrier
        (planarCopyTuple hn M P root htrivial x.1.1 (overPattern_clusterHasWLift hn M x)), p = b} := by
  classical
  let SM := sectorOf hn M
  let dx := Classical.choose x.2
  let gx := matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) dx
  have hK := overPattern_clusterHasWLift hn M x
  have hWx : ∀ b ∈ interfaceConnectedCarrierLift SM (labelCarrierN SM x.1) (labelRoot SM x.1),
      IsWBond (P.liftComponent root) (interfaceTranslateBond gx b) :=
    overPattern_lift_wbond hn M x.1 dx (Classical.choose_spec x.2) _ (projectedCarrier_eq _ _)
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hbW := hWx a ha
    have hgx : gx ∈ SM.periodLattice := sectorOf_periodLattice_mem hn M dx
    have haN : interfaceCylinderPlaquetteProjection SM (interfaceTranslateBond gx a) ∈
        labelCarrierN SM x.1 := by
      rw [interfaceCylinderPlaquetteProjection_translate SM hgx]
      exact ha.1
    obtain ⟨q, hq, hbq⟩ := (mem_labelCarrierN_iff _ x.1 _).mp haN
    have hq' : project (cylLat hn M) (interfaceTranslateBond gx a) = q := iota_injective SM hbq
    refine ⟨_, ?_, rfl⟩
    apply (mem_planarCopyTuple_carrier hn M P root htrivial x.1.1 hK _).mpr
    refine ⟨q, hq, ?_⟩
    rw [← hq', planar_transferPlaquette_eq (hn := hn) (M := M) htrivial hbW]
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨r, hr, rfl⟩ := planarCopyTuple_carrier_eq hn M P root htrivial x.1.1 hK hp
    obtain ⟨hw, hwW⟩ := wLiftBond_spec (hK r hr)
    have hrN : isingEffectiveContourSectorPlaquetteEquiv SM r ∈ labelCarrierN SM x.1 :=
      (mem_labelCarrierN_iff _ x.1 _).mpr ⟨r, hr, rfl⟩
    obtain ⟨a, ha, har⟩ := interfaceConnectedCarrierLift_projects_onto SM (labelCarrierN SM x.1)
      (labelCarrierN_connected SM x.1) (labelRoot SM x.1) hrN
    refine ⟨a, ha, ?_⟩
    have hgx : gx ∈ SM.periodLattice := sectorOf_periodLattice_mem hn M dx
    have ha'W := hWx a ha
    have hproj : project (cylLat hn M) (interfaceTranslateBond gx a) =
        project (cylLat hn M) (wLiftBond (P.liftComponent root) r) := by
      apply iota_injective SM
      change interfaceCylinderPlaquetteProjection SM (interfaceTranslateBond gx a) =
        interfaceCylinderPlaquetteProjection SM (wLiftBond (P.liftComponent root) r)
      rw [interfaceCylinderPlaquetteProjection_translate SM hgx, har,
        interfaceProjection_eq_iota, hw]
    obtain ⟨z, hz, haz⟩ := project_eq_iff_translate.mp hproj
    have hmeet : ∃ v ∈ projectedPlaquetteTriangles
        (interfaceTranslateBond z (wLiftBond (P.liftComponent root) r)),
          v ∈ (planarRegion hn M P root htrivial).W := by
      rw [← haz]
      obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty (interfaceTranslateBond gx a)
      exact ⟨v, hv, ha'W v hv⟩
    have hz0 := ((planarRegion hn M P root htrivial).translate_wbond hwW (Or.inl hz) hmeet).2.mp hz
    rw [AddSubgroup.mem_bot] at hz0
    rw [haz, hz0, interfaceTranslateBond_zero]

/-- **Carrier compatibility of the planar correspondence** (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]): the anchored lifted carrier of a cylinder label is the anchored carrier of the
planar label. -/
theorem isingPlanarLabelLift_carrier (height : ℤ)
    (x : IsingLabelsOverPattern n Θ₁ Θ₂ hn M P root) :
    interfaceAnchoredLiftedLabelCarrier isingEffectiveInterfaceContactFamily (Equiv.refl _)
        (fun _ => Equiv.refl _) n Θ₁ Θ₂ hn M P root height x =
      interfaceAnchoredPlanarLabelCarrier isingEffectiveInterfaceContactFamily (Equiv.refl _)
        (fun _ => Equiv.refl _) n Θ₁ Θ₂ hn M P root height
        (isingPlanarLabelLift hn M P root htrivial x) := by
  classical
  let PM := honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M
  show interfaceTranslateBondSet (interfaceAnchoredPeriodTranslation PM root.val.1 height
      (Classical.choose x.2))
      (interfaceConnectedCarrierLift (sectorOf hn M) (labelCarrierN (sectorOf hn M) x.1)
        (labelRoot (sectorOf hn M) x.1)) =
    interfaceTranslateBondSet (interfaceAnchoredPeriodTranslation PM root.val.1 height 0)
      {b | ∃ p ∈ planarIsingClusterContactCarrier
        (planarCopyTuple hn M P root htrivial x.1.1 (overPattern_clusterHasWLift hn M x)), p = b}
  rw [← planarCopy_carrier_eq_lift, interfaceTranslateBondSet_comp,
    interfaceAnchoredPeriodTranslation_eq, interfaceAnchoredPeriodTranslation_eq, map_zero,
    add_zero, add_comm]

end Planar

end
end TiltedIsing.Impl.Ising

end
