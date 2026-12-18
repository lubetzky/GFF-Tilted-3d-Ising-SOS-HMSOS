-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

import Mathlib.Tactic

/-!
# Copying retained ordered clusters between matching cylinders

An ordered contour cluster on `ℤ³/Γ_{M}` all of whose carrier plaquettes have faces projecting
into the region `W` is copied contour by contour to `ℤ³/Γ_{N}` (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). The copy has the same length, the same masses, the same incompatibility graph and
hence the same coefficient `-φᵀ/k!`, and its carrier is the copy of the carrier. This module also
relates labels "over the pattern" (`InterfaceLabelsOverPattern`) to carriers with `W`-faces and
proves that connected lifts of such carriers consist of `W`-faces after one period translation.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.RGExternalDraft

noncomputable section

/-- The period lattice of a sector in the contour coordinates. -/
abbrev sectorLattice (S : InterfaceMatchingSector) : AddSubgroup Cube :=
  contourSectorLattice S.n S.Θ₁ S.Θ₂ S.matching

/-! ### Generic facts -/

/-- The Ursell coefficient of a tuple depends only on the incompatibility pattern of its
entries. -/
theorem ursellCoefficient_congr {P Q : Type*} (inc : P → P → Prop) (inc' : Q → Q → Prop)
    {k : ℕ} (xs : Fin (k + 1) → P) (ys : Fin (k + 1) → Q)
    (h : ∀ i j, inc (xs i) (xs j) ↔ inc' (ys i) (ys j)) :
    ursellCoefficient inc xs = ursellCoefficient inc' ys := by
  classical
  unfold ursellCoefficient graphWeight
  apply Finset.sum_congr rfl
  intro E _
  split_ifs with hE
  · apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    by_cases hij : i < j
    · simp only [dif_pos hij]
      by_cases hE' : (⟨(i, j), hij⟩ : FiniteGraphEdge k) ∈ E
      · simp only [if_pos hE']
        by_cases h1 : inc (xs i) (xs j)
        · rw [if_pos h1, if_pos ((h i j).mp h1)]
        · rw [if_neg h1, if_neg (fun h2 => h1 ((h i j).mpr h2))]
      · simp only [if_neg hE']
    · simp only [dif_neg hij]
  · rfl

theorem interfaceProjection_eq_iff_translate {S : InterfaceMatchingSector} {b b' : Bond} :
    interfaceCylinderPlaquetteProjection S b' = interfaceCylinderPlaquetteProjection S b ↔
      ∃ x ∈ S.periodLattice, b' = interfaceTranslateBond x b := by
  have h := project_eq_iff_translate (L := S.periodLattice) (b := b) (b' := b')
  constructor
  · intro hb
    apply h.mp
    apply Prod.ext
    · exact congrArg (fun z => z.2) hb
    · exact congrArg (fun z => z.1) hb
  · intro hx
    have := h.mpr hx
    apply Prod.ext
    · exact congrArg (fun z => z.2) this
    · exact congrArg (fun z => z.1) this

theorem interfaceProjection_eq_iota (S : InterfaceMatchingSector) (b : Bond) :
    interfaceCylinderPlaquetteProjection S b =
      isingEffectiveContourSectorPlaquetteEquiv S (project (sectorLattice S) b) :=
  rfl

/-! ### Copying contours and clusters -/

variable {S₁ S₂ : InterfaceMatchingSector}

/-- Copy a contour of `S₁` all of whose plaquettes have `W`-faces. -/
def copyContour (R : ContourTransferRegion (sectorLattice S₁) (sectorLattice S₂)) (t : Cube)
    (ht : diagProj t = 0) (γ : MatchingSectorContour S₁.n S₁.Θ₁ S₁.Θ₂ S₁.matching)
    (hγ : ∀ q ∈ γ.val, HasWLift R.W q) : MatchingSectorContour S₂.n S₂.Θ₁ S₂.Θ₂ S₂.matching :=
  ⟨transferSupport R.W _ _ t γ.val,
    R.transfer_isContour (diagonalHeightHom S₁.n S₁.Θ₁ S₁.Θ₂ S₁.matching)
      (contourSectorHeight_mk_hom _ _ _ _) (diagonalHeightHom_diag _ _ _ _)
      (diagonalHeightHom S₂.n S₂.Θ₁ S₂.Θ₂ S₂.matching) (contourSectorHeight_mk_hom _ _ _ _)
      (diagonalHeightHom_unitVec_nonneg _ _ _ _) (diagonalHeightHom_diag _ _ _ _)
      (diagonalHeightHom_period _ _ _ _) t ht γ.property hγ⟩

/-- Every carrier plaquette of the cluster has a `W`-face. -/
def ClusterHasWLift (W : Set HexVertex) {S : InterfaceMatchingSector}
    (K : MatchingSectorUrsellTuple S.n S.Θ₁ S.Θ₂ S.matching) : Prop :=
  ∀ r ∈ isingMatchingClusterContactCarrier K, HasWLift W r

theorem mem_isingMatchingClusterContactCarrier_iff' {S : InterfaceMatchingSector}
    (K : MatchingSectorUrsellTuple S.n S.Θ₁ S.Θ₂ S.matching)
    (p : Plaquette (sectorLattice S)) :
    p ∈ isingMatchingClusterContactCarrier K ↔ ∃ i, ∃ q ∈ (K.2 i).val, p ∈ closedNeighbors q := by
  classical
  unfold isingMatchingClusterContactCarrier
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]

theorem ClusterHasWLift.support {W : Set HexVertex} {S : InterfaceMatchingSector}
    {K : MatchingSectorUrsellTuple S.n S.Θ₁ S.Θ₂ S.matching} (hK : ClusterHasWLift W K)
    (i : Fin (K.1 + 1)) : ∀ q ∈ (K.2 i).val, HasWLift W q := by
  intro q hq
  apply hK
  exact (mem_isingMatchingClusterContactCarrier_iff' K q).mpr
    ⟨i, q, hq, (mem_closedNeighbors q q).mpr (Or.inl rfl)⟩

theorem ClusterHasWLift.neighbors {W : Set HexVertex} {S : InterfaceMatchingSector}
    {K : MatchingSectorUrsellTuple S.n S.Θ₁ S.Θ₂ S.matching} (hK : ClusterHasWLift W K)
    (i : Fin (K.1 + 1)) {q} (hq : q ∈ (K.2 i).val) : ∀ r ∈ closedNeighbors q, HasWLift W r := by
  intro r hr
  apply hK
  exact (mem_isingMatchingClusterContactCarrier_iff' K r).mpr ⟨i, q, hq, hr⟩

/-- Copy an ordered cluster contour by contour. -/
def copyTuple (R : ContourTransferRegion (sectorLattice S₁) (sectorLattice S₂)) (t : Cube)
    (ht : diagProj t = 0) (K : MatchingSectorUrsellTuple S₁.n S₁.Θ₁ S₁.Θ₂ S₁.matching)
    (hK : ClusterHasWLift R.W K) : MatchingSectorUrsellTuple S₂.n S₂.Θ₁ S₂.Θ₂ S₂.matching :=
  ⟨K.1, fun i => copyContour R t ht (K.2 i) (hK.support i)⟩

namespace ContourTransferRegion

variable (R : ContourTransferRegion (sectorLattice S₁) (sectorLattice S₂)) (t : Cube)
  (ht : diagProj t = 0)

theorem copyContour_incompatible_iff {γ δ : MatchingSectorContour S₁.n S₁.Θ₁ S₁.Θ₂ S₁.matching}
    (hγ : ∀ q ∈ γ.val, HasWLift R.W q) (hδ : ∀ q ∈ δ.val, HasWLift R.W q) :
    Incompatible (copyContour R t ht γ hγ) (copyContour R t ht δ hδ) ↔ Incompatible γ δ :=
  R.transfer_touch_iff hγ hδ t ht

/-- The copy has the same Ursell coefficient. -/
theorem copyTuple_coefficient (K : MatchingSectorUrsellTuple S₁.n S₁.Θ₁ S₁.Θ₂ S₁.matching)
    (hK : ClusterHasWLift R.W K) :
    matchingSectorUrsellCoefficient (copyTuple R t ht K hK) =
      matchingSectorUrsellCoefficient K := by
  unfold matchingSectorUrsellCoefficient copyTuple
  exact (ursellCoefficient_congr _ _ _ _ fun i j =>
    R.copyContour_incompatible_iff t ht (hK.support i) (hK.support j)).symm.symm

/-- The copy has the same mass. -/
theorem copyTuple_mass (K : MatchingSectorUrsellTuple S₁.n S₁.Θ₁ S₁.Θ₂ S₁.matching)
    (hK : ClusterHasWLift R.W K) :
    matchingSectorUrsellTupleMass (copyTuple R t ht K hK) = matchingSectorUrsellTupleMass K := by
  unfold matchingSectorUrsellTupleMass copyTuple
  apply Finset.sum_congr rfl
  intro i _
  exact R.transferSupport_card (hK.support i) t

/-- The carrier of the copy is the copy of the carrier. -/
theorem mem_copyTuple_carrier (K : MatchingSectorUrsellTuple S₁.n S₁.Θ₁ S₁.Θ₂ S₁.matching)
    (hK : ClusterHasWLift R.W K) (p' : Plaquette (sectorLattice S₂)) :
    p' ∈ isingMatchingClusterContactCarrier (copyTuple R t ht K hK) ↔
      ∃ p ∈ isingMatchingClusterContactCarrier K,
        p' = transferPlaquette R.W (sectorLattice S₁) (sectorLattice S₂) t p := by
  rw [mem_isingMatchingClusterContactCarrier_iff']
  constructor
  · rintro ⟨i, q', hq', hp'⟩
    obtain ⟨q, hq, rfl⟩ := mem_transferSupport.mp hq'
    obtain ⟨r, hr, rfl⟩ := (R.closedNeighbors_transfer (hK.neighbors i hq) t ht p').mp hp'
    exact ⟨r, (mem_isingMatchingClusterContactCarrier_iff' K r).mpr ⟨i, q, hq, hr⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, q, hq, hpq⟩ := (mem_isingMatchingClusterContactCarrier_iff' K p).mp hp
    refine ⟨i, transferPlaquette R.W _ _ t q, mem_transferSupport.mpr ⟨q, hq, rfl⟩, ?_⟩
    exact (R.closedNeighbors_transfer (hK.neighbors i hq) t ht _).mpr ⟨p, hpq, rfl⟩

/-- The carrier of the copy again has `W`-faces. -/
theorem copyTuple_hasWLift (K : MatchingSectorUrsellTuple S₁.n S₁.Θ₁ S₁.Θ₂ S₁.matching)
    (hK : ClusterHasWLift R.W K) : ClusterHasWLift R.W (copyTuple R t ht K hK) := by
  intro p' hp'
  obtain ⟨p, hp, rfl⟩ := (R.mem_copyTuple_carrier t ht K hK p').mp hp'
  exact R.transferPlaquette_hasWLift (hK p hp) t ht

/-- Copying back with a region with the same `W` and the opposite shift returns the cluster. -/
theorem copyTuple_copyTuple (R' : ContourTransferRegion (sectorLattice S₂) (sectorLattice S₁))
    (hW : R'.W = R.W) (t' : Cube) (ht' : diagProj t' = 0) (htt : t' = -t)
    (K : MatchingSectorUrsellTuple S₁.n S₁.Θ₁ S₁.Θ₂ S₁.matching) (hK : ClusterHasWLift R.W K)
    (hK' : ClusterHasWLift R'.W (copyTuple R t ht K hK)) :
    copyTuple R' t' ht' (copyTuple R t ht K hK) hK' = K := by
  rcases K with ⟨k, xs⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  apply Subtype.ext
  show transferSupport R'.W _ _ t' (transferSupport R.W _ _ t (xs i).val) = (xs i).val
  rw [hW, htt]
  exact R.transferSupport_symm (hK.support i) t ht

end ContourTransferRegion

/-! ### Labels over a pattern and their connected lifts -/

/-- A connected lift of a carrier all of whose plaquettes have shifted `W`-faces consists of
`W`-faces after the same shift. -/
theorem connectedCarrierLift_wbond {L₁ L₂ : AddSubgroup Cube} (R : ContourTransferRegion L₁ L₂)
    (S : InterfaceMatchingSector) (hΓ : ∀ x ∈ S.periodLattice, x ∈ L₁ ∨ x ∈ L₂)
    (N : Finset (InterfaceCylinderPlaquette S)) (root : InterfaceCylinderLiftRoot S N) (g : Cube)
    (hN : ∀ r ∈ N, ∃ w, interfaceCylinderPlaquetteProjection S w = r ∧
      IsWBond R.W (interfaceTranslateBond g w))
    (hroot : IsWBond R.W (interfaceTranslateBond g root.val)) :
    ∀ b ∈ interfaceConnectedCarrierLift S N root, IsWBond R.W (interfaceTranslateBond g b) := by
  rintro b ⟨-, hreach⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  induction hreach with
  | refl => exact hroot
  | @tail a b' _ hstep ih =>
      obtain ⟨-, hb'N, -, hadj⟩ := hstep
      obtain ⟨w, hw, hwW⟩ := hN _ hb'N
      obtain ⟨x, hx, hbx⟩ := interfaceProjection_eq_iff_translate.mp hw.symm
      have hb'g : interfaceTranslateBond g b' =
          interfaceTranslateBond x (interfaceTranslateBond g w) := by
        rw [hbx, interfaceTranslateBond_add, interfaceTranslateBond_add, add_comm]
      have hadj' : TiltedIsing.PlaquetteAdj (interfaceTranslateBond g a)
          (interfaceTranslateBond g b') := plaquetteAdj_interfaceTranslate g hadj
      have hmeet := R.adj_meets ih (Or.inl hadj') hwW (hΓ x hx) hb'g
      rw [hb'g] at hmeet ⊢
      exact (R.translate_wbond hwW (hΓ x hx) hmeet).1

/-- If every carrier plaquette has a `W`-face, some period translate of the connected lift
consists of `W`-faces. -/
theorem connectedCarrierLift_wbond_exists {L₁ L₂ : AddSubgroup Cube}
    (R : ContourTransferRegion L₁ L₂) (S : InterfaceMatchingSector)
    (hΓ : ∀ x ∈ S.periodLattice, x ∈ L₁ ∨ x ∈ L₂)
    (N : Finset (InterfaceCylinderPlaquette S)) (root : InterfaceCylinderLiftRoot S N)
    (hN : ∀ r ∈ N, ∃ w, interfaceCylinderPlaquetteProjection S w = r ∧ IsWBond R.W w) :
    ∃ g ∈ S.periodLattice,
      ∀ b ∈ interfaceConnectedCarrierLift S N root, IsWBond R.W (interfaceTranslateBond g b) := by
  obtain ⟨w₀, hw₀, hw₀W⟩ := hN _ root.property
  obtain ⟨g, hg, hrg⟩ := interfaceProjection_eq_iff_translate.mp hw₀
  refine ⟨g, hg, connectedCarrierLift_wbond R S hΓ N root g ?_ (by rwa [← hrg])⟩
  intro r hr
  obtain ⟨w, hw, hwW⟩ := hN r hr
  refine ⟨interfaceTranslateBond (-g) w, ?_, ?_⟩
  · rw [interfaceCylinderPlaquetteProjection_translate S (S.periodLattice.neg_mem hg), hw]
  · rw [interfaceTranslateBond_add, neg_add_cancel, interfaceTranslateBond_zero]
    exact hwW

end
end TiltedIsing.Impl.Ising

end
