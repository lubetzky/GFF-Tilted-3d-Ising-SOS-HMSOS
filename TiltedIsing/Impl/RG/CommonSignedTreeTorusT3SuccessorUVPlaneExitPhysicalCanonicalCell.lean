-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalFastAnchor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3CanonicalShortWindow
import Mathlib.Tactic

/-! # The canonical cell of the plane-exit window and its distance from the anchors

The canonical cell around a root `r₀` (in Kasteleyn mode coordinates) is the set of positions that
are their own canonical representative, `physicalT3CanonicalWindowLeg T r₀` of their class. A
position outside the cell has torus-minimal lift different from itself, hence lies at distance at
least half the systole of the period lattice from `r₀`. If the planar inputs are supported within a
quarter of the systole of the root, a position outside the cell is at distance at least a quarter
of the systole from the finite anchor set (`hΩ` of `…CapCell`).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

theorem torusFirstStepModeCoordinates_apply (z : HexCoord) :
    torusFirstStepModeCoordinates z = (z.1, -z.2) := rfl

theorem torusFirstStepModeCoordinates_symm_apply (z : Pt) :
    torusFirstStepModeCoordinates.symm z = (z.1, -z.2) := rfl

theorem firstIntegrationLatticeLength_mode (z : HexCoord) :
    firstIntegrationLatticeLength (torusFirstStepModeCoordinates z) =
      firstIntegrationLatticeLength z := by
  simp [firstIntegrationLatticeLength, momentumNorm, torusFirstStepModeCoordinates_apply]

theorem firstIntegrationLatticeLength_mode_symm (z : Pt) :
    firstIntegrationLatticeLength (torusFirstStepModeCoordinates.symm z) =
      firstIntegrationLatticeLength z := by
  simp [firstIntegrationLatticeLength, momentumNorm, torusFirstStepModeCoordinates_symm_apply]

theorem firstIntegrationLatticeLength_sub_le (x y : Pt) :
    firstIntegrationLatticeLength (x - y) ≤
      firstIntegrationLatticeLength x + firstIntegrationLatticeLength y := by
  have h := firstIntegrationLatticeLength_add_le x (-y)
  rwa [firstIntegrationLatticeLength_neg, ← sub_eq_add_neg] at h

/-- The canonical cell around `r₀`: the positions that are their own canonical representative in
the sense of `physicalT3CanonicalWindowLeg` (the representative of a class shortest from `r₀`). -/
@[expose] def uvPlaneCanonicalCell (T : RGTorusShape) (r₀ : Pt) (p : Pt) : Prop :=
  (physicalT3CanonicalWindowLeg T r₀
    ((jetBlackLabel 0, JetMultiIndex.zero), (p : Q[T]))).2 = p

private theorem uvPlaneCanonicalCell_quot (T : RGTorusShape) (r₀ p : Pt) :
    (torusFirstStepModeQuotientEquiv T).symm ((p : Q[T]) - (r₀ : Q[T])) =
      ((torusFirstStepModeCoordinates.symm (p - r₀) : HexCoord) : X[T]) := by
  apply (torusFirstStepModeQuotientEquiv T).injective
  rw [AddEquiv.apply_symm_apply, ← QuotientAddGroup.mk_sub]
  exact (congrArg (fun x : Pt => (x : Q[T])) (AddEquiv.apply_symm_apply _ _)).symm

/-- The cell in terms of the shortest lift of the plane displacement from the root. -/
theorem uvPlaneCanonicalCell_iff (T : RGTorusShape) (r₀ p : Pt) :
    uvPlaneCanonicalCell T r₀ p ↔
      finiteVolumeJetShortestLift (rgPeriodLattice T.basis)
        ((torusFirstStepModeCoordinates.symm (p - r₀) : HexCoord) : X[T]) =
          torusFirstStepModeCoordinates.symm (p - r₀) := by
  unfold uvPlaneCanonicalCell physicalT3CanonicalWindowLeg
  simp only [uvPlaneCanonicalCell_quot]
  constructor
  · intro h
    exact (AddEquiv.eq_symm_apply _).mpr (eq_sub_of_add_eq h)
  · intro h
    rw [h]
    change torusFirstStepModeCoordinates (torusFirstStepModeCoordinates.symm (p - r₀)) + r₀ = p
    rw [AddEquiv.apply_symm_apply, sub_add_cancel]

/-- Positions strictly within half the systole of the root lie in the cell. -/
theorem uvPlaneCanonicalCell_of_short (T : RGTorusShape) (r₀ p : Pt)
    (h : 2 * firstIntegrationLatticeLength (p - r₀) < vacuumTreeSystole T) :
    uvPlaneCanonicalCell T r₀ p := by
  rw [uvPlaneCanonicalCell_iff]
  exact finiteVolumeJetShortestLift_eq_of_short _ _ (vacuumTreeSystole_spec T).2 _
    (by
      change 2 * firstIntegrationLatticeLength (torusFirstStepModeCoordinates.symm (p - r₀)) <
        vacuumTreeSystole T
      rwa [firstIntegrationLatticeLength_mode_symm])

theorem vacuumTreeSystole_nonneg (T : RGTorusShape) : 0 ≤ vacuumTreeSystole T := by
  obtain ⟨p, _, hp⟩ := (vacuumTreeSystole_spec T).1
  rw [hp]
  exact momentumNorm_nonneg _

/-- A position outside the canonical cell is at distance at least half the systole from the root. -/
theorem uvPlaneCanonicalCell_not_length (T : RGTorusShape) (r₀ p : Pt)
    (h : ¬ uvPlaneCanonicalCell T r₀ p) :
    vacuumTreeSystole T / 2 ≤ firstIntegrationLatticeLength (p - r₀) := by
  rw [uvPlaneCanonicalCell_iff] at h
  set d : HexCoord := torusFirstStepModeCoordinates.symm (p - r₀) with hd
  set y := finiteVolumeJetShortestLift (rgPeriodLattice T.basis) (d : X[T]) with hy
  have hyq : (y : X[T]) = (d : X[T]) := (infraredTorus_minimal_lift _ _).choose_spec.1
  have hmin : firstIntegrationLatticeLength y ≤ firstIntegrationLatticeLength d :=
    (infraredTorus_minimal_lift _ (d : X[T])).choose_spec.2 d rfl
  have hmem : y - d ∈ rgPeriodLattice T.basis := QuotientAddGroup.eq_iff_sub_mem.mp hyq
  have hne : (⟨y - d, hmem⟩ : rgPeriodLattice T.basis) ≠ 0 := by
    intro h0
    apply h
    have : y - d = 0 := congrArg Subtype.val h0
    exact sub_eq_zero.mp this
  have hsys := (vacuumTreeSystole_spec T).2 ⟨y - d, hmem⟩ hne
  have hl : vacuumTreeSystole T ≤ firstIntegrationLatticeLength (y - d) := hsys
  have h2 := firstIntegrationLatticeLength_sub_le y d
  have hdl : firstIntegrationLatticeLength d = firstIntegrationLatticeLength (p - r₀) :=
    firstIntegrationLatticeLength_mode_symm _
  linarith

/-- The anchors used for the canonical cell: the root and the primitive sites of the inputs. -/
@[expose] noncomputable def uvPlaneRootAnchors (root : HexCoord)
    (inputs : Finset TorusFirstTreesPlanarInput) : Finset Pt :=
  insert (torusFirstStepModeCoordinates root) (uvPlaneAnchorSites inputs)

theorem uvPlaneRootAnchors_nonempty (root : HexCoord) (inputs : Finset TorusFirstTreesPlanarInput) :
    (uvPlaneRootAnchors root inputs).Nonempty :=
  ⟨_, Finset.mem_insert_self _ _⟩

theorem uvPlaneAnchorSites_subset_rootAnchors (root : HexCoord)
    (inputs : Finset TorusFirstTreesPlanarInput) :
    uvPlaneAnchorSites inputs ⊆ uvPlaneRootAnchors root inputs :=
  Finset.subset_insert _ _

/-- Every anchor lies within a quarter of the systole of the root, when the inputs do. -/
theorem uvPlaneRootAnchors_close (T : RGTorusShape) (root : HexCoord)
    (inputs : Finset TorusFirstTreesPlanarInput)
    (hroot : ∀ P ∈ inputs, ∀ x ∈ P.support,
      momentumNorm (rgIntegerDisplacement (x.1 - root)) < vacuumTreeSystole T / 4) :
    ∀ y ∈ uvPlaneRootAnchors root inputs,
      firstIntegrationLatticeLength (y - torusFirstStepModeCoordinates root) ≤
        vacuumTreeSystole T / 4 := by
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · have h0 : firstIntegrationLatticeLength (0 : Pt) = 0 := by
      simp [firstIntegrationLatticeLength, momentumNorm]
    rw [sub_self, h0]
    exact div_nonneg (vacuumTreeSystole_nonneg T) (by norm_num)
  · obtain ⟨P, hP, hyP⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hyP
    have h := hroot P hP v hv
    rw [← map_sub, firstIntegrationLatticeLength_mode]
    exact h.le

/-- `hΩ` for the canonical cell: with the inputs supported within a quarter of the systole of the
root, a position outside the cell is at distance at least a quarter of the systole from the
anchors. -/
theorem uvPlaneCanonicalCell_hΩ (T : RGTorusShape) (root : HexCoord)
    (inputs : Finset TorusFirstTreesPlanarInput)
    (hroot : ∀ P ∈ inputs, ∀ x ∈ P.support,
      momentumNorm (rgIntegerDisplacement (x.1 - root)) < vacuumTreeSystole T / 4) :
    ∀ q, ¬ uvPlaneCanonicalCell T (torusFirstStepModeCoordinates root) q →
      vacuumTreeSystole T / 4 ≤
        uvPlaneAnchorDist (uvPlaneRootAnchors root inputs)
          (uvPlaneRootAnchors_nonempty root inputs) q := by
  intro q hq
  have h1 := uvPlaneCanonicalCell_not_length T _ q hq
  unfold uvPlaneAnchorDist
  rw [Finset.le_inf'_iff]
  intro y hy
  have h2 := uvPlaneRootAnchors_close T root inputs hroot y hy
  have h3 := firstIntegrationLatticeLength_sub_le (q - y) (torusFirstStepModeCoordinates root - y)
  have h4 : q - y - (torusFirstStepModeCoordinates root - y) = q - torusFirstStepModeCoordinates root := by
    abel
  rw [h4, firstIntegrationLatticeLength_sub_comm (torusFirstStepModeCoordinates root) y] at h3
  linarith

end TiltedIsing.Impl.RG.Packet3
