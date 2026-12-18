-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3CommonUpperWindow

/-! # The common finite window from the two independent site cutoffs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The common upper window is the portion of the original plane window
in the pinned quarter-period ball whose complete ordered assignment is
present on the quotient. Strict inequality leaves the boundary in the
complement. -/
@[expose] noncomputable def physicalT3CommonShortWindow
    (T : RGTorusShape) {q : ℕ} (root : Pt)
    (P : Finset (Fin (q + q) → JetLeg × Pt))
    (N : Finset (Fin (q + q) → JetLeg × Q[T])) :
    Finset (Fin (q + q) → JetLeg × Pt) :=
  P.filter fun z =>
    (∀ j, momentumNorm (rgIntegerDisplacement
      (torusFirstStepModeCoordinates.symm ((z j).2 - root))) < vacuumTreeSystole T / 4) ∧
      (physicalT3QuotientLeg Γ[T] ∘ z) ∈ N

/-- Both projections of the common window are sections of their original
cutoffs. Projection has an inverse on its image, preserving every slot
of the physical ordered assignment. -/
theorem physicalT3CommonShortWindow_spec
    (T : RGTorusShape) {q : ℕ} (root : Pt)
    (P : Finset (Fin (q + q) → JetLeg × Pt))
    (N : Finset (Fin (q + q) → JetLeg × Q[T])) :
    let W := physicalT3CommonShortWindow T root P N
    W ⊆ P ∧ physicalT3ProjectInternalWindow T W ⊆ N ∧
      ∀ z ∈ W, ∀ j, momentumNorm (rgIntegerDisplacement
        (torusFirstStepModeCoordinates.symm ((z j).2 - root))) < vacuumTreeSystole T / 4 := by
  intro W
  refine ⟨Finset.filter_subset _ _, ?_, fun z hz => (Finset.mem_filter.mp hz).2.1⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  exact (Finset.mem_filter.mp hz).2.2

/-- Lift each native coordinate by the shortest displacement from the
pin. The canonical lift preserves the ordered native leg label. -/
@[expose] noncomputable def physicalT3CanonicalWindowLeg
    (T : RGTorusShape) (root : Pt) (l : JetLeg × Q[T]) : JetLeg × Pt :=
  let δ := (torusFirstStepModeQuotientEquiv T).symm (l.2 - (root : Q[T]))
  (l.1, torusFirstStepModeCoordinates (finiteVolumeJetShortestLift (rgPeriodLattice T.basis) δ) + root)

/-- The pinned representative projects to the original quotient leg. -/
theorem physicalT3CanonicalWindowLeg_project
    (T : RGTorusShape) (root : Pt) (l : JetLeg × Q[T]) :
    physicalT3QuotientLeg Γ[T] (physicalT3CanonicalWindowLeg T root l) = l := by
  let δ := (torusFirstStepModeQuotientEquiv T).symm (l.2 - (root : Q[T]))
  let y := finiteVolumeJetShortestLift (rgPeriodLattice T.basis) δ
  have hy : (y : HexCoord ⧸ rgPeriodLattice T.basis) = δ :=
    (infraredTorus_minimal_lift _ _).choose_spec.1
  have hmode : (torusFirstStepModeCoordinates y : Q[T]) = l.2 - (root : Q[T]) :=
    (congrArg (torusFirstStepModeQuotientEquiv T) hy).trans (AddEquiv.apply_symm_apply _ _)
  exact Prod.ext rfl (by
    change ((torusFirstStepModeCoordinates y + root : Pt) : Q[T]) = l.2
    rw [QuotientAddGroup.mk_add, hmode, sub_add_cancel])

/-- On a short leg, the canonical representative recovers its original
planar position. -/
theorem physicalT3CanonicalWindowLeg_of_short
    (T : RGTorusShape) (root : Pt) (l : JetLeg × Pt)
    (hs : momentumNorm (rgIntegerDisplacement
      (torusFirstStepModeCoordinates.symm (l.2 - root))) < vacuumTreeSystole T / 4) :
    physicalT3CanonicalWindowLeg T root (physicalT3QuotientLeg Γ[T] l) = l := by
  let d := torusFirstStepModeCoordinates.symm (l.2 - root)
  have hd : (torusFirstStepModeQuotientEquiv T).symm ((l.2 : Q[T]) - (root : Q[T])) =
      (d : HexCoord ⧸ rgPeriodLattice T.basis) := by
    apply (torusFirstStepModeQuotientEquiv T).injective
    rw [AddEquiv.apply_symm_apply, ← QuotientAddGroup.mk_sub]
    exact (congrArg (fun x : Pt => (x : Q[T])) (AddEquiv.apply_symm_apply _ _)).symm
  have hs' : 2 * momentumNorm (rgIntegerDisplacement d) < vacuumTreeSystole T := by
    have hn := momentumNorm_nonneg (rgIntegerDisplacement d)
    change momentumNorm (rgIntegerDisplacement d) < vacuumTreeSystole T / 4 at hs
    linarith
  refine Prod.ext rfl ?_
  change torusFirstStepModeCoordinates (finiteVolumeJetShortestLift (rgPeriodLattice T.basis)
    ((torusFirstStepModeQuotientEquiv T).symm ((l.2 : Q[T]) - (root : Q[T])))) + root = l.2
  rw [hd, finiteVolumeJetShortestLift_eq_of_short _ _ (vacuumTreeSystole_spec T).2 _ hs',
    show torusFirstStepModeCoordinates d = l.2 - root from AddEquiv.apply_symm_apply _ _,
    sub_add_cancel]

/-- Quotient membership in the common window is tested with its canonical
lift in the original plane cutoff. The test covers the full ordered
assignment at once. -/
theorem physicalT3_mem_projectCommonShortWindow_iff
    (T : RGTorusShape) {q : ℕ} (root : Pt)
    (P : Finset (Fin (q + q) → JetLeg × Pt))
    (N : Finset (Fin (q + q) → JetLeg × Q[T]))
    (y : Fin (q + q) → JetLeg × Q[T]) :
    let lift := physicalT3CanonicalWindowLeg T root ∘ y
    y ∈ physicalT3ProjectInternalWindow T (physicalT3CommonShortWindow T root P N) ↔
      y ∈ N ∧ lift ∈ P ∧ ∀ j, momentumNorm (rgIntegerDisplacement
        (torusFirstStepModeCoordinates.symm ((lift j).2 - root))) < vacuumTreeSystole T / 4 := by
  intro lift
  have hproj : physicalT3QuotientLeg Γ[T] ∘ lift = y :=
    funext fun j => physicalT3CanonicalWindowLeg_project T root (y j)
  constructor
  · intro hy
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hy
    obtain ⟨hzP, hs, hzN⟩ := Finset.mem_filter.mp hz
    have hl : lift = z := by
      change physicalT3CanonicalWindowLeg T root ∘ y = z
      rw [← hzy]
      exact funext fun j => physicalT3CanonicalWindowLeg_of_short T root (z j) (hs j)
    exact ⟨hzy ▸ hzN, hl.symm ▸ hzP, hl.symm ▸ hs⟩
  · rintro ⟨hyN, hyP, hs⟩
    exact Finset.mem_image.mpr ⟨lift, Finset.mem_filter.mpr ⟨hyP, hs, hproj.symm ▸ hyN⟩, hproj⟩

/-- Match the original plane assignments with the native quotient
assignments whose pinned canonical representatives lie in both cutoffs. -/
@[expose] noncomputable def physicalT3CommonShortWindowEquiv
    (T : RGTorusShape) {q : ℕ} (root : Pt)
    (P : Finset (Fin (q + q) → JetLeg × Pt))
    (N : Finset (Fin (q + q) → JetLeg × Q[T])) :
    let lift (y : Fin (q + q) → JetLeg × Q[T]) := physicalT3CanonicalWindowLeg T root ∘ y
    ↥(physicalT3CommonShortWindow T root P N) ≃
      {y // y ∈ N ∧ lift y ∈ P ∧ ∀ j, momentumNorm (rgIntegerDisplacement
        (torusFirstStepModeCoordinates.symm (((lift y) j).2 - root))) < vacuumTreeSystole T / 4} :=
  (physicalT3ShortInternalWindowEquiv T (physicalT3CommonShortWindow T root P N) root
    (physicalT3CommonShortWindow_spec T root P N).2.2).trans
    (Equiv.subtypeEquivRight (physicalT3_mem_projectCommonShortWindow_iff T root P N))

end TiltedIsing.Impl.RG.Packet3

