-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionPlanarVerticalLift
public import TiltedIsing.Impl.Sos.PlanarHistoryReferenceTransport

/-! # Admissibility of the vertical reference swap

The first-exit step for the vertical stage of the planar reference swap
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). The agreement hypothesis is a local proof ingredient;
deriving it from a common carried pattern is a separate obligation.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical

/-- A vertical fiber rebase is admissible when the old and new stage references
agree on the radius-two neighborhood of its actual support. -/
theorem interfacePlanarSwapVertical_admissible_of_localAgreement
    (I τ : Cube → Bool) (h : Square → ℤ)
    (hI : PlaneNoBubble I)
    (hloc : ∀ c, axisPlanePoint 2 c ∈ nbhd2 (axisDefectSupport 2 I τ) →
      τ c = sosSpin h c) :
    AdmissibleOneStep (planarHistory_rebaseSpin 2 I τ (sosSpin h)) := by
  let D := axisDefectSupport 2 I τ
  let J := planarHistory_rebaseSpin 2 I τ (sosSpin h)
  refine interfacePerturbedPlanarVerticalLift_admissible_of_firstExit I J D h hI ?_ ?_ ?_
  · intro c hc
    have hc' : axisPlanePoint 2 c ∈ axisDefectSupport 2 I τ := hc
    simp [J, planarHistory_rebaseSpin, hc']
  · intro c hc
    simp [J, planarHistory_rebaseSpin, D, show axisPlanePoint 2 c = squareOfCube c from rfl, hc]
  · intro c d hc hd hadj
    have hrel := starAdj_squareProjection hadj
    have hdist : sqStarDist (squareOfCube d) (squareOfCube c) ≤ 2 := by
      rcases hrel with he | he
      · rw [← he]
        simp [sqStarDist_eq_supDist]
      · rw [sqStarDist_eq_supDist, (sqStarGraph.adj_symm he).2]
        decide
    have hn : axisPlanePoint 2 d ∈ nbhd2 D :=
      mem_nbhd2_of_sqStarDist_le hc hdist
    have heq := hloc d hn
    have hoff : I d = τ d := planarHistory_eq_off_support 2 I τ d hd
    have hj : J d = sosSpin h d := by
      simp [J, planarHistory_rebaseSpin, D, show axisPlanePoint 2 d = squareOfCube d from rfl, hd]
    exact hoff.trans (heq.trans hj.symm)

/-- The vertical-stage excess is unchanged by the same local reference swap. -/
theorem interfacePlanarSwapVertical_excess_of_localAgreement
    (I τ ρ : Cube → Bool)
    (hloc : ∀ c, axisPlanePoint 2 c ∈ nbhd2 (axisDefectSupport 2 I τ) → τ c = ρ c) :
    (∑' b : Bond, sosLocalityBondWeight (planarHistory_rebaseSpin 2 I τ ρ) ρ b) =
      ∑' b : Bond, sosLocalityBondWeight I τ b := by
  exact tsum_congr (planarHistory_rebaseSpin_bondWeight 2 I τ ρ hloc)

end TiltedIsing.Impl.Interface
