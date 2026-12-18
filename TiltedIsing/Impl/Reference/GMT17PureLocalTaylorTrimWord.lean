-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTrimProjection

/-! # Signed Taylor trimming of a finite jet word

The displacement is lifted to the nearest torus representative, carrying
its antiperiodic sign. The zeroth- and first-order local terms are made of
jets at the anchor. The remainder uses the smooth sampler from the
 construction and the Taylor rule of GMT20 (6.37).
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann TwoBlock SiteCluster

variable (c0 : ℝ)

/-- Readout in the modes retained after the current scale. -/
noncomputable def retainedTaylorJetReadout (L : ℝ) (N k : ℕ) :
    Algebra (taylorJetDim N) →ₐ[ℂ] Alg (irDim c0 L) :=
  (projectPureLocalModes (lowShellModes c0 L (k + 1))).comp (taylorJetReadout c0 L N)

/-- The fixed smooth cutoff used in the Taylor replacement fields. -/
noncomputable def taylorTrimCutoff (k : ℕ) (q : ℝ × ℝ) : ℂ :=
  taylorSamplingProfile c0 ((2 : ℝ) ^ k • q)

private theorem taylorJetMultiplier_zero (q : ℝ × ℝ) :
    taylorJetMultiplier (0, 0) q = 1 := by simp [taylorJetMultiplier]

private theorem retainedTaylorJetReadout_translated {L : ℝ} (hL : L ≠ 0)
    (N k : ℕ) (hN : 0 < N) (hc : 0 < c0) (plus : Bool)
    (w : ℤˣ) (a : TaylorJetOrder) (j : Fin N × Fin N) :
    retainedTaylorJetReadout c0 L N k (taylorJetGenerator N plus ((j, w), a)) =
      projectPureLocalModes (lowShellModes c0 L (k + 1))
        (translatedTaylorField c0 L plus w (taylorTrimCutoff c0 k)
          (taylorJetMultiplier a) (samplePoint L N j)) := by
  rw [retainedTaylorJetReadout, AlgHom.comp_apply,
    taylorJetReadout_generator_eq_translatedTaylorField c0 hL hN]
  exact (projectPureLocalModes_translatedTaylorField_of_plateau c0 L _ plus w
    (taylorTrimCutoff c0 k) _ _ (taylorSamplingProfile_eq_one_on_lowShellModes_succ c0 hc L k)).symm

/-- A zeroth-order site is the sum of its signed anchored value and its
sampled first Taylor difference on the retained modes. -/
theorem retainedTaylorJetReadout_value_first {L : ℝ} (hL : 0 < L) (N k : ℕ)
    (hN : 0 < N) (hc : 0 < c0)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (plus : Bool) (w : ℤˣ) (a j : Fin N × Fin N) :
    let x := samplePoint L N a
    let d := samplePoint L N j - x
    retainedTaylorJetReadout c0 L N k (taylorJetGenerator N plus ((j, w), (0, 0))) =
      retainedTaylorJetReadout c0 L N k (imageSign (nearestTaylorPeriod L d) •
        (taylorJetGenerator N plus ((a, w), (0, 0)) +
          firstTaylorJetField c0 L N plus w (taylorTrimCutoff c0 k) x
            (nearestTaylorDisplacement L d))) := by
  dsimp only
  let x := samplePoint L N a
  let d := samplePoint L N j - x
  let m := taylorTrimCutoff c0 k
  have h := translatedTaylorField_eq_nearest_firstTaylor c0 hL N hN hgrid plus w m x d
  have hpos : x + d = samplePoint L N j := by dsimp [d]; abel
  rw [hpos] at h
  have hm : taylorJetMultiplier (0, 0) = (1 : (ℝ × ℝ) → ℂ) :=
    funext taylorJetMultiplier_zero
  simp only [map_smul, map_add, retainedTaylorJetReadout_translated c0 hL.ne' N k hN hc,
    hm]
  simpa only [map_smul, map_add, retainedTaylorJetReadout, AlgHom.comp_apply] using
    congrArg (projectPureLocalModes (lowShellModes c0 L (k + 1))) h

private theorem retainedTaylorJetReadout_directional {L : ℝ} (hL : L ≠ 0)
    (N k : ℕ) (hN : 0 < N) (hc : 0 < c0) (plus : Bool)
    (w : ℤˣ) (a : Fin N × Fin N) (d : ℝ × ℝ) :
    retainedTaylorJetReadout c0 L N k (directionalJetOne N plus (a, w) d) =
      projectPureLocalModes (lowShellModes c0 L (k + 1))
        (translatedTaylorField c0 L plus w (taylorTrimCutoff c0 k) (directionalProbe plus d)
          (samplePoint L N a)) := by
  rw [retainedTaylorJetReadout, AlgHom.comp_apply, taylorJetReadout_directionalJetOne,
    projectPureLocalModes_translatedTaylorField_of_plateau c0 L _ plus w _ _ _
      (taylorSamplingProfile_eq_one_on_lowShellModes_succ c0 hc L k)]
  congr 1
  unfold modeWeightedPositionField translatedTaylorField
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [signedSamplePhase_eq_signedProbePhase hL hN]
  simp only [Pi.one_apply, mul_one]

/-- A zeroth-order site is the signed affine jet plus the second Taylor
difference, with equality on the retained modes. -/
theorem retainedTaylorJetReadout_value_second {L : ℝ} (hL : 0 < L) (N k : ℕ)
    (hN : 0 < N) (hc : 0 < c0)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (plus : Bool) (w : ℤˣ) (a j : Fin N × Fin N) :
    let x := samplePoint L N a
    let d := samplePoint L N j - x
    let e := nearestTaylorDisplacement L d
    retainedTaylorJetReadout c0 L N k (taylorJetGenerator N plus ((j, w), (0, 0))) =
      retainedTaylorJetReadout c0 L N k (imageSign (nearestTaylorPeriod L d) •
        (taylorJetGenerator N plus ((a, w), (0, 0)) + directionalJetOne N plus (a, w) e +
          secondTaylorJetField c0 L N plus w (taylorTrimCutoff c0 k) x e)) := by
  dsimp only
  let x := samplePoint L N a
  let d := samplePoint L N j - x
  let m := taylorTrimCutoff c0 k
  have h := translatedTaylorField_eq_nearest_secondTaylor c0 hL N hN hgrid plus w m x d
  dsimp only at h
  have hpos : x + d = samplePoint L N j := by dsimp [d]; abel
  rw [hpos] at h
  have hm : taylorJetMultiplier (0, 0) = (1 : (ℝ × ℝ) → ℂ) :=
    funext taylorJetMultiplier_zero
  simp only [map_smul, map_add, retainedTaylorJetReadout_translated c0 hL.ne' N k hN hc,
    retainedTaylorJetReadout_directional c0 hL.ne' N k hN hc, hm]
  simpa only [map_smul, map_add, retainedTaylorJetReadout, AlgHom.comp_apply] using
    congrArg (projectPureLocalModes (lowShellModes c0 L (k + 1))) h

/-- A first-coordinate jet has its signed derivative value at the anchor
plus a sampled first difference carrying two derivatives. -/
theorem retainedTaylorJetReadout_derivative_first {L : ℝ} (hL : 0 < L) (N k : ℕ)
    (hN : 0 < N) (hc : 0 < c0)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (plus : Bool) (w : ℤˣ) (axis : Bool) (a j : Fin N × Fin N) :
    let x := samplePoint L N a
    let d := samplePoint L N j - x
    retainedTaylorJetReadout c0 L N k (taylorJetGenerator N plus ((j, w), taylorCoordinateOrder axis)) =
      retainedTaylorJetReadout c0 L N k (imageSign (nearestTaylorPeriod L d) •
        (taylorJetGenerator N plus ((a, w), taylorCoordinateOrder axis) +
          firstTaylorDerivativeJetField c0 L N plus w axis (taylorTrimCutoff c0 k) x
            (nearestTaylorDisplacement L d))) := by
  dsimp only
  let x := samplePoint L N a
  let d := samplePoint L N j - x
  let z := nearestTaylorPeriod L d
  let e := nearestTaylorDisplacement L d
  let m := taylorTrimCutoff c0 k
  let F := taylorJetMultiplier (taylorCoordinateOrder axis)
  have hpos : samplePoint L N j = (x + e) + (L * (z.1 : ℝ), L * (z.2 : ℝ)) := by
    dsimp [e, nearestTaylorDisplacement, d, z]
    abel
  simp only [map_smul, map_add, retainedTaylorJetReadout_translated c0 hL.ne' N k hN hc]
  change projectPureLocalModes _ (translatedTaylorField c0 L plus w m F (samplePoint L N j)) =
    imageSign z • (projectPureLocalModes _ (translatedTaylorField c0 L plus w m F x) +
      projectPureLocalModes _ (taylorJetReadout c0 L N
        (firstTaylorDerivativeJetField c0 L N plus w axis m x e)))
  rw [hpos, translatedTaylorField_add_period c0 hL.ne', map_smul,
    taylorJetReadout_firstTaylorDerivativeJetField c0 L N hN hgrid, map_sub]
  congr 1
  abel

end TiltedIsing.Impl.Reference.GMT20Parameters
