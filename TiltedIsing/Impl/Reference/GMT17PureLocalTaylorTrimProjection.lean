-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDerivativeLocalization
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorGevreySampler
public import TiltedIsing.Impl.Reference.GMT17PureLocalProjectedJetCoefficient

/-! # Smooth jet representatives on the retained shell

Sampling a translated derivative with the smooth plateau gives the same
retained modes as sampling the uncut field. This is an algebraic helper for
the Taylor differences in the construction, using GMT20 (6.37).
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann TwoBlock SiteCluster

variable (c0 : ℝ)

/-- The uncut field at a grid point is the evaluation of the jet generator. -/
theorem taylorJetReadout_generator_eq_translatedTaylorField {L : ℝ} (hL : L ≠ 0)
    {N : ℕ} (hN : 0 < N) (plus : Bool) (s : TaylorJetSite N) :
    taylorJetReadout c0 L N (taylorJetGenerator N plus s) =
      translatedTaylorField c0 L plus s.1.2 1 (taylorJetMultiplier s.2)
        (samplePoint L N s.1.1) := by
  rw [taylorJetReadout_generator]
  simp only [modeWeightedPositionField, translatedTaylorField, Pi.one_apply, mul_one,
    signedSamplePhase_eq_signedProbePhase hL hN]

/-- A translated coordinate jet represented on the grid with a smooth cutoff. -/
noncomputable def sampledTaylorJetField (L : ℝ) (N : ℕ) (plus : Bool) (w : ℤˣ)
    (a : TaylorJetOrder) (m : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : Algebra (taylorJetDim N) :=
  ∑ j : Fin N × Fin N,
    fourierProbeRow c0 L N plus (fun n =>
      m (adaptedMode L n) * signedProbePhase plus (adaptedMode L n) x) j •
      taylorJetGenerator N plus ((j, w), a)

/-- The finite Fourier identity for a sampled translated coordinate jet. -/
theorem taylorJetReadout_sampledTaylorJetField (L : ℝ) (N : ℕ) (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (plus : Bool) (w : ℤˣ) (a : TaylorJetOrder) (m : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    taylorJetReadout c0 L N (sampledTaylorJetField c0 L N plus w a m x) =
      translatedTaylorField c0 L plus w m (taylorJetMultiplier a) x := by
  simp only [sampledTaylorJetField, map_sum, map_smul, taylorJetReadout_generator]
  rw [sum_fourierProbeRow_smul_weightedField c0 L N hN hgrid]
  unfold translatedTaylorField
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_assoc]

/-- A cutoff equal to one on the retained frequencies may be inserted on
any translated jet, including a jet with a directional multiplier. -/
theorem projectPureLocalModes_translatedTaylorField_of_plateau (L : ℝ)
    (S : Finset (Fin (irDim c0 L))) (plus : Bool) (w : ℤˣ)
    (m F : ℝ × ℝ → ℂ) (x : ℝ × ℝ)
    (hm : ∀ i ∈ S, m (adaptedMode L ((irEquiv c0 L).symm i).1.1) = 1) :
    projectPureLocalModes S (translatedTaylorField c0 L plus w m F x) =
      projectPureLocalModes S (translatedTaylorField c0 L plus w 1 F x) := by
  classical
  simp only [translatedTaylorField, map_sum, map_smul]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [phiMode, dif_pos hn, projectPureLocalModes_phi]
  let i := irEquiv c0 L (⟨n, hn⟩, w)
  by_cases hi : i ∈ S
  · have h := hm i hi
    dsimp only [i] at h
    rw [Equiv.symm_apply_apply] at h
    simp only [h, Pi.one_apply]
  · rw [if_neg hi, smul_zero, smul_zero]

/-- The smooth sampler represents the uncut translated jet on the full
retained set of the next scale. -/
theorem project_taylorJetReadout_sampledTaylorJetField (hc : 0 < c0)
    (L : ℝ) (N k : ℕ) (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (plus : Bool) (w : ℤˣ) (a : TaylorJetOrder) (x : ℝ × ℝ) :
    projectPureLocalModes (lowShellModes c0 L (k + 1))
        (taylorJetReadout c0 L N (sampledTaylorJetField c0 L N plus w a
          (fun q => taylorSamplingProfile c0 ((2 : ℝ) ^ k • q)) x)) =
      projectPureLocalModes (lowShellModes c0 L (k + 1))
        (translatedTaylorField c0 L plus w 1 (taylorJetMultiplier a) x) := by
  rw [taylorJetReadout_sampledTaylorJetField c0 L N hN hgrid]
  exact projectPureLocalModes_translatedTaylorField_of_plateau c0 L _ plus w _ _ x
    (taylorSamplingProfile_eq_one_on_lowShellModes_succ c0 hc L k)

end TiltedIsing.Impl.Reference.GMT20Parameters
