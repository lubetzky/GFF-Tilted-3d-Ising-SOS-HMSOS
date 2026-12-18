-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalStep
public import TiltedIsing.Impl.Reference.GMT17PureLocalResidualLimit

/-! # Readout of the anchored local branch

The centered sampler sees the local polynomial exactly above the dyadic
size threshold. Its entire error relative to the anchored Taylor jets
is the centered readout of the averaged irrelevant representative.
This is the finite-volume readout step and GMT20 Appendix B
(arXiv:1904.07526).
-/

public section

open Filter Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The difference of the actual readout and the anchored local jet is
the readout of the irrelevant term in a retained-mode decomposition. -/
theorem finiteLocalValues_sub_anchored_eq_of_projected_split
    (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (k : ℕ)
    (hsize : (2 * Real.pi / c0) * 2 ^ k ≤ L)
    (V I : Alg (irDim c0 L)) (r : LocalValues)
    (h : projectPureLocalModes (lowShellModes c0 L k) V =
      projectPureLocalModes (lowShellModes c0 L k) (I + localValuesPolynomial c0 L r)) :
    localValuesDifference (finiteLocalValues c0 L V) r = finiteLocalValues c0 L I := by
  have hcorner := minimalModes_mem_lowShellModes_of_dyadic_size c0 hc hL k hsize
  have hread (W : Alg (irDim c0 L)) :=
    finiteLocalValues_projectPureLocalModes c0 (lowShellModes c0 L k) W hcorner
  have he := congrArg (finiteLocalValues c0 L) h
  rw [hread, hread] at he
  have hr : finiteLocalValues c0 L (localValuesPolynomial c0 L r) = r :=
    finiteLocalValues_local c0 hL r.nu r.grad r.quartic
      (hcorner (0, 0) (by simp)).choose (hcorner (-1, 0) (by simp)).choose
      (hcorner (0, -1) (by simp)).choose (hcorner (-1, -1) (by simp)).choose
  calc
    _ = localValuesDifference (finiteLocalValues c0 L (I + localValuesPolynomial c0 L r))
        (finiteLocalValues c0 L (localValuesPolynomial c0 L r)) := congrArg₂ localValuesDifference he hr.symm
    _ = _ := by rw [← finiteLocalValues_sub, add_sub_cancel_right]

/-- Read out the actual next potential using the anchored local branch,
with the full finite-size readout error isolated in the averaged trim. -/
theorem pureLocalPotential_succ_readout_sub_anchored_of_summable
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    (t : ℝ) (J : ℕ) {L : ℝ} (hL : 0 < L)
    (hsize : (2 * Real.pi / c0) * 2 ^ (J + 1) ≤ L) {N : ℕ} (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (hV : scalarPart (P.pureLocalPotential c0 t J L) = 0)
    (Y : Algebra (taylorJetDim N))
    (hrep : restrictSiteModes (lowShellModes c0 L J) (P.splitPureLocalStepInput c0 t J L) =
      restrictSiteModes (lowShellModes c0 L J) (ExteriorAlgebra.map
        (firstStepGaussianLinearGeneratorMap (taylorJetProbe c0 L N false)
          (taylorJetProbe c0 L N true)) Y))
    (htrans : ∀ a : Fin N × Fin N, taylorJetTranslate a Y = Y)
    (hchiral : ∀ u, siteScaleBy (taylorJetChiralWeight u) Y = Y)
    (hSum : ∀ U, Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord U
      (siteLogCoefficient (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.pureLocalStepCovariance c0 t J L)) Y n)‖) :
    let Z := siteLogSum (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.pureLocalStepCovariance c0 t J L)) Y
    let z := (monomialBasis (taylorJetDim N)).coord ∅ Z
    let U := Z - algebraMap ℂ (Algebra (taylorJetDim N)) z
    let I := taylorJetGridAverage N (taylorTrimLinear c0 L J false U)
    scalarPart (P.pureLocalStepArgument c0 t J L) = Complex.exp z ∧
      ∃ r : LocalValues,
        projectPureLocalModes (lowShellModes c0 L (J + 1)) (P.pureLocalPotential c0 t (J + 1) L) =
          projectPureLocalModes (lowShellModes c0 L (J + 1))
            (taylorJetReadout c0 L N I + localValuesPolynomial c0 L r) ∧
        localValuesDifference (finiteLocalValues c0 L (P.pureLocalPotential c0 t (J + 1) L)) r =
          finiteLocalValues c0 L (taylorJetReadout c0 L N I) := by
  obtain ⟨hvac, r, hsplit⟩ :=
    P.pureLocalPotential_succ_eq_averagedLocal_of_summable c0 hc t J hL hN hgrid hV
      Y hrep htrans hchiral hSum
  exact ⟨hvac, r, hsplit,
    finiteLocalValues_sub_anchored_eq_of_projected_split c0 hc hL (J+1) hsize _ _ r hsplit⟩

/-- Transfer planar anchored jet limits through the retained-mode
decomposition. The only sampled error that needs a size estimate is
the readout of the irrelevant representative. -/
theorem localValuesConverge_of_anchored_split
    (c0 : ℝ) (hc : 0 < c0) (J : ℕ)
    (V I : (L : ℝ) → Alg (irDim c0 L)) (F : ℝ → LocalValues) (r : LocalValues) (B : ℝ)
    (hSplit : ∀ L, (2 * Real.pi / c0) * 2 ^ J ≤ L →
      projectPureLocalModes (lowShellModes c0 L J) (V L) =
        projectPureLocalModes (lowShellModes c0 L J) (I L + localValuesPolynomial c0 L (F L)))
    (hν : ∀ w, Tendsto (fun L => (F L).nu w) atTop (𝓝 (r.nu w)))
    (hgrad : ∀ w, Tendsto (fun L => (F L).grad w) atTop (𝓝 (r.grad w)))
    (h4 : Tendsto (fun L => (F L).quartic) atTop (𝓝 r.quartic))
    (hError : ∀ M : ℝ, 2 * Real.pi / c0 ≤ M → ∀ L : ℝ, M * 2 ^ J ≤ L →
      (∀ w, ‖(finiteLocalValues c0 L (I L)).nu w‖ ≤ B / M) ∧
      (∀ w, ‖(finiteLocalValues c0 L (I L)).grad w‖ ≤ B / M) ∧
      ‖(finiteLocalValues c0 L (I L)).quartic‖ ≤ B / M) :
    LocalValuesConverge c0 V ∧ limitLocalValues c0 V = r := by
  refine localValuesConverge_of_dyadic_sampler_error c0 J V F r B (2 * Real.pi / c0) hν hgrad h4 ?_
  intro M hM L hL
  have hM0 : 0 < 2 * Real.pi / c0 := div_pos (mul_pos (by norm_num) Real.pi_pos) hc
  have hsize := (mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ (2 : ℝ)^J)).trans hL
  have hL0 : 0 < L := (mul_pos hM0 (by positivity : 0 < (2 : ℝ)^J)).trans_le hsize
  have he := finiteLocalValues_sub_anchored_eq_of_projected_split c0 hc hL0 J hsize
    (V L) (I L) (F L) (hSplit L hsize)
  have bounds := hError M hM L hL
  rw [← he] at bounds
  exact bounds

end TiltedIsing.Impl.Reference.GMT20Parameters
