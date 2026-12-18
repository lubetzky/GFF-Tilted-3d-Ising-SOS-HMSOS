-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedLocal
public import TiltedIsing.Impl.Reference.GMT17PureLocalProjectedJetLog
import Mathlib.Tactic

/-! # Canonical local values of the ordered Taylor split

The local polynomial is uniquely recovered by the four retained
corner modes. This identifies the next finite correction without
choosing a witness from the range of the Taylor projection.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock SiteCluster TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The exact ordered local polynomial has the values of its own
averaged readout at the four corners. -/
theorem taylorJetReadout_averagedOrderedLocal_eq_localValuesPolynomial
    (c0 : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (k : ℕ)
    (rank : TaylorTrimLeg N → ℕ)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
    (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
    (Y : Algebra (taylorJetDim N))
    (hch : ∀ u, siteScaleBy (taylorJetChiralWeight u) Y = Y)
    (hscalar : (monomialBasis (taylorJetDim N)).coord ∅ Y = 0) :
    let V := taylorGridAverage c0 L N (taylorJetReadout c0 L N
      (taylorTrimLinearOrdered c0 L k rank true Y))
    V = localValuesPolynomial c0 L (finiteLocalValues c0 L V) := by
  obtain ⟨r, hr⟩ := taylorJetReadout_averagedOrderedLocal_eq_of_chiral_invariant
    c0 L rank hL hN k hgrid Y hch hscalar
  dsimp only
  rw [hr]
  exact congrArg (localValuesPolynomial c0 L)
    (finiteLocalValues_local c0 hL r.nu r.grad r.quartic h00 h10 h01 h11).symm

/-- The retained split uses the canonical finite local readout of the
ordered local branch. The remainder is the averaged ordered trim. -/
theorem retainedTaylorJetReadout_eq_orderedRemainder_add_finiteLocalValues
    (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (k : ℕ)
    (rank : TaylorTrimLeg N → ℕ)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
    (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
    (Y : Algebra (taylorJetDim N))
    (hY : taylorJetGridAverage N Y = Y)
    (hch : ∀ u, siteScaleBy (taylorJetChiralWeight u) Y = Y)
    (hscalar : (monomialBasis (taylorJetDim N)).coord ∅ Y = 0) :
    let loc := taylorGridAverage c0 L N (taylorJetReadout c0 L N
      (taylorTrimLinearOrdered c0 L k rank true Y))
    retainedTaylorJetReadout c0 L N k Y =
      projectPureLocalModes (lowShellModes c0 L (k+1))
        (taylorJetReadout c0 L N (taylorJetGridAverage N (taylorTrimLinearOrdered c0 L k rank false Y)) +
          localValuesPolynomial c0 L (finiteLocalValues c0 L loc)) := by
  have hg (n : ℤ × ℤ) (hn : n ∈ irModes c0 L) : 2 * |n.1| < N ∧ 2 * |n.2| < N := by
    obtain ⟨h₁, h₂⟩ := hgrid n hn
    exact ⟨by linarith [abs_nonneg n.1], by linarith [abs_nonneg n.2]⟩
  dsimp only
  rw [← taylorJetReadout_averagedOrderedLocal_eq_localValuesPolynomial c0 hL hN k rank hgrid
    h00 h10 h01 h11 Y hch hscalar]
  calc
    retainedTaylorJetReadout c0 L N k Y =
        retainedTaylorJetReadout c0 L N k (taylorJetGridAverage N Y) := by rw [hY]
    _ = taylorGridAverage c0 L N (retainedTaylorJetReadout c0 L N k Y) :=
      retainedTaylorJetReadout_gridAverage c0 L hN k Y
    _ = _ := by
      rw [← retainedTaylorJetReadout_taylorTrimLinearOrdered c0 hc hL hN hg k rank Y]
      simp only [retainedTaylorJetReadout, AlgHom.comp_apply, map_add,
        ← projectPureLocalModes_taylorGridAverage, taylorJetReadout_gridAverage c0 L hN]
      exact add_comm _ _

/-- The actual finite integration has a canonical ordered remainder
and local polynomial, with the vacuum logarithm from the same series. -/
theorem pureLocalPotential_succ_eq_averagedOrderedJets_of_summable
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    (t : ℝ) (J : ℕ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
    (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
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
    let I := taylorJetGridAverage N (taylorTrimLinearOrdered c0 L J taylorTrimLegLexRank false U)
    let loc := taylorGridAverage c0 L N (taylorJetReadout c0 L N
      (taylorTrimLinearOrdered c0 L J taylorTrimLegLexRank true U))
    scalarPart (P.pureLocalStepArgument c0 t J L) = Complex.exp z ∧
        projectPureLocalModes (lowShellModes c0 L (J + 1)) (P.pureLocalPotential c0 t (J + 1) L) =
          projectPureLocalModes (lowShellModes c0 L (J + 1))
            (taylorJetReadout c0 L N I + localValuesPolynomial c0 L (finiteLocalValues c0 L loc)) := by
  let g := P.pureLocalStepCovariance c0 t J L
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true) g
  let Z := siteLogSum C Y
  let z := (monomialBasis (taylorJetDim N)).coord ∅ Z
  let U := Z - algebraMap ℂ (Algebra (taylorJetDim N)) z
  obtain ⟨hvac, hpot⟩ :=
    P.pureLocalPotential_succ_project_eq_site_of_summable c0 hc t J L N hV Y hrep hSum
  refine ⟨hvac, ?_⟩
  have htransU (a : Fin N × Fin N) : taylorJetTranslate a U = U := by
    have h := taylorJetLogSum_translate_of_summable c0 L hN a g Y hSum
    rw [htrans a] at h
    change Z = taylorJetTranslate a Z at h
    simp only [U, map_sub, AlgHom.commutes, ← h]
  have hchiralU (u : ℤˣ → ℂˣ) : siteScaleBy (taylorJetChiralWeight u) U = U := by
    have h := P.taylorJetLogSum_chiral_of_summable c0 hL.ne' hN J
      (P.pureLocalScalarRatio c0 t J) u Y hSum
    rw [hchiral u] at h
    change Z = siteScaleBy (taylorJetChiralWeight u) Z at h
    simp only [U, map_sub, AlgHom.commutes, ← h]
  have hs : (monomialBasis (taylorJetDim N)).coord ∅ U = 0 := by
    simp only [U, map_sub, ← algebraMapInv_eq_coord_empty, AlgHom.commutes]
    rw [algebraMapInv_eq_coord_empty]
    exact sub_self z
  have hr := retainedTaylorJetReadout_eq_orderedRemainder_add_finiteLocalValues
    c0 hc hL hN J taylorTrimLegLexRank hgrid h00 h10 h01 h11 U
    (taylorJetGridAverage_eq_of_invariant hN U htransU) hchiralU hs
  have hh := congrArg (projectPureLocalModes (lowShellModes c0 L (J + 1))) hpot
  simp only [projectPureLocalModes_projectPureLocalModes_of_subset
    (lowShellModes_succ_subset c0 hc L J)] at hh
  rw [hh]
  exact hr

end TiltedIsing.Impl.Reference.GMT20Parameters
