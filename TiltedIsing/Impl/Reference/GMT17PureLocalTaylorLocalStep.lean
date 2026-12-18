-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalForm
public import TiltedIsing.Impl.Reference.GMT17PureLocalProjectedJetLog

/-! # Local Taylor decomposition of the actual finite step

For a summable and invariant representative of the actual input, the
scalar-free logarithm has the signed local polynomial and an averaged
irrelevant representative on the retained modes. Its scalar gives
the vacuum factor in the same identity, as required.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- Apply the exact local form to the actual finite connected logarithm.
The input symmetries pass through the shell integral and the scalar
subtraction. -/
theorem pureLocalPotential_succ_eq_averagedLocal_of_summable
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    (t : ℝ) (J : ℕ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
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
            (taylorJetReadout c0 L N I + localValuesPolynomial c0 L r) := by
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
  obtain ⟨r, hr⟩ := retainedTaylorJetReadout_eq_averagedRemainder_add_local_of_invariant
    c0 L hc hL hN J hgrid U (taylorJetGridAverage_eq_of_invariant hN U htransU) hchiralU hs
  refine ⟨r, ?_⟩
  have hh := congrArg (projectPureLocalModes (lowShellModes c0 L (J + 1))) hpot
  simp only [projectPureLocalModes_projectPureLocalModes_of_subset
    (lowShellModes_succ_subset c0 hc L J)] at hh
  rw [hh]
  exact hr

end TiltedIsing.Impl.Reference.GMT20Parameters
