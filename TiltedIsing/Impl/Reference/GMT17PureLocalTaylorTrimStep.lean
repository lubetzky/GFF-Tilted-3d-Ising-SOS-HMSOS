-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTrim
public import TiltedIsing.Impl.Reference.GMT17PureLocalProjectedJetLog

/-! # Signed Taylor split of the actual finite-volume potential

On the retained shell the actual connected logarithm equals the sum of
its finite anchored jets and its Taylor remainder. Subtracting the bulk
jets in the actual next step leaves an explicit local correction, whose
finite-size estimate is part.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The retained actual potential is the anchored jet readout plus the
Taylor remainder of the scalar-free connected series. -/
theorem pureLocalPotential_succ_project_eq_taylorTrim_of_summable (hc : 0 < c0)
    (t : ℝ) (J : ℕ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (hV : scalarPart (P.pureLocalPotential c0 t J L) = 0)
    (Y : Algebra (taylorJetDim N))
    (hrep : restrictSiteModes (lowShellModes c0 L J) (P.splitPureLocalStepInput c0 t J L) =
      restrictSiteModes (lowShellModes c0 L J) (ExteriorAlgebra.map
        (firstStepGaussianLinearGeneratorMap (taylorJetProbe c0 L N false)
          (taylorJetProbe c0 L N true)) Y))
    (hSum : ∀ U, Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord U
      (siteLogCoefficient (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.pureLocalStepCovariance c0 t J L)) Y n)‖) :
    let Z := siteLogSum (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.pureLocalStepCovariance c0 t J L)) Y
    let z := (monomialBasis (taylorJetDim N)).coord ∅ Z
    let U := Z - algebraMap ℂ (Algebra (taylorJetDim N)) z
    scalarPart (P.pureLocalStepArgument c0 t J L) = Complex.exp z ∧
      projectPureLocalModes (lowShellModes c0 L (J + 1)) (P.pureLocalPotential c0 t (J + 1) L) =
        retainedTaylorJetReadout c0 L N J (taylorTrimLinear c0 L J true U) +
          retainedTaylorJetReadout c0 L N J (taylorTrimLinear c0 L J false U) := by
  obtain ⟨hvac, hpot⟩ :=
    P.pureLocalPotential_succ_project_eq_site_of_summable c0 hc t J L N hV Y hrep hSum
  refine ⟨hvac, ?_⟩
  have hsubset := lowShellModes_succ_subset c0 hc L J
  have h := congrArg (projectPureLocalModes (lowShellModes c0 L (J + 1))) hpot
  simp only [projectPureLocalModes_projectPureLocalModes_of_subset hsubset] at h
  rw [h, ← map_add, retainedTaylorJetReadout_taylorTrimLinear c0 L J hc hL hN hgrid]
  rfl

end TiltedIsing.Impl.Reference.GMT20Parameters
