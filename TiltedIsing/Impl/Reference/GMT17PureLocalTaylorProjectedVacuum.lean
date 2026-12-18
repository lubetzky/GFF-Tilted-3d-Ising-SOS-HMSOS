-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalNormalizedJetLog
public import TiltedIsing.Impl.Reference.GMT17PureLocalProjectedVacuum

/-! # Vacuum transfer for a small retained-mode jet representative

The connected bound is in scale units. This module transfers its vacuum
coordinate to the actual normalized finite-torus step using the signed
retained-mode identity.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

variable (P : GMT20Parameters) (c0 : ℝ)

/-- A small projected jet representative gives a nonzero vacuum and a
vanishing scalar in the next potential, with a common activity threshold. -/
theorem pureLocal_vacuum_ne_zero_of_projectedTaylorActivity (hc : 0 < c0) :
    ∃ γ ε : ℝ, 0 < ε ∧ ∀ (t : ℝ) (J : ℕ) {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
      L ≤ N * (Real.pi / c0) → ‖P.pureLocalScalarRatio c0 t J‖ ≤ 1 / 2 →
      scalarPart (P.pureLocalPotential c0 t J L) = 0 →
      ∀ Y : Algebra (taylorJetDim N),
        restrictSiteModes (lowShellModes c0 L J) (P.splitPureLocalStepInput c0 t J L) =
          restrictSiteModes (lowShellModes c0 L J) (ExteriorAlgebra.map
            (firstStepGaussianLinearGeneratorMap (taylorJetProbe c0 L N false)
              (taylorJetProbe c0 L N true)) Y) →
        (monomialBasis (taylorJetDim N)).repr Y ∅ = 0 →
        (∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → Even S.card) →
        (∀ g, (∑' S : {S : Finset (Fin (2 * taylorJetDim N)) // g ∈ S},
          ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).repr
            (siteScaleBy (taylorJetGeneratorScale N J) Y) S.1‖ * (1 + max 1 γ)^S.1.card) *
            rootedTreeExpWeight 1 S.1) ≤ ENNReal.ofReal (ε * ((L / N) / 2^J)^2)) →
        scalarPart (P.pureLocalStepArgument c0 t J L) ≠ 0 ∧
        scalarPart (P.pureLocalPotential c0 t (J + 1) L) = 0 := by
  obtain ⟨γ, ε, hε, hlog⟩ := P.summable_taylorJet_log_of_rootedActivity c0 hc
  refine ⟨γ, ε, hε, fun t J L hL N hN hm hz hV Y hrep hY0 hYe hsmall => ?_⟩
  have h := P.pureLocal_vacuum_ne_zero_of_summable_projected_jet c0 hc t J L N hV
    (P.splitPureLocalStepInput c0 t J L) Y
    (P.pureLocalStepExponent_eq_substitute_splitModeInput c0 t J L) hrep
    (hlog (P.pureLocalScalarRatio c0 t J) hz J hL hN hm Y hY0 hYe hsmall ∅)
  exact ⟨h, scalarPart_logNormalized h⟩

end TiltedIsing.Impl.Reference.GMT20Parameters
