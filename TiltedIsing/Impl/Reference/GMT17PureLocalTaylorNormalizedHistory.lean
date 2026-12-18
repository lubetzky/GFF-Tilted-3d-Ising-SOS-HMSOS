-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorStepRecurrence
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAverageInvariant

/-! # Normalized ordered history

The ordered prefix produces an unnormalized averaged representative.  Field
normalization commutes with the grid average, so normalizing that representative
at the next scale produces the restart used in the physical recurrence.
-/

public section
noncomputable section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- The normalized representative of an ordered raw restart is exactly the
ordered signed restart. The next-scale ratio is supplied as `ζ`. -/
theorem taylorOrderedSignedRestart_eq_normalized_raw
    (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ) (z ζ : ℂ)
    (Y : Algebra (taylorJetDim N)) :
    P.taylorOrderedSignedRestart c0 L N k z ζ Y =
      siteRescaleEven ζ⁻¹ (taylorJetGridAverage N
        (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false
          (siteLogSum (siteCov (taylorJetProbe c0 L N false)
            (taylorJetProbe c0 L N true) (P.shellCovariance c0 L k z)) Y))) := by
  unfold taylorOrderedSignedRestart
  exact (siteRescaleEven_taylorJetGridAverage ζ⁻¹ _).symm

/-- The restart field follows from the raw ordered history, with its
normalization taken at the output scale. -/
theorem taylorPhysicalRestart_of_raw_history
    (P : GMT20Parameters) (c0 L : ℝ) (N J : ℕ) (z ζ : ℕ → ℂ)
    (input raw : ℕ → Algebra (taylorJetDim N))
    (hraw : ∀ k < J, raw (k+1) = taylorJetGridAverage N
      (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false
        (siteLogSum (siteCov (taylorJetProbe c0 L N false)
          (taylorJetProbe c0 L N true) (P.shellCovariance c0 L k (z k))) (input k)))) :
    ∀ k < J, siteRescaleEven (ζ k)⁻¹ (raw (k+1)) =
      P.taylorOrderedSignedRestart c0 L N k (z k) (ζ k) (input k) := by
  intro k hk
  rw [hraw k hk, P.taylorOrderedSignedRestart_eq_normalized_raw]

end TiltedIsing.Impl.Reference.GMT20Parameters
end
