-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeCandidate

/-! # Candidate infrared reference readouts from GMT20

Equations (6.104), (6.105), (6.110) and (6.159). All running fields
below use the paper's scale h, which decreases towards the infrared.
-/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- The running quartic and its infrared value in GMT20 §6.4.7.
The argument of the functions is the bare quartic of (4.9). -/
structure GMT20QuarticReadout where
  running : ℝ → ℤ → ℝ
  infrared : ℝ → ℝ

/-- Small real coupling expansion of the actual infrared quartic,
as used to invert the matching equation (6.104). -/
@[expose] def GMT20ReferenceQuarticLimitCandidate (Q : GMT20QuarticReadout) : Prop :=
  AnalyticAt ℝ Q.infrared 0 ∧
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ g : ℝ, |g| < ε →
      |Q.infrared g - g| ≤ C * |g| ^ 2 ∧
      Tendsto (Q.running g) atBot (𝓝 (Q.infrared g))

/-- Field and two bilinear coefficients in (6.105) and (6.159).
The source coefficients have the units of Y, before division by the
field normalization at the next shell. -/
structure GMT20RunningReadout where
  bareZ : ℝ → {z : ℝ // 0 < z}
  Z : ℝ → ℤ → {z : ℝ // 0 < z}
  Yd : ℝ → ℤ → ℂ
  Ym : ℝ → ℤ → ℂ
  η : ℝ → ℝ
  η₁ : ℝ → ℝ

/-- Running wave-function and unit-source formulas at negative
scales. The field and density powers agree. -/
@[expose] def GMT20ReferenceRunningAsymptoticsCandidate (Q : GMT20RunningReadout)
    (θ : ℝ) (_hθ : 0 < θ ∧ θ < 1) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
    ∃ (A : ℝ → {z : ℝ // 0 < z}) (B M : ℝ → ℂ),
      AnalyticAt ℝ B 0 ∧ AnalyticAt ℝ M 0 ∧ B 0 = 1 ∧ M 0 = 1 ∧
      ∀ g : ℝ, |g| < ε →
        |(A g).val / (Q.bareZ g).val - 1| ≤ C * |g| ^ 2 ∧ B g ≠ 0 ∧ M g ≠ 0 ∧
        ∀ h : ℤ, h < 0 →
          ∃ (eZ : ℝ) (ed em : ℂ),
            |eZ| ≤ C * |g| ^ 2 * (2 : ℝ) ^ (θ * (h : ℝ)) ∧
            ‖ed‖ ≤ C * |g| * (2 : ℝ) ^ (θ * (h : ℝ)) ∧
            ‖em‖ ≤ C * |g| * (2 : ℝ) ^ (θ * (h : ℝ)) ∧
            (Q.Z g h).val = (A g).val * (2 : ℝ) ^ (-Q.η g * (h : ℝ)) * (1 + eZ) ∧
            Q.Yd g h = B g * ((2 : ℝ) ^ (-Q.η g * (h : ℝ)) : ℝ) * (1 + ed) ∧
            Q.Ym g h = M g * ((2 : ℝ) ^ (-Q.η₁ g * (h : ℝ)) : ℝ) * (1 + em)

/-- Reference bare coupling and two exponent readouts at a matching
point of (6.104). The limiting quartics are in the same units. -/
structure GMT20MatchedExponentReadout where
  Δ : {d : ℝ // 0 < d}
  bareQuartic : ℝ
  referenceQuarticLimit : ℝ
  physicalQuarticLimit : ℝ
  η : ℝ
  η₁ : ℝ

/-- GMT20 (6.110), with the reference mass exponent (4.20)
and the matching condition (6.104). -/
@[expose] def GMT20MatchedMassExponentCandidate (Q : GMT20MatchedExponentReadout)
    (_hMatch : Q.referenceQuarticLimit = Q.physicalQuarticLimit)
    (_hτ : |gmt20ReferenceTau Q.Δ.val Q.bareQuartic| < 1) : Prop :=
  gmt20ReferenceNu (gmt20ReferenceTau Q.Δ.val Q.bareQuartic) = 1 + Q.η - Q.η₁

end TiltedIsing.Impl.RG
