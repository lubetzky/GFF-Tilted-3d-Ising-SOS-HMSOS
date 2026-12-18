-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementCarriers

/-! # Exact local-limit clause of `thm:coefficient-rg` -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology

/-- Every admissible diagonal winding sequence converges locally to the same
rooted height law. The existential sector witness is the normalization
typing data of the finite PMF, Theorem 5.1 [`thm:coefficient-rg`]. -/
def CoefficientRgPrescribedSectorLocalLimit
    (F : RGAdmissible (ℝ × ℝ))
    {β : ℝ} (hβ : β ∈ F.betaRange) (θ₁ θ₂ : ℝ)
    (hξ : (θ₁, θ₂) ∈ F.parameterRange)
    (ν : StationaryErgodicLozengeLaw) : Prop :=
  ∀ (n Θ₁ Θ₂ : ℕ+ → ℕ+),
    (hdiag : ∀ k, (n k, Θ₁ k, Θ₂ k) ∈ F.diagonalTori) →
    Tendsto (fun k => (n k : ℕ)) atTop atTop →
    CoefficientRgWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
    ∃ hk : ∀ k, ∃ M : RGTorusPerfectEdgeMatching
        (coefficientRgSelectedDiagonalTorus F (n k) (Θ₁ k) (Θ₂ k)
          (hdiag k)),
        rgTorusPerfectMatchingOrientationCounts M =
          coefficientRgDiagonalCounts (n k) (Θ₁ k) (Θ₂ k),
      ConvergesLocally
        (fun k => coefficientRgSelectedDiagonalSectorHeightMeasure F hβ hξ
          (n k) (Θ₁ k) (Θ₂ k) (hdiag k) (hk k))
        (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ))

end TiltedIsing.Impl.RG

end
