-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYStep1AnalyticLogBridge
import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open GMT20Parameters

/-- The concrete two-density scalar is the normalized connected
combination of the four unlogged source readouts. -/
theorem packet8UVTwoDensity_eq_readoutQuotient_of_nonzeroVacuum
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ) (u : ℂ)
    (h0 : packet8UVMarkedMomentReadout D L N J ∅ u ≠ 0) :
    gmt20MixedDerivative (packet8UVScalarN D u J L N) =
      packet8UVMarkedMomentReadout D L N J {0, 1} u /
          packet8UVMarkedMomentReadout D L N J ∅ u -
        packet8UVMarkedMomentReadout D L N J {0} u *
          packet8UVMarkedMomentReadout D L N J {1} u /
          (packet8UVMarkedMomentReadout D L N J ∅ u) ^ 2 := by
  classical
  let W := fun t : Fin 2 → ℂ => scalarPart (gmt20SignedUVWeight
    (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
    packet7Gaussian u J L N t)
  rcases packet8UVFourMarkedReadouts_proved D L N J u with
    ⟨hbase, h0read, h1read, h01read⟩
  change W 0 = packet8UVMarkedMomentReadout D L N J ∅ u at hbase
  have hW0 : W 0 ≠ 0 := by rw [hbase]; exact h0
  have hweight0 : scalarPart (gmt20SignedUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian u J L N 0) ≠ 0 := by
    simpa [W] using hW0
  have hlog := packet8UVFiniteLogRatio_readoutIdentity_of_nonzeroVacuum
    D L N J u hweight0
  change W 0 ^ 2 * gmt20MixedDerivative (packet8UVScalarN D u J L N) = _ at hlog
  rw [hbase] at hlog
  have hquot : gmt20MixedDerivative (packet8UVScalarN D u J L N) =
      packet8UVMarkedMomentReadout D L N J {0, 1} u /
          packet8UVMarkedMomentReadout D L N J ∅ u -
        packet8UVMarkedMomentReadout D L N J {0} u *
          packet8UVMarkedMomentReadout D L N J {1} u /
          (packet8UVMarkedMomentReadout D L N J ∅ u) ^ 2 := by
    field_simp [h0]
    linear_combination hlog
  exact hquot

/-- The corresponding definition of the finite two-density coefficient. -/
theorem packet8UVTwoDensity_eq_readoutQuotient_of_nonzeroVacuum'
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (ω₁ ω₂ : ℤˣ) (n : ℤ × ℤ) (u : ℂ)
    (h0 : packet8UVMarkedMomentReadout D L N
      (![packet8UVPlaneWave L ω₁ (-(packet8UVTransfer D L n)),
        packet8UVPlaneWave L ω₂ (packet8UVTransfer D L n)]) ∅ u ≠ 0) :
    packet8UVTwoDensity D u L N ω₁ ω₂ n =
      ((L : ℂ) ^ 2)⁻¹ *
        (packet8UVMarkedMomentReadout D L N
            (![packet8UVPlaneWave L ω₁ (-(packet8UVTransfer D L n)),
              packet8UVPlaneWave L ω₂ (packet8UVTransfer D L n)]) {0, 1} u /
            packet8UVMarkedMomentReadout D L N
              (![packet8UVPlaneWave L ω₁ (-(packet8UVTransfer D L n)),
                packet8UVPlaneWave L ω₂ (packet8UVTransfer D L n)]) ∅ u -
          packet8UVMarkedMomentReadout D L N
              (![packet8UVPlaneWave L ω₁ (-(packet8UVTransfer D L n)),
                packet8UVPlaneWave L ω₂ (packet8UVTransfer D L n)]) {0} u *
            packet8UVMarkedMomentReadout D L N
              (![packet8UVPlaneWave L ω₁ (-(packet8UVTransfer D L n)),
                packet8UVPlaneWave L ω₂ (packet8UVTransfer D L n)]) {1} u /
            (packet8UVMarkedMomentReadout D L N
              (![packet8UVPlaneWave L ω₁ (-(packet8UVTransfer D L n)),
                packet8UVPlaneWave L ω₂ (packet8UVTransfer D L n)]) ∅ u) ^ 2) := by
  classical
  let J : Fin 2 → ℤˣ → ℝ × ℝ → ℂ :=
    ![packet8UVPlaneWave L ω₁ (-(packet8UVTransfer D L n)),
      packet8UVPlaneWave L ω₂ (packet8UVTransfer D L n)]
  rw [packet8UVTwoDensity]
  rw [packet8UVTwoDensity_eq_readoutQuotient_of_nonzeroVacuum D L N J u h0]

end TiltedIsing.Impl.RG.Weak51

end
