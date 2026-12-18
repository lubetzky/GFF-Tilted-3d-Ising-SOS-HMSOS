-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopConnected
public import TiltedIsing.Impl.Reference.GMT17NativeChargedGram

/-! # Nonvanishing for the physical top-shell vacuum

The period-independent bare activity, line row and Gram bounds give
a single interval for the all-degree connected expansion at the top
shell of GMT17 (6.52). The extensive scalar factor is its exponential.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock Filter

/-- The native top-shell vacuum is eventually nonzero in the period
on one real interval around zero, and its actual connected series is
absolutely summable in every exterior coordinate. -/
theorem topVacuum_ne :
    ∃ r : ℝ, 0 < r ∧ ∀ v : ℝ, |v| < r → ∀ᶠ n : ℕ in atTop,
      (∀ U, Summable fun k => ‖(basis (pairCount n)).coord U
        (nativeLogCoefficient n 0 (barePotential n v) k)‖) ∧
      scalarPart (shellIntegral n 0 (barePotential n v)) ≠ 0 := by
  have hρ : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨γ, _, hgram⟩ := nativeChargedCovariance_gram 0 hρ
  obtain ⟨G, hG, hrow⟩ := nativeChargedCovariance_row_bound 0 (ρ := 0) le_rfl hρ
  apply topVacuum_ne_of_uniform_covariance_bounds (γ := γ) hG
  exact Eventually.of_forall fun n => by
    obtain ⟨u, w, h, hu, hw⟩ := hgram n 0 (by simp)
    exact ⟨u, w, h, hu, hw, hrow n 0 (by simp)⟩

end TiltedIsing.Impl.Reference.GMT17Native
