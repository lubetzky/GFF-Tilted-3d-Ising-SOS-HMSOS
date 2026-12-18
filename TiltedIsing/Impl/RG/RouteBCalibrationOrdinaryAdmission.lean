-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroBudget
public import TiltedIsing.Impl.RG.RouteBAllOrderSourceScale
import Mathlib.Tactic

/-! # All-order receiving prices from the source-free run -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- Restore the complete ordered endpoint and the singleton contact table
at the prescribed prices. A uniform bound on the unscaled contacts gives
one reduction of the endpoint's source radius for all depths. -/
theorem routeBAllOrder_admission_of_sourceFree
    {D : KernelChart} (X : Item5PrescribedExpansion D)
    {κ b ρ E Cz S c₁ cΓ δ C : ℝ}
    (hS : 0 < S) (hC : 0 ≤ C)
    (hOrd : ∀ j, X.withoutSources.Admissible κ b ρ E Cz S c₁ cΓ 1 δ 0 j)
    (hLaw : SourceLaw X.initial) (hSym : KernelChart.sourceSymmetry X.initial)
    (hTrans : SourceTranslation D.p X.initial)
    (hEndpoint : ∃ r > (0 : ℝ), ∀ ell, 0 < ell → ell ≤ r →
      item5EndpointMass (Item5Expansion.positiveWords (X.routeBAllOrderScale ell).initial)
        κ b (infraredScale D.shell 0) ρ ≤ ENNReal.ofReal E)
    (hContact : ∀ j e v w, ‖X.source j e v w‖ ≤ C) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ ell : ℝ, 0 < ell → ell ≤ r →
      ∀ j, (X.routeBAllOrderScale ell).Admissible κ b ρ E Cz S c₁ cΓ 1 δ 0 j := by
  obtain ⟨r₀, hr₀, hMass⟩ := hEndpoint
  let r := min 1 (min r₀ (S / (C + 1)))
  refine ⟨r, lt_min one_pos (lt_min hr₀ (div_pos hS (by positivity))), min_le_left .., ?_⟩
  intro ell hell hle J
  have hEll : ‖(ell : ℂ)‖ = ell := by simp [abs_of_pos hell]
  have hEllS : ell * C ≤ S := by
    have h := (le_div_iff₀ (by positivity : 0 < C + 1)).mp
      (hle.trans ((min_le_right ..).trans (min_le_right ..)))
    linarith only [h, hell]
  obtain ⟨hZero, hPrice, _, _, _, _, hShell⟩ := hOrd J
  obtain ⟨hLaw', hSym', hTrans'⟩ := X.routeBAllOrderScale_initial_laws ell hLaw hSym hTrans
  refine ⟨hZero, hPrice, hLaw', hSym', hTrans',
    hMass ell hell (hle.trans ((min_le_right ..).trans (min_le_left ..))), ?_⟩
  intro j hj
  obtain ⟨hQ, hZ, hOut, _, hPair⟩ := hShell j hj
  refine ⟨hQ, hZ, hOut, fun e v w => ?_, hPair⟩
  change ‖(ell : ℂ) * X.source j e v w‖ ≤ S * (2 : ℝ) ^ (0 * (j : ℝ))
  simp only [norm_mul, hEll, zero_mul, Real.rpow_zero, mul_one]
  exact (mul_le_mul_of_nonneg_left (hContact j e v w) hell.le).trans hEllS

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
end
