-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardTransfer
import Mathlib.Tactic

/-! # Fourier inversion of the mixed covariance at finite volume and cutoff

GMT20 (4.7), (4.15); §5.7.2 [`sec:height-covariance`]. At fixed `L, N` the mixed connected density
covariance at the chart position `y(x)` is the finite Fourier sum of the transfers:
`cov_{L,N}(y(x)) = L⁻² Σ_{q ∈ D_N} e_q(x) T_{L,N}(-q)`, `e_q(x) = e^{-i(2π/L) q·x}`
(`referenceTwoEdgeCovariance_mixed_eq_fourierSum`). Momentum conservation removes every
off-diagonal pair of modes.
-/

@[expose] public section

open Classical
open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

private theorem momentumPairing_dual (M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (k x : ℝ × ℝ) :
    momentumPairing (M k) x =
      momentumPairing k (momentumPairing (M (1, 0)) x, momentumPairing (M (0, 1)) x) := by
  have h : k = k.1 • ((1, 0) : ℝ × ℝ) + k.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have hm := congrArg M h
  simp only [map_add, map_smul] at hm
  rw [hm]
  simp only [momentumPairing, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- **Fourier inversion at finite volume and cutoff.** -/
theorem referenceTwoEdgeCovariance_mixed_eq_fourierSum (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    referenceTwoEdgeCovariance P L hL N false (!ω) ω
        (momentumPairing (P.momentumChart.symm (1, 0)) x,
          momentumPairing (P.momentumChart.symm (0, 1)) x) =
      ((L : ℂ) ^ 2)⁻¹ * ∑ q ∈ referenceDensityTorusDifferenceSet L hL N,
        referenceDensityTorusDifferencePhase L x q *
          referenceMixedDensityCutoffTransfer P L hL N (-q) ω := by
  set D := referenceDensityTorusDifferenceSet L hL N
  set W := gmt20WardInsertion P L hL N
  have hNeg (v : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
      W (-v) = -W v := by
    simp only [W, ← gmt20WardInsertionLinear_apply, map_neg]
  set y := (momentumPairing (P.momentumChart.symm (1, 0)) x,
    momentumPairing (P.momentumChart.symm (0, 1)) x)
  have hChart (p : ℝ × ℝ) : momentumPairing (P.momentumChart p) y = momentumPairing p x := by
    have h := momentumPairing_dual P.momentumChart.symm.toContinuousLinearMap
      (P.momentumChart p) x
    change momentumPairing (P.momentumChart.symm (P.momentumChart p)) x =
      momentumPairing (P.momentumChart p) y at h
    rw [P.momentumChart.symm_apply_apply] at h
    exact h.symm
  have hZero (p : ℝ × ℝ) : momentumPairing (P.momentumChart p) 0 = momentumPairing p 0 := by
    simp [momentumPairing]
  set B := referenceDensityTorusDensity L hL N ω 0
  -- the covariance is the connected pair of the adapted densities
  have h1 : referenceTwoEdgeCovariance P L hL N false (!ω) ω y =
      gmt20WardKappa P L hL N (referenceDensityTorusDensity L hL N (!ω) x) B := by
    unfold referenceTwoEdgeCovariance gmt20WardKappa
    dsimp only
    rw [referenceTwoEdgeBilinear_density_eq_neg_adapted P L hL N (!ω) y x hChart,
      referenceTwoEdgeBilinear_density_eq_neg_adapted P L hL N ω 0 0 hZero, neg_mul_neg]
    change _ / W 1 - W (-referenceDensityTorusDensity L hL N (!ω) x) *
      W (-referenceDensityTorusDensity L hL N ω 0) / (W 1) ^ 2 = _
    rw [hNeg, hNeg, neg_mul_neg]
  -- momentum conservation against the density at the origin
  have h2 (q : ℤ × ℤ) : gmt20WardKappa P L hL N (referenceDensityTorusDensityFourier L hL N (!ω) q) B =
      ((L : ℂ) ^ 2)⁻¹ * referenceMixedDensityCutoffTransfer P L hL N (-q) ω := by
    have hB' : B = ∑ q' ∈ D, (1 : ℂ) • referenceDensityTorusDensityFourier L hL N ω q' := by
      simp only [B, referenceDensityTorusDensity, referenceDensityTorusDifferencePhase]
      refine Finset.sum_congr rfl fun q' _ => ?_
      simp
    have hk : gmt20WardKappa P L hL N (referenceDensityTorusDensityFourier L hL N (!ω) q) B =
        gmt20WardKappa P L hL N (referenceDensityTorusDensityFourier L hL N (!ω) q)
          (referenceDensityTorusDensityFourier L hL N ω (-q)) := by
      rw [hB', gmt20WardKappa_sum_right]
      simp only [one_mul]
      rw [Finset.sum_eq_single (-q)]
      · intro q' _ hq'
        exact gmt20WardConnected_densityFourier_eq_zero P L hL N (!ω) ω q q'
          (fun h => hq' (eq_neg_of_add_eq_zero_right h))
      · intro hq
        rw [referenceDensityTorusDensityFourier_eq_zero_of_not_mem L hL N ω (-q) hq]
        simp [gmt20WardKappa, gmt20WardInsertion_zero]
    rw [hk, referenceMixedDensityCutoffTransfer_eq_fourier, neg_neg]
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  have hA : referenceDensityTorusDensity L hL N (!ω) x =
      ∑ q ∈ D, referenceDensityTorusDifferencePhase L x q •
        referenceDensityTorusDensityFourier L hL N (!ω) q := rfl
  rw [h1, hA, gmt20WardKappa_sum_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [h2]
  ring

end TiltedIsing.Impl.RG

/-!
## Statement

### `referenceTwoEdgeCovariance_mixed_eq_fourierSum` (PROVED, exact, every `L > 0, N`)

- `referenceTwoEdgeCovariance P L hL N false (!ω) ω (y(x)) =
  L⁻² Σ_{q ∈ D_N} e^{-i(2π/L) q·x} · referenceMixedDensityCutoffTransfer P L hL N (-q) ω`,
  `y(x) = (⟨M⁻¹(1,0), x⟩, ⟨M⁻¹(0,1), x⟩)` (dual chart, as in
  `referenceMixedDensityCutoffTransfer`). Reindexing `k = -q` gives the Ward Fourier series
  `L⁻² Σ_k e^{i p_k·x} T_{L,N}(k)` of `gmt20WardFourierSeries_tendsto`.
- Uses the adapted-density sign cancellation, linearity of the connected pair, momentum
  conservation (`gmt20WardConnected_densityFourier_eq_zero`) and
  `referenceMixedDensityCutoffTransfer_eq_fourier`.
-/
