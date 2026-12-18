-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVGeneralDegreeChartAbsorb
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVAlternationPin
import Mathlib.Tactic

/-! # The chart exponential against the long decay on a torus of bounded shape

On a torus of shape norm at most `H` and scale `N` the quotient diameter of every tuple of the
period quotient is at most `2 H N` (`uvPlaneTorusDiameterBound_two`, taken here as the
hypothesis `hdiam`), and a quarter of the systole `R` satisfies `N / (24 H) ≤ R`
(`vacuumTreeSystole_quarter_ge`). Hence the diameter is at most `48 H² R`, and the chart exponential
`exp(κ sqrt(s D))` costs at most half of the long decay `exp(-a sqrt(s R))` as soon as
`κ sqrt(48 H²) ≤ a / 2`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

/-- The diameter is at most `48 H²` times a quarter of the systole. -/
theorem uvDiameter_le_systole {H N R D : ℝ} (hH : 0 < H) (hD : D ≤ 2 * H * N)
    (hR : N / (24 * H) ≤ R) : D ≤ 48 * H ^ 2 * R := by
  have hN : N ≤ 24 * H * R := by
    rw [div_le_iff₀ (by positivity)] at hR
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 2 * H)]

/-- The chart exponential is absorbed by half of the long decay on a torus of bounded shape. -/
theorem uvChartExponent_absorb_torus {κc H N R D s a : ℝ} (hH : 0 < H) (hκc : 0 ≤ κc)
    (hs : 0 ≤ s) (hD : D ≤ 2 * H * N) (hR : N / (24 * H) ≤ R)
    (ha : κc * Real.sqrt (48 * H ^ 2) ≤ a / 2) :
    Real.exp (κc * Real.sqrt (s * D)) * Real.exp (-(a * Real.sqrt (s * R))) ≤
      Real.exp (-((a / 2) * Real.sqrt (s * R))) :=
  uvChartExponent_absorb (by positivity) hκc (uvDiameter_le_systole hH hD hR) hs ha

/-- On a torus whose quotient diameters are at most `Dmax`, every receiving word has chart weight
at most `exp(κ sqrt(s Dmax))` for a scale `s ≤ 1`. -/
theorem uvChartWordWeight_le_exp {Γ : AddSubgroup (ℤ × ℤ)} {κ s Dmax : ℝ} (hκ : 0 ≤ κ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hD : ∀ (n : ℕ) (x : Fin n → (ℤ × ℤ) ⧸ Γ),
      finiteVolumeJetDiameter Γ x ≤ Dmax) {d : ℕ} (z : Fin d → JetLeg × ((ℤ × ℤ) ⧸ Γ)) :
    uvChartWordWeight Γ κ s z ≤ Real.exp (κ * Real.sqrt (s * Dmax)) := by
  unfold uvChartWordWeight
  have h1 : s ^ jetWordOrder (fun i => (z i).1) ≤ 1 := pow_le_one₀ hs0 hs1
  have h2 : Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (fun i => (z i).2))) ≤
      Real.exp (κ * Real.sqrt (s * Dmax)) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hκ)
    exact mul_le_mul_of_nonneg_left (hD _ _) hs0
  calc _ ≤ 1 * Real.exp (κ * Real.sqrt (s * Dmax)) :=
        mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one
    _ = _ := one_mul _

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
