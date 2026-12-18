-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosLeafCompactWeights
import TiltedIsing.Impl.RG.CoefficientRgSectorCommonLimit
import Mathlib.Tactic

/-! # Convergence of the free log weights at the actual diagonal densities -/

public section

namespace TiltedIsing.Impl.RG

open Filter Topology Lozenge Transfer

/-- Free log weights of the exact diagonal count densities converge to
the free log weights of the prescribed limiting density
(the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgDiagonalFreeLogWeights_tendsto
    {n Θ₁ Θ₂ : ℕ+ → ℕ+} {θ₁ θ₂ : ℝ} (h₁ : 0 < θ₁) (h₂ : 0 < θ₂)
    (h : CoefficientRgWindingsConverge n Θ₁ Θ₂ θ₁ θ₂) :
    let ρ (k : ℕ+) := coefficientRgOpenDensityOfSlopes
      (((Θ₁ k : ℕ) : ℝ) / (n k : ℕ)) (((Θ₂ k : ℕ) : ℝ) / (n k : ℕ))
      ⟨div_pos (by exact_mod_cast (Θ₁ k).pos) (by exact_mod_cast (n k).pos),
       div_pos (by exact_mod_cast (Θ₂ k).pos) (by exact_mod_cast (n k).pos)⟩
    let ρ₀ := coefficientRgOpenDensityOfSlopes θ₁ θ₂ ⟨h₁, h₂⟩
    Tendsto (fun k => coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights (ρ k)))
      atTop (𝓝 (coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ₀))) := by
  intro ρ ρ₀
  have hρ (i : Fin 3) : Tendsto (fun k => (ρ k).val i) atTop (𝓝 (ρ₀.val i)) := by
    change Tendsto (fun k => coefficientRgDensity _ _ i) _ (𝓝 (coefficientRgDensity θ₁ θ₂ i))
    simpa only [coefficientRgDiagonalCount_div_volume] using
      coefficientRgDiagonalCount_div_volume_tendsto h₁ h₂ h i
  have he (i : Fin 3) :
      Tendsto (fun k => densitySineWeight (ρ k) i) atTop (𝓝 (densitySineWeight ρ₀ i)) :=
    Real.continuous_sin.continuousAt.tendsto.comp ((hρ i).const_mul Real.pi)
  simp only [coefficientRgOrientedFreeWeights_logCoordinates]
  exact ((he 1).div (he 2) (densitySineWeight_pos ρ₀ 2).ne').log
      (div_pos (densitySineWeight_pos ρ₀ 1) (densitySineWeight_pos ρ₀ 2)).ne'
    |>.prodMk_nhds (((he 0).div (he 2) (densitySineWeight_pos ρ₀ 2).ne').log
      (div_pos (densitySineWeight_pos ρ₀ 0) (densitySineWeight_pos ρ₀ 2)).ne')

/-- A common displacement budget smaller than the radius of the pressure
neighborhood places all eventual tuned weights in its compact carrier.
Here `v` is the moving free log-weight sequence and `u` the tuned sequence
(the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgTunedLogWeights_eventually_mem_of_budget
    {ι : Type*} {l : Filter ι} {v u : ι → ℝ × ℝ} {z : ℝ × ℝ}
    {U : Set (ℝ × ℝ)} {a r : ℝ} (har : a < r) (hU : Metric.ball z r ⊆ U)
    (hv : Tendsto v l (𝓝 z)) (hu : ∀ᶠ k in l, ‖u k - v k‖ ≤ a) :
    ∀ᶠ k in l, u k ∈ U := by
  have hnear : ∀ᶠ k in l, v k ∈ Metric.ball z (r - a) :=
    hv.eventually (Metric.ball_mem_nhds _ (sub_pos.mpr har))
  filter_upwards [hnear, hu] with k hk hku
  apply hU
  rw [Metric.mem_ball, dist_eq_norm] at hk ⊢
  calc
    ‖u k - z‖ ≤ ‖u k - v k‖ + ‖v k - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < r := by linarith

end TiltedIsing.Impl.RG
