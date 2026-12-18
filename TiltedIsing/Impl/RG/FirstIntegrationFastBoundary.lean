-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationFastPeriodicity
import Mathlib.Tactic

/-! # Small cutoff balls lie away from the Fourier boundary

The liquid zeros are strictly inside the fundamental momentum square.
This supplies an explicit admissible upper scale for the small cutoff
chosen at §5.3 [`sec:first-integration`].
-/

public section
namespace TiltedIsing.Impl.RG

/-- A positive upper scale keeping both cutoff balls in the square's interior. -/
@[expose] noncomputable def firstIntegrationBoundaryScale (w : LiquidHoneycombWeights) : ℝ :=
  (Real.pi-max (liquidRootAngle₁ w) (liquidRootAngle₂ w))/2

theorem firstIntegrationBoundaryScale_pos (w : LiquidHoneycombWeights) :
    0 < firstIntegrationBoundaryScale w := by
  obtain ⟨h₁,h₂⟩ := liquidRootAngles_mem_Ioo w
  unfold firstIntegrationBoundaryScale
  have := max_lt h₁.2 h₂.2
  linarith

/-- Each zero's product norm is exactly the maximum of its two liquid angles. -/
theorem firstIntegration_liquidRoot_norm (w : LiquidHoneycombWeights) :
    ‖liquidRootPlus w‖ = max (liquidRootAngle₁ w) (liquidRootAngle₂ w) ∧
      ‖liquidRootMinus w‖ = max (liquidRootAngle₁ w) (liquidRootAngle₂ w) := by
  obtain ⟨h₁,h₂⟩ := liquidRootAngles_mem_Ioo w
  simp [liquidRootPlus,liquidRootMinus,Prod.norm_def,Real.norm_eq_abs,
    abs_of_pos h₁.1,abs_of_pos h₂.1]

/-- Every point on either boundary coordinate lies outside both cutoff
balls at an admissible small scale. The other coordinate is unrestricted. -/
theorem firstIntegrationFast_boundary_away (D : FirstIntegrationCutoff)
    (hd : D.d.1 < firstIntegrationBoundaryScale D.weights)
    (q : ℝ × ℝ) (hq : |q.1| = Real.pi ∨ |q.2| = Real.pi) :
    2*D.d.1 < momentumNorm (q-liquidRootPlus D.weights) ∧
      2*D.d.1 < momentumNorm (q-liquidRootMinus D.weights) := by
  have hqnorm : Real.pi ≤ ‖q‖ := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    rcases hq with hq | hq
    · rw [← hq]; exact le_max_left _ _
    · rw [← hq]; exact le_max_right _ _
  have hs : 2*D.d.1+max (liquidRootAngle₁ D.weights) (liquidRootAngle₂ D.weights) < Real.pi := by
    unfold firstIntegrationBoundaryScale at hd
    linarith
  have hr := firstIntegration_liquidRoot_norm D.weights
  constructor
  · have hh := norm_sub_norm_le q (liquidRootPlus D.weights)
    rw [hr.1] at hh
    have he := momentumProductNorm_le (q-liquidRootPlus D.weights)
    linarith
  · have hh := norm_sub_norm_le q (liquidRootMinus D.weights)
    rw [hr.2] at hh
    have he := momentumProductNorm_le (q-liquidRootMinus D.weights)
    linarith

/-- Periodicity of every first-coordinate boundary jet of the actual fast symbol. -/
theorem firstIntegrationFast_boundary_jetX (D : FirstIntegrationCutoff)
    (hd : D.d.1 < firstIntegrationBoundaryScale D.weights) (u : ℝ) (r : ℕ) :
    infraredDirectionalJet (1,0) r (firstIntegrationFastMultiplier D) (Real.pi,u) =
      infraredDirectionalJet (1,0) r (firstIntegrationFastMultiplier D) (-Real.pi,u) := by
  have hp := firstIntegrationFast_boundary_away D hd (-Real.pi,u) (Or.inl (by simp [Real.pi_pos.le]))
  have hm := firstIntegrationFast_boundary_away D hd (Real.pi,u) (Or.inl (by simp [Real.pi_pos.le]))
  have he : (-Real.pi,u)+(2*Real.pi*(1 : ℤ),2*Real.pi*(0 : ℤ)) = (Real.pi,u) := by ext <;> simp <;> ring
  simpa only [he] using firstIntegrationFastMultiplier_boundary_jet D 1 0 (-Real.pi,u)
    hp.1 hp.2 (he.symm ▸ hm.1) (he.symm ▸ hm.2) (1,0) r

/-- Periodicity of every second-coordinate boundary jet of the actual fast symbol. -/
theorem firstIntegrationFast_boundary_jetY (D : FirstIntegrationCutoff)
    (hd : D.d.1 < firstIntegrationBoundaryScale D.weights) (u : ℝ) (r : ℕ) :
    infraredDirectionalJet (0,1) r (firstIntegrationFastMultiplier D) (u,Real.pi) =
      infraredDirectionalJet (0,1) r (firstIntegrationFastMultiplier D) (u,-Real.pi) := by
  have hp := firstIntegrationFast_boundary_away D hd (u,-Real.pi) (Or.inr (by simp [Real.pi_pos.le]))
  have hm := firstIntegrationFast_boundary_away D hd (u,Real.pi) (Or.inr (by simp [Real.pi_pos.le]))
  have he : (u,-Real.pi)+(2*Real.pi*(0 : ℤ),2*Real.pi*(1 : ℤ)) = (u,Real.pi) := by ext <;> simp <;> ring
  simpa only [he] using firstIntegrationFastMultiplier_boundary_jet D 0 1 (u,-Real.pi)
    hp.1 hp.2 (he.symm ▸ hm.1) (he.symm ▸ hm.2) (0,1) r

end TiltedIsing.Impl.RG
