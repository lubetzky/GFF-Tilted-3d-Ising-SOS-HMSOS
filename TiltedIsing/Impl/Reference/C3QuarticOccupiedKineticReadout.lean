-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedKineticFactor
public import TiltedIsing.Impl.Reference.C3WardUVKineticReadout
import Mathlib.Tactic

/-! # The occupied pair's actual four-mode exterior readout -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The diagonal pair coordinate of the two retained probes, with the
inverse Fourier area of both fields canceled and the pair readout sign retained. -/
@[expose] noncomputable def packet7C3OccupiedPairProbe
    (c L T : ℝ) (a : ℂ) (β₀ β₁ : Bool × Bool) (x y : ℝ × ℝ) (n : ℤ × ℤ) : ℂ :=
  if hn : n ∈ irModes c L then
    let i := irEquiv c L (⟨n, hn⟩, (1 : ℤˣ))
    (-((T : ℂ)^4)) * (basis _).coord {phiIdx i false, phiIdx i true}
      (ExteriorAlgebra.ι ℂ (packet7C3RetainedPositionProbe c L T a β₀ x) *
        ExteriorAlgebra.ι ℂ (packet7C3RetainedPositionProbe c L T a β₁ y))
  else 0

/-- The actual kinetic probe is the signed first-displacement test for
the two compatible labelled allocations. The two inverse field factors
are common to the four antiperiodic modes. -/
theorem packet7C3OccupiedPairProbe_grad_eq
    (c L T : ℝ) (hT : 0 < T) (a : ℂ) (β₀ β₁ : Bool × Bool)
    (x y : ℝ × ℝ) (d : Bool)
    (h₀ : ((0, 0) : ℤ × ℤ) ∈ irModes c L) (h₁ : gradMode₁ d ∈ irModes c L)
    (h₂ : gradMode₂ d ∈ irModes c L) (h₃ : ((-1, -1) : ℤ × ℤ) ∈ irModes c L) :
    ((T : ℂ) / (4 * Real.pi)) *
        gradCombo d (packet7C3OccupiedPairProbe c L T a β₀ β₁ x y) =
      a⁻¹^2 * (if β₀ = (true, true) ∧ β₁ = (true, false) then
          gradPhaseC d T (y-x)
        else if β₀ = (true, false) ∧ β₁ = (true, true) then
          -gradPhaseC d T (x-y)
        else 0) := by
  classical
  let Q (n : ℤ × ℤ) :=
    if β₀ = (true, true) ∧ β₁ = (true, false) then phaseExp (adaptedMode T n) (y-x)
    else if β₀ = (true, false) ∧ β₁ = (true, true) then -phaseExp (adaptedMode T n) (x-y)
    else 0
  have hQ (n : ℤ × ℤ) (hn : n ∈ irModes c L) :
      packet7C3OccupiedPairProbe c L T a β₀ β₁ x y n = a⁻¹^2 * Q n := by
    rw [packet7C3OccupiedPairProbe, dite_eq_left hn]
    exact packet7C3RetainedPositionProbe_quadratic c L T hT a n hn β₀ β₁ x y
  have hGrad : gradCombo d (packet7C3OccupiedPairProbe c L T a β₀ β₁ x y) =
      a⁻¹^2 * gradCombo d Q := by
    unfold gradCombo
    rw [hQ _ h₀, hQ _ h₁, hQ _ h₂, hQ _ h₃]
    ring
  rw [hGrad]
  by_cases hF : β₀ = (true, true) ∧ β₁ = (true, false)
  · simp only [Q, if_pos hF, gradPhaseC]
    exact mul_left_comm _ _ _
  · by_cases hR : β₀ = (true, false) ∧ β₁ = (true, true)
    · simp only [Q, if_neg hF, if_pos hR, gradPhaseC, gradCombo]
      ring
    · simp [Q, hF, hR, gradCombo]

/-- Both nonzero allocations of the exterior readout cost at most one
moment of the relative position. -/
theorem packet7C3OccupiedPairProbe_grad_norm_le
    (c L T : ℝ) (hT : 0 < T) (a : ℂ) (β₀ β₁ : Bool × Bool)
    (x y : ℝ × ℝ) (d : Bool)
    (h₀ : ((0, 0) : ℤ × ℤ) ∈ irModes c L) (h₁ : gradMode₁ d ∈ irModes c L)
    (h₂ : gradMode₂ d ∈ irModes c L) (h₃ : ((-1, -1) : ℤ × ℤ) ∈ irModes c L) :
    ‖((T : ℂ) / (4 * Real.pi)) *
        gradCombo d (packet7C3OccupiedPairProbe c L T a β₀ β₁ x y)‖ ≤
      ‖a⁻¹‖^2 * ‖y-x‖ := by
  rw [packet7C3OccupiedPairProbe_grad_eq c L T hT a β₀ β₁ x y d h₀ h₁ h₂ h₃,
    norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
  split_ifs
  · exact (norm_gradPhaseC_le d hT _).trans (norm_crd_le d _)
  · rw [norm_neg, norm_sub_rev y x]
    exact (norm_gradPhaseC_le d hT _).trans (norm_crd_le d _)
  · exact norm_zero.trans_le (norm_nonneg _)

/-- The physical kinetic coordinate, evaluated at the four retained
modes and transported period `s*L`, tends to the signed first moment
of the two incoming positions. -/
theorem packet7C3OccupiedPairProbe_grad_tendsto
    (c s : ℝ) (hc : 0 < c) (hs : 0 < s) (a : ℂ) (β₀ β₁ : Bool × Bool)
    (x y : ℝ × ℝ) (d : Bool) :
    Tendsto (fun L : ℝ => (((s*L : ℝ) : ℂ) / (4 * Real.pi)) *
        gradCombo d (packet7C3OccupiedPairProbe c L (s*L) a β₀ β₁ x y))
      atTop (𝓝 (a⁻¹^2 * (if β₀ = (true, true) ∧ β₁ = (true, false) then
          Complex.I * (crd d (y-x) : ℂ)
        else if β₀ = (true, false) ∧ β₁ = (true, true) then
          -(Complex.I * (crd d (x-y) : ℂ))
        else 0))) := by
  have h₁ : gradMode₁ d = (0,0) ∨ gradMode₁ d = (-1,0) ∨
      gradMode₁ d = (0,-1) ∨ gradMode₁ d = (-1,-1) := by
    cases d <;> simp [gradMode₁]
  have h₂ : gradMode₂ d = (0,0) ∨ gradMode₂ d = (-1,0) ∨
      gradMode₂ d = (0,-1) ∨ gradMode₂ d = (-1,-1) := by
    cases d <;> simp [gradMode₂]
  have hEq : (fun L : ℝ => (((s*L : ℝ) : ℂ) / (4 * Real.pi)) *
        gradCombo d (packet7C3OccupiedPairProbe c L (s*L) a β₀ β₁ x y)) =ᶠ[atTop]
      (fun L => a⁻¹^2 * (if β₀ = (true, true) ∧ β₁ = (true, false) then
          gradPhaseC d (s*L) (y-x)
        else if β₀ = (true, false) ∧ β₁ = (true, true) then
          -gradPhaseC d (s*L) (x-y)
        else 0)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_minimalMode_mem c hc (Or.inl rfl),
      eventually_minimalMode_mem c hc h₁, eventually_minimalMode_mem c hc h₂,
      eventually_minimalMode_mem c hc (Or.inr (Or.inr (Or.inr rfl)))] with L hL h₀ h₁ h₂ h₃
    exact packet7C3OccupiedPairProbe_grad_eq c L (s*L) (mul_pos hs hL)
      a β₀ β₁ x y d h₀ h₁ h₂ h₃
  refine Tendsto.congr' hEq.symm ?_
  have hT : Tendsto (fun L : ℝ => s*L) atTop atTop := by
    apply tendsto_atTop.mpr
    intro R
    filter_upwards [eventually_ge_atTop (R/s)] with L hL
    exact mul_comm L s ▸ (div_le_iff₀ hs).mp hL
  have hPhase (w : ℝ × ℝ) :
      Tendsto (fun L : ℝ => gradPhaseC d (s*L) w) atTop (𝓝 (Complex.I * (crd d w : ℂ))) :=
    (tendsto_gradPhaseC d tendsto_const_nhds).comp hT
  split_ifs
  · exact (hPhase (y-x)).const_mul _
  · exact (hPhase (x-y)).neg.const_mul _
  · exact tendsto_const_nhds

end TiltedIsing.Impl.Reference
