-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVCellTaylor
public import TiltedIsing.Impl.RG.GaussianUVCellCutoff
import all TiltedIsing.Impl.RG.GaussianUVCellCutoff
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # The signed fixed-period ultraviolet limit as a tested order sum -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology
open TiltedIsing.Impl.Reference GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

/-- The upper-cutoff limit of the actual labelled derivative evaluates
the measured torus coefficient kernels, summed at the given coupling. -/
theorem packet8UV_finite_tendsto_cellSum {D : AdaptedInfraredCutoffData} {g : ℝ}
    (d : Disc D g) {L : ℝ} (h₁ : 1 ≤ L) (hSize : 8 ≤ packet8UVTorusSize D L)
    (a b : Bool) (X Y : Profile)
    (hφ : Continuous fun p : Momentum =>
      packet8ProfileFourier X (-(packet7C3Parameters D).chart p) *
        packet8ProfileFourier Y ((packet7C3Parameters D).chart p))
    (hc : HasCompactSupport fun p : Momentum =>
      packet8ProfileFourier X (-(packet7C3Parameters D).chart p) *
        packet8ProfileFourier Y ((packet7C3Parameters D).chart p)) :
    let φ := fun p : Momentum => packet8ProfileFourier X (-(packet7C3Parameters D).chart p) *
      packet8ProfileFourier Y ((packet7C3Parameters D).chart p)
    let YL := d.limits.2.2.choose L (packet8ChiralitySign a) (packet8ChiralitySign b)
    Tendsto (finite D g (labels a b X Y) L) atTop
      (𝓝 (∑' j : ℕ, (calibration D g a b * (g : ℂ)^j) *
        ∫ z : Momentum in Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2),
          YL j z * packet7C3WardUVPeriodicTest 1 L φ (-z))) := by
  intro φ YL
  let T (z : Momentum) := packet7C3WardUVPeriodicTest 1 L φ (-z)
  let C := Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2)
  let S j := calibration D g a b * (g : ℂ)^j
  let U (N : ℤ) (j : ℕ) :=
    S j * ∫ z in C, packet8UVYkernel D j L N (packet8ChiralitySign a)
      (packet8ChiralitySign b) z * T z
  let V (j : ℕ) := S j * ∫ z in C, YL j z * T z
  have hL := zero_lt_one.trans_le h₁
  obtain ⟨B, hB, hb⟩ := packet7C3WardUVPeriodicTest_bounded 1 L hL φ hc
  have hT : Continuous T :=
    ((packet7C3WardUVPeriodicTest_tendsto 1 φ hφ hc).1 ⟨L, h₁⟩).comp continuous_neg
  have hhg := d.small.trans_le (min_le_left d.γ d.δ)
  have hγ := (abs_nonneg g).trans_lt hhg
  let w := |g| / d.γ
  have hw₀ : 0 ≤ w := div_nonneg (abs_nonneg g) hγ.le
  have hw₁ : w < 1 := (div_lt_one hγ).mpr hhg
  have hS : Summable (fun j : ℕ => (‖calibration D g a b‖ * B * d.C) * w^j) :=
    (summable_geometric_of_lt_one hw₀ hw₁).mul_left _
  have hEach (j : ℕ) : Tendsto (fun N => U N j) atTop (𝓝 (V j)) :=
    (packet8UV_cell_test_cutoff_tendsto d hSize a b j T hT hB (fun z => hb (-z))).const_mul (S j)
  have hDom : ∀ᶠ N : ℤ in atTop, ∀ j : ℕ,
      ‖U N j‖ ≤ (‖calibration D g a b‖ * B * d.C) * w^j := by
    filter_upwards [(cofinal D).2] with N hN j
    have hMass := packet8UVYkernel_cell_orderMass_le d hSize hN a b j
    have hi := integral_mul_norm_le_weightedMass D d.limits.1.le hB
      (div_nonneg d.C_pos.le (pow_nonneg hγ.le j)) (volume.restrict C) _ T
      (fun z => hb (-z)) hMass
    unfold U S
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
    rw [div_pow]
    ring
  apply (tendsto_tsum_of_dominated_convergence hS hEach hDom).congr'
  filter_upwards [(cofinal D).2] with N hN
  exact (packet8UV_finite_hasSum_cellTests d hL hSize N hN a b X Y hc).tsum_eq

end TiltedIsing.Impl.RG.Weak51.UVPairDraft
