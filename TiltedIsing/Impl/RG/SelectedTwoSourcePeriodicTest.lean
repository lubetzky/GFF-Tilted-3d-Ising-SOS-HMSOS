-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVScalarRiemann
import Mathlib.Tactic

/-! # The periodic Fourier test of a shell displacement -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- The periodic test on a shell displacement in square coordinates.
Its spectrum is in the original momentum units and its phase uses the
compact-width position units. -/
noncomputable def packet8PeriodicShellTest (s L : ℝ) (φ : (ℝ × ℝ) → ℂ)
    (y : ℝ × ℝ) : ℂ :=
  ((L : ℂ)^2)⁻¹ * ∑' q : ℤ × ℤ,
    let p := packet7C3WardPeriodicMode L q
    φ p * Complex.exp (Complex.I * ((p.1 * y.1 + p.2 * y.2) / s : ℝ))

/-- The shell Fourier tests are continuous, uniformly bounded for all large
real periods and converge pointwise to the plane inverse Fourier integral.
The spectrum may include the zero mode. -/
theorem packet8PeriodicShellTest_tendsto
    (s : ℝ) (φ : (ℝ × ℝ) → ℂ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∀ L ≥ (1 : ℝ), Continuous (packet8PeriodicShellTest s L φ)) ∧
    (∀ y, Tendsto (fun L : ℝ => packet8PeriodicShellTest s L φ y) atTop
      (𝓝 (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ p : ℝ × ℝ,
        φ p * Complex.exp (Complex.I * ((p.1 * y.1 + p.2 * y.2) / s : ℝ))))) ∧
    ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ y, ‖packet8PeriodicShellTest s L φ y‖ ≤ C := by
  let ψ (p : ℝ × ℝ) := φ p * (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ)
  have hψ : Continuous ψ := by unfold ψ; fun_prop
  have hcψ : HasCompactSupport ψ := hc.mul_right
  have he (p y : ℝ × ℝ) :
      packet7C3WardUVFourierTest s ψ p y =
        φ p * Complex.exp (Complex.I * ((p.1 * y.1 + p.2 * y.2) / s : ℝ)) := by
    unfold packet7C3WardUVFourierTest ψ
    rw [mul_assoc (φ p), ← Complex.ofReal_mul, ← Real.exp_add]
    rw [show -(p.1 ^ 2 + p.2 ^ 2) / 4 + (p.1 ^ 2 + p.2 ^ 2) / 4 = 0 by ring]
    simp
  have hT (L : ℝ) (y : ℝ × ℝ) :
      packet7C3WardUVPeriodicTest s L ψ y = packet8PeriodicShellTest s L φ y := by
    unfold packet7C3WardUVPeriodicTest packet8PeriodicShellTest
    simp only [he]
  obtain ⟨hcont, hlim, C, hC, hbound⟩ := packet7C3WardUVPeriodicTest_tendsto s ψ hψ hcψ
  let e (L : ℝ) : Ici (1 : ℝ) := ⟨max 1 L, le_max_left _ _⟩
  have heTop : Tendsto e atTop atTop :=
    tendsto_atTop.2 fun w => (eventually_ge_atTop w.val).mono fun L hL =>
      hL.trans (le_max_right 1 L)
  have heId : ∀ᶠ L in atTop, (e L).val = L :=
    (eventually_ge_atTop (1 : ℝ)).mono fun _ h => max_eq_right h
  refine ⟨fun L hL => ?_, fun y => ?_, C, hC, ?_⟩
  · rw [← funext (hT L)]
    exact hcont ⟨L, hL⟩
  · have h := (hlim y).comp heTop
    simp only [packet7C3WardUVPlaneTest, he] at h
    refine h.congr' ?_
    filter_upwards [heId] with L hL
    simp only [Function.comp_apply, hT, hL]
  · have h := heTop.eventually hbound
    filter_upwards [h, heId] with L hL hE
    simpa only [hT, hE] using hL

end TiltedIsing.Impl.RG.Weak51
