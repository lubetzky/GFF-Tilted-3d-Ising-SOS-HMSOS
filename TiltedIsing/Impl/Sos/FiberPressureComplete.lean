-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.FiberPressureTVLimit
public import TiltedIsing.Impl.Sos.FiberPressureTwoTemperature

@[expose] public section
namespace TiltedIsing.Impl.Sos
open Filter Topology TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Uniform pressure, complete-fiber TV convergence, and the two-temperature
comparison of `cor:sos-fiber-pressure` (Corollary 4.14 [`cor:sos-fiber-pressure`]). -/
theorem sosFiberPressure_node :
    (∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1),
        1 ≤ (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
          ENNReal.ofReal (Real.exp (-t * h.excess))) ∧
        (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
          ENNReal.ofReal (Real.exp (-t * h.excess))) ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) *
            (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ)))) ∧
    (∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1),
      let w := fun h : twoStepHistory n Θ₁ Θ₂ φ hφ => Real.exp (-t * h.excess)
      (∀ J h, fiberRestrictedMass w (sosFiberCutoff J) h =
        (if sosFiberCutoff J h then w h / (∑' g, w g) else 0) /
          (fiberRestrictedPartition w (sosFiberCutoff J) / (∑' g, w g))) ∧
      (∀ J, fiberRestrictionTV w (sosFiberCutoff J) =
        1 - fiberRestrictedPartition w (sosFiberCutoff J) / (∑' g, w g)) ∧
      Tendsto (fun J => fiberRestrictionTV w (sosFiberCutoff J)) atTop (𝓝 0)) ∧
    (∃ C t₀ : ℝ, 0 < C ∧ ∀ t₁ t₂ : ℝ,
      t₀ ≤ t₂ → t₀ ≤ t₁ - C * Real.exp (-t₂ / 64) →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1),
      (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ, sosTwoTemperatureWeight t₁ t₂ h) ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t₂ / 64) *
          (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ))) *
        sosHmsosFiberPartition (t₁ - C * Real.exp (-t₂ / 64)) φ hφ) :=
  ⟨sosFiberPressure_pressureBound, sosFiberPressure_tvLimit, sosFiberPressure_twoTemperature⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## Statements

Statements are verbatim in the namespace and section context above.

### `cor:sos-fiber-pressure`

```lean
theorem sosFiberPressure_node :
    (∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1),
        1 ≤ (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
          ENNReal.ofReal (Real.exp (-t * h.excess))) ∧
        (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
          ENNReal.ofReal (Real.exp (-t * h.excess))) ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) *
            (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ)))) ∧
    (∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1),
      let w := fun h : twoStepHistory n Θ₁ Θ₂ φ hφ => Real.exp (-t * h.excess)
      (∀ J h, fiberRestrictedMass w (sosFiberCutoff J) h =
        (if sosFiberCutoff J h then w h / (∑' g, w g) else 0) /
          (fiberRestrictedPartition w (sosFiberCutoff J) / (∑' g, w g))) ∧
      (∀ J, fiberRestrictionTV w (sosFiberCutoff J) =
        1 - fiberRestrictedPartition w (sosFiberCutoff J) / (∑' g, w g)) ∧
      Tendsto (fun J => fiberRestrictionTV w (sosFiberCutoff J)) atTop (𝓝 0)) ∧
    (∃ C t₀ : ℝ, 0 < C ∧ ∀ t₁ t₂ : ℝ,
      t₀ ≤ t₂ → t₀ ≤ t₁ - C * Real.exp (-t₂ / 64) →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1),
      (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ, sosTwoTemperatureWeight t₁ t₂ h) ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t₂ / 64) *
          (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ))) *
        sosHmsosFiberPartition (t₁ - C * Real.exp (-t₂ / 64)) φ hφ)
```

* First conjunct: uniform pressure between 1 and exp(C exp(-t/64) N₀), with absolute constants before all data.
* Second conjunct: conditioning formula, exact TV identity and convergence for both inverse-step cutoffs on the complete carrier.
* Third conjunct: two-temperature comparison with ε(t₂)=C exp(-t₂/64), under the printed shifted-temperature threshold.
* Every monotone reference: the explicit φ,hφ binders in each clause.
* N₀ is `periodicFiberPressureArea`, identified with the reference face count by the pressure proof.
-/
