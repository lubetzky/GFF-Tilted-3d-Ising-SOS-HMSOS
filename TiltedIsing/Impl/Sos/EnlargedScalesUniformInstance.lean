-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Instances.SosEnlargedScalesInstance

/-! # Uniform existence of the native SOS coefficient scales
§4 [`sec:model-grassmann`]. The period threshold follows β, and works for all
positive twists, hence uniformly on every compact positive slope range.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open Filter TiltedIsing.Impl.Lozenge

/-- Every sufficiently large temperature admits native scales on all
sufficiently large physical tori, uniformly in their positive twists. -/
theorem sosEnlargedScales_eventually_uniform :
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
      Nonempty (SosEnlargedCoefficientScales n Θ₁ Θ₂ β) := by
  obtain ⟨β₀,hβ₀⟩ := TiltedIsing.Impl.Instances.scales_exist
  filter_upwards [eventually_ge_atTop β₀] with β hβ
  obtain ⟨n₀,⟨B⟩⟩ := hβ₀ β hβ
  have hc : 0 < sosWitnessTorusSystoleConstant := sosWitnessTorusConstantProperties.2.1
  refine ⟨⌈3*historyRadius β/sosWitnessTorusSystoleConstant⌉₊,?_⟩
  intro n Θ₁ Θ₂ hn
  have hnR : 3*historyRadius β/sosWitnessTorusSystoleConstant ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hh := (div_le_iff₀ hc).mp hnR
  refine ⟨⟨B.betaPositive,B.radiusLower,B.lengthBound,B.budgetBound,?_⟩⟩
  have hs := mul_le_mul_of_nonneg_left (flatTorusSystole_ge_third n Θ₁ Θ₂) hc.le
  nlinarith

end TiltedIsing.Impl.Sos
end

/-!
## Native scale existence

```lean
theorem sosEnlargedScales_eventually_uniform :
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
      Nonempty (SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
```

* Source temperature tail: `∀ᶠ β in atTop`.
* Threshold after β: `∃ N`.
* All larger periods and positive twists: the three positive periods and `N ≤ n`.
* Actual coefficients: the full native scale record, including its torus-radius bound.
* This supplies an existence theorem; later universal statements over the
  record therefore do not rely on a potentially empty carrier.
-/
