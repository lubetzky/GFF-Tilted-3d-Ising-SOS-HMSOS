-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosEnlargedCoefficients
public import TiltedIsing.Impl.Sos.PositiveExpansionCoefficients
public import TiltedIsing.Impl.Sos.TwoStepHistoryInstance

/-! # Non-vacuity of SOS enlarged scales and connected component histories

Explicit witnesses. The temperature threshold
precedes the temperature; the torus size is chosen afterward. The component
witness has one outer defect and no inner defects.
-/

@[expose] public section
namespace TiltedIsing.Impl.Instances
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge

private theorem scaleParameters_exist (C c : ℝ) (hCpos : 0 < C) (hc0 : 0 < c) : ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
    0 < β ∧ 2 ≤ historyRadius β ∧ C * historyRadius β ^ 2 ≤ historyLength β ∧
    C * historyLength β ≤ Real.sqrt β ∧ ∃ m : ℕ, historyRadius β ≤ c * (((m : ℝ) + 1) / 3) := by
  have h6c : 0 < 6 / c := div_pos (by norm_num) hc0
  refine ⟨(4 * C + 2 + 6 / c) ^ (100 : ℕ), fun β hβ => ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 4 * C + 2 + 6 / c := ⟨_, rfl⟩
  rw [← hX] at hβ
  have hX2 : 2 ≤ X := by linarith
  have hβ0 : 0 < β := lt_of_lt_of_le (pow_pos (by linarith) _) hβ
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = β ^ (1 / 100 : ℝ) := ⟨_, rfl⟩
  have hxX : X ≤ x := by
    have := Real.rpow_le_rpow (pow_nonneg (by linarith) _) hβ (by norm_num : (0:ℝ) ≤ 1/100)
    rw [hx]; convert this using 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hx1 : 1 ≤ x := by linarith
  have h10 : β ^ (1 / 10 : ℝ) = x ^ 10 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]; norm_num
  have h50 : Real.sqrt β = x ^ 50 := by
    rw [hx, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]; norm_num
  have hxpos : 0 < x := by linarith
  have hR1 : historyRadius β ≤ x + 1 := by
    unfold historyRadius; rw [← hx]; exact (Nat.ceil_lt_add_one hxpos.le).le
  have hR2 : x ≤ historyRadius β := by unfold historyRadius; rw [← hx]; exact Nat.le_ceil _
  have hL1 : historyLength β ≤ x ^ 10 + 1 := by
    unfold historyLength; rw [h10]; exact (Nat.ceil_lt_add_one (pow_pos hxpos 10).le).le
  have hL2 : x ^ 10 ≤ historyLength β := by
    unfold historyLength; rw [h10]; exact Nat.le_ceil _
  have hxC : 4 * C ≤ x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hR3 : historyRadius β ≤ 2 * x := by linarith
  have hp3 : x ^ 3 ≤ x ^ 10 := pow_le_pow_right₀ hx1 (by norm_num)
  have hp11 : x ^ 11 ≤ x ^ 50 := pow_le_pow_right₀ hx1 (by norm_num)
  have hp1 : 1 ≤ x ^ 10 := one_le_pow₀ hx1
  refine ⟨hβ0, by linarith, ?_, ?_, ?_⟩
  · have h1 : historyRadius β ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    have h2 : C * historyRadius β ^ 2 ≤ C * (4 * x ^ 2) := mul_le_mul_of_nonneg_left h1 hCpos.le
    have h3 : C * (4 * x ^ 2) ≤ x * x ^ 2 := by nlinarith [sq_nonneg x]
    have : x * x ^ 2 = x ^ 3 := by ring
    linarith
  · have h2 : C * historyLength β ≤ C * (2 * x ^ 10) :=
      mul_le_mul_of_nonneg_left (by linarith) hCpos.le
    have h3 : C * (2 * x ^ 10) ≤ x * x ^ 10 := by nlinarith
    have : x * x ^ 10 = x ^ 11 := by ring
    rw [h50]; linarith
  · obtain ⟨m, hm⟩ := exists_nat_gt (3 * (x + 1) / c)
    refine ⟨m, ?_⟩
    have := (div_lt_iff₀ hc0).mp hm
    nlinarith

/-- For every sufficiently large inverse temperature, the enlarged scale record
has an instance on a sufficiently large torus. -/
theorem scales_exist : ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∃ n : ℕ+,
    Nonempty (SosEnlargedCoefficientScales n 1 1 β) := by
  have hP := sosWitnessTorusConstantProperties
  obtain ⟨β₀, hβ₀⟩ := scaleParameters_exist sosWitnessTorusRadiusConstant sosWitnessTorusSystoleConstant hP.1 hP.2.1
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨h1, h2, h3, h4, m, hm⟩ := hβ₀ β hβ
  refine ⟨Nat.succPNat m, ⟨⟨h1, h2, h3, h4, ?_⟩⟩⟩
  have hs : ((m : ℝ) + 1) / 3 ≤ flatTorusSystole (Nat.succPNat m) 1 1 := by
    simpa using flatTorusSystole_ge_third (Nat.succPNat m) 1 1
  exact hm.trans (mul_le_mul_of_nonneg_left hs hP.2.1.le)

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris in
/-- An actual nonempty one-defect history has connected overlap graph. -/
theorem comp_exists : ∃ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (P : Set (SosExpansionPlaquette φ hφ)),
    Nonempty (SosExpansionComponentHistory P) := by
  refine ⟨2, 1, 2, Wit.phiP, Wit.phiS_monotone, sosExpansionHistoryFootprint Wit.hist,
    ⟨Wit.hist, ?_, rfl⟩⟩
  haveI : Nonempty (HistoryDefect Wit.hist) := ⟨Sum.inl Wit.aOut⟩
  have hs : Subsingleton (HistoryDefect Wit.hist) := by
    constructor
    intro a b
    rcases a with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases b with ⟨b, hb⟩ | ⟨b, hb⟩
    · have h1 : a = Wit.dOut := Finset.mem_singleton.1 ha
      have h2 : b = Wit.dOut := Finset.mem_singleton.1 hb
      subst h1; subst h2; rfl
    · exact absurd hb (Finset.notMem_empty _)
    · exact absurd ha (Finset.notMem_empty _)
    · exact absurd ha (Finset.notMem_empty _)
  exact ⟨fun u v => by rw [Subsingleton.elim u v]⟩

end TiltedIsing.Impl.Instances
end

/-!
## Statements (explicit witnesses, not source nodes)

```lean
theorem scales_exist : ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∃ n : ℕ+,
    Nonempty (SosEnlargedCoefficientScales n 1 1 β)
```

* Large temperature: `∃ β₀, ∀ β, β₀ ≤ β`.
* Admissible quotient size: `∃ n : ℕ+`, after β.
* Non-vacuity: `Nonempty` of the actual scale record, including its systole test.

```lean
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris in
theorem comp_exists : ∃ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (P : Set (SosExpansionPlaquette φ hφ)),
    Nonempty (SosExpansionComponentHistory P)
```

* Actual quotient and monotone reference: the existential periods, `φ`, `hφ`.
* Actual footprint: `P` is the footprint of `Wit.hist`.
* Connected history: the subtype `SosExpansionComponentHistory P` includes
  its connected overlap graph and exact footprint. The explicit inhabitant
  has one outer defect, so the witness is not an empty history.
-/
