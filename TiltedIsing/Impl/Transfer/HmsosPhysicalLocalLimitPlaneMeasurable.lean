-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitLogarithmic

/-! # Borel uniform physical plane events

Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Integer radii and a countable sequence of tolerances
express the same uniform-on-balls limit as real radii and tolerances.
-/
@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Uniform limiting plane of one physical height field. -/
def HmsosUniformPhysicalPlaneField (a b : ℝ) (h : HexCoord → ℤ) : Prop :=
  ∀ ε : ℝ,0 < ε → ∃ R₀ : ℝ,1 ≤ R₀ ∧ ∀ R : ℝ,R₀ ≤ R → ∀ z : HexCoord,
    physicalBaseRadius z ≤ R → |(h z : ℝ)+a*(z.1 : ℝ)+b*(z.2 : ℝ)| ≤ ε*R

/-- Countably many integer balls suffice for the source uniform limit. -/
theorem hmsosUniformPhysicalPlaneField_iff (a b : ℝ) (h : HexCoord → ℤ) :
    HmsosUniformPhysicalPlaneField a b h ↔
      ∀ k : ℕ,∃ N : ℕ,∀ n : ℕ,N ≤ n → ∀ z : HexCoord,
        physicalBaseRadius z ≤ n →
          |(h z : ℝ)+a*(z.1 : ℝ)+b*(z.2 : ℝ)| ≤ (n : ℝ)/(k+1) := by
  constructor
  · intro hh k
    obtain ⟨R₀,hR₀,hb⟩ := hh (1/(k+1)) (by positivity)
    refine ⟨Nat.ceil R₀,?_⟩
    intro n hn z hz
    have hR : R₀ ≤ (n : ℝ) := (Nat.le_ceil R₀).trans (by exact_mod_cast hn)
    simpa only [one_div,one_mul,div_eq_mul_inv,mul_comm] using hb n hR z hz
  · intro hh ε hε
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨N,hN⟩ := hh k
    refine ⟨max 1 (N : ℝ),le_max_left _ _,?_⟩
    intro R hR z hz
    have hR1 : 1 ≤ R := (le_max_left 1 (N : ℝ)).trans hR
    have hNR : (N : ℝ) ≤ R := (le_max_right 1 (N : ℝ)).trans hR
    have hn : N ≤ Nat.ceil R := by exact_mod_cast (hNR.trans (Nat.le_ceil R))
    have hnR : ((Nat.ceil R : ℕ) : ℝ) ≤ 2*R := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ R by linarith)
      linarith
    have hsmall := hN (Nat.ceil R) hn z (hz.trans (Nat.le_ceil R))
    have hd : (0 : ℝ) < k+1 := by positivity
    have hk' : 2 < ε*((k : ℝ)+1) := by
      have he := (div_lt_iff₀ hd).mp hk
      linarith
    have hbound : ((Nat.ceil R : ℕ) : ℝ)/((k : ℝ)+1) ≤ ε*R := by
      rw [div_le_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_right hk'.le (show 0 ≤ R by linarith)]
    exact hsmall.trans hbound

/-- The uniform limiting-plane event is Borel on the full field carrier. -/
theorem hmsosUniformPhysicalPlaneField_measurable (a b : ℝ) :
    MeasurableSet {h : HexCoord → ℤ | HmsosUniformPhysicalPlaneField a b h} := by
  simp_rw [hmsosUniformPhysicalPlaneField_iff]
  measurability

end
end TiltedIsing.Impl.Transfer
end

/-!
## Continuation statements

The declarations below are construction results or conditional helpers.
They do not register an unconditional source theorem. The source locations
and mathematical objects are specified in this provider's module docstring
and declaration docstrings. Verbatim Lean statements follow.

* Object hypotheses: the explicitly named reference, full fiber/family,
 measure, or matching arguments have their source carrier meanings.
* Dependency hypotheses: exactly the named source statement Props, or
 the displayed hypotheses of the construction helper; no construction
 helper is substituted for an unconditional source node.
* Quantifiers: every parameter preceding the colon is universal; all
 existential witnesses and their scope appear after the colon.
* Conclusions: the displayed type is the entire claimed construction
 result, including both observation branches where applicable.

### `hmsosUniformPhysicalPlaneField_iff`

```lean
theorem hmsosUniformPhysicalPlaneField_iff (a b: ℝ) (h: HexCoord → ℤ):
 HmsosUniformPhysicalPlaneField a b h ↔
 ∀ k: ℕ,∃ N: ℕ,∀ n: ℕ,N ≤ n → ∀ z: HexCoord,
 physicalBaseRadius z ≤ n →
 |(h z: ℝ)+a*(z.1 : ℝ)+b*(z.2 : ℝ)| ≤ (n: ℝ)/(k+1)
```

### `hmsosUniformPhysicalPlaneField_measurable`

```lean
theorem hmsosUniformPhysicalPlaneField_measurable (a b: ℝ):
 MeasurableSet {h: HexCoord → ℤ | HmsosUniformPhysicalPlaneField a b h}
```

-/
