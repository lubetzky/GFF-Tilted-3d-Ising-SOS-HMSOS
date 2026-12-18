-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFermiWeights
import Mathlib.Tactic

/-! # Aggregate ordered endpoint estimates

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. All sums below are extended
nonnegative sums. The estimates keep the actual coefficient, root,
flavor multiplicity, factorial, and positive spatial reserve.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
variable [LinearOrder FieldOccurrence]

/-- The whole rooted spatial sum in one degree is controlled by the
original anchored support norm. No summability assumption is used. -/
theorem initialEndpoint_rootedSpatialSum_le
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (k : ℕ) (root : ℤ × ℤ) (s κ η : ℝ)
    (a c : {x : ℝ // 0 < x}) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hκ : 0 ≤ κ) (hη : 0 < η) (hmargin : 2 * κ * Real.sqrt s + η ≤ a.val) :
    (∑' α : Fin (k + 1) → Fin 4, ∑' x : Fin (k + 1) → ℤ × ℤ,
      if x 0 = root then ENNReal.ofReal
        (‖initialEndpoint_fermiKernel K p (k + 1) α x‖ *
          ((1 + s * conditionalRGTupleDiameter x) ^ 2 *
            Real.exp (2 * κ * conditionalRGPositionTreeLength s x))) else 0) ≤
      ENNReal.ofReal ((1 + 4 / η ^ 2 + 24 / η ^ 4) / c.val ^ (k + 1)) *
        (2 : ℝ≥0∞) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ≥0∞) *
          (4 * anchoredKernelNorm K a c) := by
  let B : Finset FieldOccurrence → ℝ≥0∞ := fun S => ENNReal.ofReal
    (‖K S‖ * c.val ^ S.card * Real.exp (a.val * anchoredTreeLength S))
  have hc₀ : 0 ≤ c.val := c.property.le
  let D := ENNReal.ofReal ((1 + 4 / η ^ 2 + 24 / η ^ 4) / c.val ^ (k + 1))
  calc
    _ ≤ ∑' α : Fin (k + 1) → Fin 4, ∑' x : Fin (k + 1) → ℤ × ℤ,
        D * (if Function.Injective (initialEndpoint_originalTuple α x) ∧ x 0 = root
          then B (Finset.univ.image (initialEndpoint_originalTuple α x)) else 0) := by
      apply ENNReal.tsum_le_tsum
      intro α
      apply ENNReal.tsum_le_tsum
      intro x
      by_cases hr : x 0 = root
      · simp only [hr, ite_true, and_true]
        have h := ENNReal.ofReal_le_ofReal
          (initialEndpoint_fermiSpatialWeight_le K p k α x s κ a.val η c.val
            hs hs₁ hκ hη c.property hmargin)
        simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤
          (1 + 4 / η ^ 2 + 24 / η ^ 4) / c.val ^ (k + 1)),
          apply_ite ENNReal.ofReal, ENNReal.ofReal_zero, D, B] using h
      · simp [hr]
    _ = D * ∑' α : Fin (k + 1) → Fin 4, ∑' x : Fin (k + 1) → ℤ × ℤ,
        if Function.Injective (initialEndpoint_originalTuple α x) ∧ x 0 = root
          then B (Finset.univ.image (initialEndpoint_originalTuple α x)) else 0 := by
      simp only [ENNReal.tsum_mul_left]
    _ ≤ D * ((2 : ℝ≥0∞) ^ (k + 1) *
        ∑' v : Fin (k + 1) → FieldOccurrence,
          if Function.Injective v ∧ (v 0).2 = root then B (Finset.univ.image v) else 0) := by
      apply mul_le_mul' le_rfl
      exact initialEndpoint_flavor_tsum_le (k + 1)
        (fun v => if Function.Injective v ∧ (v 0).2 = root then B (Finset.univ.image v) else 0)
    _ ≤ D * ((2 : ℝ≥0∞) ^ (k + 1) *
        ((Nat.factorial (k + 1) : ℝ≥0∞) *
          ∑' S : Finset FieldOccurrence, if S.card = k + 1 then
            ∑' α : Fin 4, if (α,root) ∈ S then B S else 0 else 0)) := by
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (initialEndpoint_positionRoot_tuple_tsum_le k root B))
    _ ≤ D * ((2 : ℝ≥0∞) ^ (k + 1) *
        ((Nat.factorial (k + 1) : ℝ≥0∞) * (4 * anchoredKernelNorm K a c))) := by
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (initialEndpoint_supportRoot_sector_le K a c root (k + 1))))
    _ = _ := by simp only [mul_assoc]; rfl

/-- Explicit all-degree cost of ordering, flavors and spatial localization.
The degree reserve is fixed before the infrared scale and temperature. -/
@[expose] noncomputable def initialEndpoint_aggregateCost
    (ε : ConditionalRGDegreeParameter) (s η c : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal
    ((Real.rpow ε.val (-(n : ℝ)) * Real.rpow s ((n : ℝ) / 2 - 2) /
        (Nat.factorial (n - 1) : ℝ)) *
      ((1 + 4 / η ^ 2 + 24 / η ^ 4) / c ^ n) * 2 ^ n *
        (Nat.factorial n : ℝ) * 4)

/-- The aggregate endpoint norm of the actual phased ordered lift is
bounded by its original support norm, with an explicit numerical cost.
This is an internal conversion theorem, before first-step instantiation. -/
theorem initialEndpoint_aggregateNorm_le
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (ε : ConditionalRGDegreeParameter) (s κ : {x : ℝ // 0 < x})
    (η : ℝ) (a c : {x : ℝ // 0 < x}) (hs₁ : s.val ≤ 1)
    (hη : 0 < η) (hmargin : 2 * κ.val * Real.sqrt s.val + η ≤ a.val) :
    conditionalRGInfraredEndpointNorm ε s κ (initialEndpoint_fermiKernel K p) ≤
      initialEndpoint_aggregateCost ε s.val η c.val * anchoredKernelNorm K a c := by
  have hc₀ : 0 ≤ c.val := c.property.le
  have hs₀ : 0 ≤ s.val := s.property.le
  have he₀ : 0 ≤ ε.val := ε.property.1.le
  unfold conditionalRGInfraredEndpointNorm initialEndpoint_aggregateCost
  rw [← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro n
  split_ifs with hn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hsum : (⨆ root : ℤ × ℤ,
        ∑' α : Fin (k + 1) → Fin 4, ∑' x : Fin (k + 1) → ℤ × ℤ,
          if x 0 = root then ENNReal.ofReal
            (‖initialEndpoint_fermiKernel K p (k + 1) α x‖ *
              (1 + s.val * conditionalRGTupleDiameter x) ^ 2 *
                Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val x)) else 0) ≤
        ENNReal.ofReal ((1 + 4 / η ^ 2 + 24 / η ^ 4) / c.val ^ (k + 1)) *
          (2 : ℝ≥0∞) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ≥0∞) *
            (4 * anchoredKernelNorm K a c) := by
      apply iSup_le
      intro root
      simpa only [mul_assoc] using initialEndpoint_rootedSpatialSum_le
        K p k root s.val κ.val η a c s.property hs₁ κ.property.le hη hmargin
    apply (mul_le_mul' le_rfl hsum).trans_eq
    rw [ENNReal.ofReal_mul' (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_mul' (Nat.cast_nonneg _),
      ENNReal.ofReal_mul' (by positivity : (0 : ℝ) ≤ 2 ^ k.succ),
      ENNReal.ofReal_mul' (by positivity : (0 : ℝ) ≤
        (1 + 4 / η ^ 2 + 24 / η ^ 4) / c.val ^ k.succ)]
    simp only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    simp only [Nat.succ_eq_add_one]
    ring
  · exact bot_le

/-- The factorial left after removing nonroot orderings is only linear
in degree; the degree-zero term is harmless in the numerical majorant. -/
theorem initialEndpoint_factorialRatio_le (n : ℕ) :
    (Nat.factorial n : ℝ) / (Nat.factorial (n - 1) : ℝ) ≤ n + 1 := by
  cases n with
  | zero => norm_num
  | succ k =>
    rw [Nat.factorial_succ]
    push_cast
    have hf : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel_right₀ _ hf]
    push_cast
    linarith

/-- A degree reserve chosen before s and β makes the all-degree cost
finite, with an explicit bound independent of degree and range. -/
theorem initialEndpoint_aggregateCost_le
    (ε : ConditionalRGDegreeParameter) (s η c : ℝ)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hη : 0 < η) (hc : 0 < c)
    (hreserve : 4 / ε.val ≤ c) :
    initialEndpoint_aggregateCost ε s η c ≤
      ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s ^ 2)⁻¹) := by
  have he₀ : 0 ≤ ε.val := ε.property.1.le
  let C := 1 + 4 / η ^ 2 + 24 / η ^ 4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hq : (2 / c) / ε.val ≤ (1 / 2 : ℝ) := by
    have hh := (div_le_iff₀ ε.property.1).mp hreserve
    apply (div_le_iff₀ ε.property.1).mpr
    apply (div_le_iff₀ hc).mpr
    nlinarith
  have hdegree (n : ℕ) := initialEndpoint_degreeWeight_le ε n s (2 / c) hs hs₁ (by positivity)
  have hterm (n : ℕ) :
      (Real.rpow ε.val (-(n : ℝ)) * Real.rpow s ((n : ℝ) / 2 - 2) /
          (Nat.factorial (n - 1) : ℝ)) * (C / c ^ n) * 2 ^ n *
          (Nat.factorial n : ℝ) * 4 ≤
        (4 * C * (s ^ 2)⁻¹) * (((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) := by
    have hd := (hdegree n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ (2 / c) / ε.val) hq n)
        (by positivity : 0 ≤ (s ^ 2)⁻¹))
    have hf := initialEndpoint_factorialRatio_le n
    calc
      _ = (4 * C) *
          (Real.rpow ε.val (-(n : ℝ)) * Real.rpow s ((n : ℝ) / 2 - 2) * (2 / c) ^ n) *
            ((Nat.factorial n : ℝ) / (Nat.factorial (n - 1) : ℝ)) := by
        rw [div_pow]
        ring
      _ ≤ (4 * C) * ((s ^ 2)⁻¹ * (1 / 2 : ℝ) ^ n) * ((n : ℝ) + 1) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hd (by positivity)
        · exact hf
        · positivity
        · positivity
      _ = _ := by ring
  have hgeo : HasSum (fun n : ℕ => ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) 4 := by
    have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    have h₂ := hasSum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℝ)) (by norm_num)
    convert h₁.add h₂ using 1 <;> norm_num [add_mul]
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal
        ((4 * C * (s ^ 2)⁻¹) * (((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n)) :=
      ENNReal.tsum_le_tsum (fun n => ENNReal.ofReal_le_ofReal (hterm n))
    _ = ENNReal.ofReal ((4 * C * (s ^ 2)⁻¹) * 4) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        (hgeo.summable.mul_left _), tsum_mul_left, hgeo.tsum_eq]
    _ = _ := by congr 1; dsimp [C]; ring

/-- Complete finite aggregate bound for the ordered Fermi lift, before
instantiating the coefficient with the actual first-step output. -/
theorem initialEndpoint_norm_le
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (ε : ConditionalRGDegreeParameter) (s κ : {x : ℝ // 0 < x})
    (η : ℝ) (a c : {x : ℝ // 0 < x}) (hs₁ : s.val ≤ 1)
    (hη : 0 < η) (hmargin : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hreserve : 4 / ε.val ≤ c.val) :
    conditionalRGInfraredEndpointNorm ε s κ (initialEndpoint_fermiKernel K p) ≤
      ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹) *
        anchoredKernelNorm K a c :=
  (initialEndpoint_aggregateNorm_le K p ε s κ η a c hs₁ hη hmargin).trans
    (mul_le_mul' (initialEndpoint_aggregateCost_le ε s.val η c.val
      s.property hs₁ hη c.property hreserve) le_rfl)

/-- Exact support-coordinate changes of unit modulus leave the entire
aggregate endpoint norm unchanged. In particular the finite-window
exterior transport sign has no numerical cost. -/
theorem initialEndpoint_norm_congr
    (K K' : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (h : ∀ S, ‖K S‖ = ‖K' S‖)
    (ε : ConditionalRGDegreeParameter) (s κ : {x : ℝ // 0 < x}) :
    conditionalRGInfraredEndpointNorm ε s κ (initialEndpoint_fermiKernel K p) =
      conditionalRGInfraredEndpointNorm ε s κ (initialEndpoint_fermiKernel K' p) := by
  simp only [conditionalRGInfraredEndpointNorm, initialEndpoint_fermiKernel_norm, h]

end TiltedIsing.Impl.RG

/-!
## Statements — internal endpoint conversion helpers

These are internal ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. None is the source-facing endpoint-verification node.
All coefficient expressions in these statements retain their actual
first-step definitions; no arbitrary activity replaces a coefficient.
The statements below are verbatim, with the ambient instance
`[LinearOrder FieldOccurrence]` where it occurs in the declaration.

### initialEndpoint_rootedSpatialSum_le

```lean
theorem initialEndpoint_rootedSpatialSum_le
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (k : ℕ) (root : ℤ × ℤ) (s κ η : ℝ)
    (a c : {x : ℝ // 0 < x}) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hκ : 0 ≤ κ) (hη : 0 < η) (hmargin : 2 * κ * Real.sqrt s + η ≤ a.val) :
    (∑' α : Fin (k + 1) → Fin 4, ∑' x : Fin (k + 1) → ℤ × ℤ,
      if x 0 = root then ENNReal.ofReal
        (‖initialEndpoint_fermiKernel K p (k + 1) α x‖ *
          ((1 + s * conditionalRGTupleDiameter x) ^ 2 *
            Real.exp (2 * κ * conditionalRGPositionTreeLength s x))) else 0) ≤
      ENNReal.ofReal ((1 + 4 / η ^ 2 + 24 / η ^ 4) / c.val ^ (k + 1)) *
        (2 : ℝ≥0∞) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ≥0∞) *
          (4 * anchoredKernelNorm K a c)
```

### initialEndpoint_aggregateNorm_le

```lean
theorem initialEndpoint_aggregateNorm_le
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (ε : ConditionalRGDegreeParameter) (s κ : {x : ℝ // 0 < x})
    (η : ℝ) (a c : {x : ℝ // 0 < x}) (hs₁ : s.val ≤ 1)
    (hη : 0 < η) (hmargin : 2 * κ.val * Real.sqrt s.val + η ≤ a.val) :
    conditionalRGInfraredEndpointNorm ε s κ (initialEndpoint_fermiKernel K p) ≤
      initialEndpoint_aggregateCost ε s.val η c.val * anchoredKernelNorm K a c
```

### initialEndpoint_factorialRatio_le

```lean
theorem initialEndpoint_factorialRatio_le (n : ℕ) :
    (Nat.factorial n : ℝ) / (Nat.factorial (n - 1) : ℝ) ≤ n + 1
```

### initialEndpoint_aggregateCost_le

```lean
theorem initialEndpoint_aggregateCost_le
    (ε : ConditionalRGDegreeParameter) (s η c : ℝ)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hη : 0 < η) (hc : 0 < c)
    (hreserve : 4 / ε.val ≤ c) :
    initialEndpoint_aggregateCost ε s η c ≤
      ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s ^ 2)⁻¹)
```

### initialEndpoint_norm_le

```lean
theorem initialEndpoint_norm_le
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (ε : ConditionalRGDegreeParameter) (s κ : {x : ℝ // 0 < x})
    (η : ℝ) (a c : {x : ℝ // 0 < x}) (hs₁ : s.val ≤ 1)
    (hη : 0 < η) (hmargin : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hreserve : 4 / ε.val ≤ c.val) :
    conditionalRGInfraredEndpointNorm ε s κ (initialEndpoint_fermiKernel K p) ≤
      ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹) *
        anchoredKernelNorm K a c
```

### initialEndpoint_norm_congr

```lean
theorem initialEndpoint_norm_congr
    (K K' : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (h : ∀ S, ‖K S‖ = ‖K' S‖)
    (ε : ConditionalRGDegreeParameter) (s κ : {x : ℝ // 0 < x}) :
    conditionalRGInfraredEndpointNorm ε s κ (initialEndpoint_fermiKernel K p) =
      conditionalRGInfraredEndpointNorm ε s κ (initialEndpoint_fermiKernel K' p)
```

Clause correspondence:

- Ordered expansion: `initialEndpoint_fermiKernel` keeps the
  alternating support coefficient and the full unit Fermi phase.
- First-step identification: `firstSourceCombinedSeriesTerm`,
  `firstBulkFiniteWindowEffectiveKernel` and `firstSourceEffectiveKernel`
  are the actual coefficients, rather than independent witnesses.
- Root and flavor sums: the rooted spatial estimate retains
  every label, root supremum, and positive spatial weight.
- Factorials: `Nat.factorial` is the exact presentation multiplicity;
  `initialEndpoint_factorialRatio_le` pays its remaining linear factor.
- Fixed degree reserve, the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]: `4 / ε.val ≤ c.val` is an internal
  conversion condition, supplied by choosing the degree weight first.
- Spatial reserve, the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]: `hmargin`, `hη` and `hs₁` express the
  strictly unused exponential rate; `initialEndpoint_spatialChoices`
  supplies positive numerical choices, before β.
- Small initial endpoint norm: `initialEndpoint_norm_le` has explicit
  factor `16 * (1 + 4 / η^2 + 24 / η^4) / s^2`, independent of degree,
  range and temperature; the first-step helpers instantiate its K.
- Quantifier order: u,d,b,L,T,a,R,C,c₁ and any spatial choices all occur
  before `∀ᶠ β`; bounds are uniform in ξ,Q,twist and output enumeration.
- Vanishing budget: `initialEndpoint_budget_tendsto_zero` is the real
  limit of the explicit converted budget as β tends to positive infinity.
- Repeated/coincident marks, Theorem 5.17 [`thm:conditional-renormalized-trees`]: `FirstBulkSourceMultiIndex`
  retains multiplicities and its original Taylor convention. The
  geometric support is `firstBulkSourceMarkedSupport`; no distinctness
  premise is imposed on the marks or their locations.
- Source moments: `initialEndpoint_sourceMomentNorm` uses the actual
  marked-support tree length and keeps a strictly positive exponent.
  `initialEndpoint_sourceMarkedMoments_of_externalInputs` instantiates
  this bound on the actual first-step Taylor kernel.
- One first-step witness: `initialEndpoint_jointBounds_of_externalInputs`
  uses the same L,T,D,a,R,C,c₁ for the infinite-support zero-source lift,
  every source radius, every marked multi-index, and every moment order.
- Free source, Theorem 5.17 [`thm:conditional-renormalized-trees`]: `initialEndpoint_freeSource_le` has a fixed
  coefficient multiplying ρ, with no β parameter or decay claim.
- External hypotheses: helpers ending `_of_externalInputs`
  use only the inputs explicitly listed in their statements;
  the joint helper uses the honeycomb-parity, weighted-bulk and free-liquid inputs. No GMT estimate is a premise.
- Remaining physical-class construction and localization are separate
  internal obligations. These statements do not assert their completion.
-/
