-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsFlowOutputs

import Mathlib.Tactic

/-!
# The endpoint norm under the initial scale shift

§5.4.1 [`sec:infrared-scales`] identifies its scales with those of GMT20 up to an initial scale
shift. In Lean the critical flow integrates in the
half chart `criticalHalfCutoff outer`, whose endpoint scale is
`outer.shell.dStar / 2`, while the first-integration discharge states the
endpoint norm `E(V₀)` at `outer.shell.dStar`. The estimate below, internal to the Lean proof,
bridges the two charts.

The endpoint norm depends on its scale `s₀` through three factors: the
prefactor `s₀^(n/2−2)`, the moment `(1 + s₀ diam x)²`, and the tree weight
`exp(2κ ℓ_{s₀}(x))`, where `ℓ_{μ² s₀} = μ ℓ_{s₀}`. Hence

* lowering the scale costs at most the ratio of scales, because
 `n/2 − 2 ≥ −1` for the admissible orders `n ≥ 2`
 (`conditionalRGInfraredEndpointNorm_le_of_scale_le`); in particular
 `E_{s/2} ≤ 2 E_s` (`conditionalRGInfraredEndpointNorm_halfCutoff_le`);
* raising the scale by `μ²` costs nothing once `ε` is divided by `μ` and `κ`
 is multiplied by `μ` (`conditionalRGInfraredEndpointNorm_le_of_rescale`,
 `conditionalRGInfraredEndpointNorm_le_halfCutoff`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal Pointwise

/-! ## The scale dependence of the tree length and the diameter -/

/-- Each tree cost scales as the square root of the scale. -/
theorem conditionalRGPositionTreeCost_mul_sq {n : ℕ} (μ s : ℝ) (hμ : 0 ≤ μ)
    (x : Fin n → ℤ × ℤ) (T : SimpleGraph (Fin n)) :
    conditionalRGPositionTreeCost (μ ^ 2 * s) x T =
      μ * conditionalRGPositionTreeCost s x T := by
  unfold conditionalRGPositionTreeCost conditionalRGScaledEdgeLength
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [mul_assoc, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ]
  · simp

/-- The minimum spanning-tree length `ℓ_{s₀}` of  scales as
`√s₀`: `ℓ_{μ² s}(x) = μ ℓ_s(x)`. -/
theorem conditionalRGPositionTreeLength_mul_sq {n : ℕ} (μ s : ℝ) (hμ : 0 ≤ μ)
    (x : Fin n → ℤ × ℤ) :
    conditionalRGPositionTreeLength (μ ^ 2 * s) x =
      μ * conditionalRGPositionTreeLength s x := by
  unfold conditionalRGPositionTreeLength
  have hset : {r : ℝ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧
        r = conditionalRGPositionTreeCost (μ ^ 2 * s) x T} =
      μ • {r : ℝ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧
        r = conditionalRGPositionTreeCost s x T} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨T, hT, rfl⟩
      exact ⟨_, ⟨T, hT, rfl⟩, (conditionalRGPositionTreeCost_mul_sq μ s hμ x T).symm⟩
    · rintro ⟨r', ⟨T, hT, rfl⟩, rfl⟩
      exact ⟨T, hT, (conditionalRGPositionTreeCost_mul_sq μ s hμ x T).symm⟩
  rw [hset, Real.sInf_smul_of_nonneg hμ, smul_eq_mul]

/-- The minimum spanning-tree length is nonnegative. -/
theorem conditionalRGPositionTreeLength_nonneg {n : ℕ} (s : ℝ)
    (x : Fin n → ℤ × ℤ) : 0 ≤ conditionalRGPositionTreeLength s x := by
  unfold conditionalRGPositionTreeLength
  refine Real.sInf_nonneg ?_
  rintro r ⟨T, -, rfl⟩
  unfold conditionalRGPositionTreeCost
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- The diameter of a position tuple is nonnegative. -/
theorem conditionalRGTupleDiameter_nonneg {n : ℕ} (x : Fin n → ℤ × ℤ) :
    0 ≤ conditionalRGTupleDiameter x := by
  unfold conditionalRGTupleDiameter
  refine Real.sSup_nonneg ?_
  rintro r ⟨ij, rfl⟩
  exact momentumNorm_nonneg _

/-! ## Termwise comparison -/

/-- Two endpoint norms of the same kernel family compare as their summands:
a bound of each weighted summand (prefactor times weighted kernel value) by
`C` times the other gives the bound of the norms. -/
theorem conditionalRGInfraredEndpointNorm_le_of_termwise
    (ε₁ ε₂ : ConditionalRGDegreeParameter) (s₁ s₂ κ₁ κ₂ : {x : ℝ // 0 < x})
    (W : ConditionalRGOrderedKernelFamily) (C : ℝ≥0∞)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ),
      ENNReal.ofReal (Real.rpow ε₁.val (-(n : ℝ)) *
            Real.rpow s₁.val ((n : ℝ) / 2 - 2) / (Nat.factorial (n - 1) : ℝ)) *
          ENNReal.ofReal (‖W n α x‖ * (1 + s₁.val * conditionalRGTupleDiameter x) ^ 2 *
            Real.exp (2 * κ₁.val * conditionalRGPositionTreeLength s₁.val x)) ≤
        C * (ENNReal.ofReal (Real.rpow ε₂.val (-(n : ℝ)) *
            Real.rpow s₂.val ((n : ℝ) / 2 - 2) / (Nat.factorial (n - 1) : ℝ)) *
          ENNReal.ofReal (‖W n α x‖ * (1 + s₂.val * conditionalRGTupleDiameter x) ^ 2 *
            Real.exp (2 * κ₂.val * conditionalRGPositionTreeLength s₂.val x)))) :
    conditionalRGInfraredEndpointNorm ε₁ s₁ κ₁ W ≤
      C * conditionalRGInfraredEndpointNorm ε₂ s₂ κ₂ W := by
  unfold conditionalRGInfraredEndpointNorm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  split_ifs with hn
  · simp only [ENNReal.mul_iSup, ← ENNReal.tsum_mul_left]
    refine iSup_mono fun root => ENNReal.tsum_le_tsum fun α =>
      ENNReal.tsum_le_tsum fun x => ?_
    split_ifs
    · refine (h n hn.1 α x).trans_eq ?_
      ring
    · simp
  · simp

/-! ## Lowering the scale -/

/-- **Lowering the endpoint scale.** For `s' ≤ s`,
`E_{s'}(W) ≤ (s/s') E_s(W)` at the same `ε, κ`: the
prefactor ratio is `(s'/s)^(n/2−2) ≤ s/s'` since `n ≥ 2`, and the moment and
tree weights increase with the scale. -/
theorem conditionalRGInfraredEndpointNorm_le_of_scale_le
    (ε : ConditionalRGDegreeParameter) (s' s κ : {x : ℝ // 0 < x})
    (hs : s'.val ≤ s.val) (W : ConditionalRGOrderedKernelFamily) :
    conditionalRGInfraredEndpointNorm ε s' κ W ≤
      ENNReal.ofReal (s.val / s'.val) * conditionalRGInfraredEndpointNorm ε s κ W := by
  refine conditionalRGInfraredEndpointNorm_le_of_termwise _ _ _ _ _ _ W _ fun n hn α x => ?_
  have hs'0 := s'.property
  have hs0 := s.property
  have hd := conditionalRGTupleDiameter_nonneg x
  have hfac : (0 : ℝ) < (Nat.factorial (n - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  set d := conditionalRGTupleDiameter x
  set r : ℝ := (n : ℝ) / 2 - 2
  have hr : -1 ≤ r := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [r]; linarith
  -- the prefactor
  set e : ℝ := Real.rpow ε.val (-(n : ℝ))
  have he : 0 ≤ e := Real.rpow_nonneg ε.property.1.le _
  have ht0 : 0 < s'.val / s.val := div_pos hs'0 hs0
  have ht1 : s'.val / s.val ≤ 1 := (div_le_one hs0).2 hs
  have hpow : Real.rpow s'.val r ≤ s.val / s'.val * Real.rpow s.val r := by
    have hsplit : s'.val = s'.val / s.val * s.val := by field_simp
    simp only [Real.rpow_eq_pow]
    rw [hsplit, Real.mul_rpow ht0.le hs0.le, ← hsplit]
    have hle : (s'.val / s.val) ^ r ≤ (s'.val / s.val) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hr
    rw [Real.rpow_neg_one, inv_div] at hle
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hs0.le _)
  have ha' : 0 ≤ e * Real.rpow s'.val r / (Nat.factorial (n - 1) : ℝ) :=
    div_nonneg (mul_nonneg he (Real.rpow_nonneg hs'0.le _)) hfac.le
  have ha : 0 ≤ e * Real.rpow s.val r / (Nat.factorial (n - 1) : ℝ) :=
    div_nonneg (mul_nonneg he (Real.rpow_nonneg hs0.le _)) hfac.le
  have haa : e * Real.rpow s'.val r / (Nat.factorial (n - 1) : ℝ) ≤
      s.val / s'.val * (e * Real.rpow s.val r / (Nat.factorial (n - 1) : ℝ)) := by
    rw [mul_div_assoc', mul_left_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow he) hfac.le
  -- the weighted kernel value
  have hℓ : conditionalRGPositionTreeLength s'.val x ≤
      conditionalRGPositionTreeLength s.val x := by
    have hμ0 : 0 ≤ Real.sqrt (s'.val / s.val) := Real.sqrt_nonneg _
    have hsq : s'.val = Real.sqrt (s'.val / s.val) ^ 2 * s.val := by
      rw [Real.sq_sqrt ht0.le]; field_simp
    rw [hsq, conditionalRGPositionTreeLength_mul_sq _ _ hμ0]
    have hμ1 : Real.sqrt (s'.val / s.val) ≤ 1 := Real.sqrt_le_one.mpr ht1
    have hℓ0 := conditionalRGPositionTreeLength_nonneg s.val x
    nlinarith
  have hb : ‖W n α x‖ * (1 + s'.val * d) ^ 2 *
        Real.exp (2 * κ.val * conditionalRGPositionTreeLength s'.val x) ≤
      ‖W n α x‖ * (1 + s.val * d) ^ 2 *
        Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val x) := by
    have h1 : (1 + s'.val * d) ^ 2 ≤ (1 + s.val * d) ^ 2 := by
      have : 0 ≤ 1 + s'.val * d := by positivity
      exact pow_le_pow_left₀ this (by nlinarith) 2
    have h2 : Real.exp (2 * κ.val * conditionalRGPositionTreeLength s'.val x) ≤
        Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hℓ (by linarith [κ.property]))
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
      (Real.exp_pos _).le (by positivity)
  have hb0 : 0 ≤ ‖W n α x‖ * (1 + s.val * d) ^ 2 *
      Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val x) := by positivity
  have hq : 0 ≤ s.val / s'.val := (div_pos hs0 hs'0).le
  rw [← ENNReal.ofReal_mul ha', ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ s.val / s'.val * (e * Real.rpow s.val r / (Nat.factorial (n - 1) : ℝ)) *
        (‖W n α x‖ * (1 + s.val * d) ^ 2 *
          Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val x)) :=
        mul_le_mul haa hb (by positivity) (mul_nonneg hq ha)
    _ = _ := by ring

/-! ## Raising the scale -/

/-- **Raising the endpoint scale by `μ²`.** If `S = μ² s`, `ε = μ ε'` and
`κ' = μ κ` with `μ ≥ 1`, then `E_S(ε, κ; W) ≤ E_s(ε', κ'; W)`: the prefactors satisfy `ε^(−n) S^(n/2−2) = μ^(−4) ε'^(−n)
s^(n/2−2)`, the moment weight gains at most `μ⁴`, and the tree weight is
exact because `ℓ_{μ² s} = μ ℓ_s`. -/
theorem conditionalRGInfraredEndpointNorm_le_of_rescale
    (ε ε' : ConditionalRGDegreeParameter) (S s κ κ' : {x : ℝ // 0 < x})
    (μ : ℝ) (hμ : 1 ≤ μ) (hS : S.val = μ ^ 2 * s.val) (hε : ε.val = μ * ε'.val)
    (hκ : κ'.val = μ * κ.val) (W : ConditionalRGOrderedKernelFamily) :
    conditionalRGInfraredEndpointNorm ε S κ W ≤
      conditionalRGInfraredEndpointNorm ε' s κ' W := by
  rw [← one_mul (conditionalRGInfraredEndpointNorm ε' s κ' W)]
  refine conditionalRGInfraredEndpointNorm_le_of_termwise _ _ _ _ _ _ W _ fun n hn α x => ?_
  rw [one_mul]
  have hμ0 : 0 < μ := lt_of_lt_of_le one_pos hμ
  have hs0 := s.property
  have hε'0 := ε'.property.1
  have hd := conditionalRGTupleDiameter_nonneg x
  have hfac : (0 : ℝ) < (Nat.factorial (n - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  set d := conditionalRGTupleDiameter x
  set r : ℝ := (n : ℝ) / 2 - 2
  rw [hS, hε, hκ, conditionalRGPositionTreeLength_mul_sq _ _ hμ0.le]
  -- the prefactor identity
  have hμpow : Real.rpow μ (-(n : ℝ)) * Real.rpow (μ ^ 2) r * μ ^ 4 = 1 := by
    simp only [Real.rpow_eq_pow]
    have h2 : (μ ^ 2 : ℝ) = μ ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast]; norm_num
    have h4 : (μ ^ 4 : ℝ) = μ ^ (4 : ℝ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [h2, h4, ← Real.rpow_mul hμ0.le, ← Real.rpow_add hμ0, ← Real.rpow_add hμ0]
    have : -(n : ℝ) + 2 * r + 4 = 0 := by simp only [r]; ring
    rw [this, Real.rpow_zero]
  set a' : ℝ := Real.rpow ε'.val (-(n : ℝ)) * Real.rpow s.val r /
    (Nat.factorial (n - 1) : ℝ)
  have hpre : Real.rpow (μ * ε'.val) (-(n : ℝ)) * Real.rpow (μ ^ 2 * s.val) r /
      (Nat.factorial (n - 1) : ℝ) * μ ^ 4 = a' := by
    simp only [a']
    have e1 : Real.rpow (μ * ε'.val) (-(n : ℝ)) =
        Real.rpow μ (-(n : ℝ)) * Real.rpow ε'.val (-(n : ℝ)) := by
      simp only [Real.rpow_eq_pow]; exact Real.mul_rpow hμ0.le hε'0.le
    have e2 : Real.rpow (μ ^ 2 * s.val) r = Real.rpow (μ ^ 2) r * Real.rpow s.val r := by
      simp only [Real.rpow_eq_pow]; exact Real.mul_rpow (sq_nonneg μ) hs0.le
    rw [e1, e2]
    calc _ = (Real.rpow μ (-(n : ℝ)) * Real.rpow (μ ^ 2) r * μ ^ 4) *
          (Real.rpow ε'.val (-(n : ℝ)) * Real.rpow s.val r / (Nat.factorial (n - 1) : ℝ)) := by
          ring
      _ = _ := by rw [hμpow, one_mul]
  have ha0 : 0 ≤ Real.rpow (μ * ε'.val) (-(n : ℝ)) * Real.rpow (μ ^ 2 * s.val) r /
      (Nat.factorial (n - 1) : ℝ) := by
    simp only [Real.rpow_eq_pow]; positivity
  have ha'0 : 0 ≤ a' := by simp only [a', Real.rpow_eq_pow]; positivity
  -- the weighted kernel value
  have hmom : (1 + μ ^ 2 * s.val * d) ^ 2 ≤ μ ^ 4 * (1 + s.val * d) ^ 2 := by
    have hμ2 : 1 ≤ μ ^ 2 := one_le_pow₀ hμ
    have h1 : 1 + μ ^ 2 * s.val * d ≤ μ ^ 2 * (1 + s.val * d) := by nlinarith
    calc (1 + μ ^ 2 * s.val * d) ^ 2 ≤ (μ ^ 2 * (1 + s.val * d)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = _ := by ring
  have hexp : Real.exp (2 * κ.val * (μ * conditionalRGPositionTreeLength s.val x)) =
      Real.exp (2 * (μ * κ.val) * conditionalRGPositionTreeLength s.val x) := by
    congr 1; ring
  rw [hexp, ← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_mul ha'0]
  refine ENNReal.ofReal_le_ofReal ?_
  set b' : ℝ := ‖W n α x‖ * (1 + s.val * d) ^ 2 *
    Real.exp (2 * (μ * κ.val) * conditionalRGPositionTreeLength s.val x)
  have hb : ‖W n α x‖ * (1 + μ ^ 2 * s.val * d) ^ 2 *
      Real.exp (2 * (μ * κ.val) * conditionalRGPositionTreeLength s.val x) ≤ μ ^ 4 * b' := by
    simp only [b']
    have := mul_le_mul_of_nonneg_left hmom (norm_nonneg (W n α x))
    have hE := (Real.exp_pos (2 * (μ * κ.val) * conditionalRGPositionTreeLength s.val x)).le
    nlinarith [mul_le_mul_of_nonneg_right this hE]
  calc _ ≤ Real.rpow (μ * ε'.val) (-(n : ℝ)) * Real.rpow (μ ^ 2 * s.val) r /
          (Nat.factorial (n - 1) : ℝ) * (μ ^ 4 * b') :=
        mul_le_mul_of_nonneg_left hb ha0
    _ = a' * b' := by rw [← hpre]; ring

/-! ## The half chart of the critical flow -/

/-- **Endpoint norm, outer chart → half chart** (§5.4.1 [`sec:infrared-scales`]). The
endpoint norm at the scale of `criticalHalfCutoff outer`, in which the
critical flow integrates, is at most twice the endpoint norm at the outer
scale, at the same `ε` and `κ`. -/
theorem conditionalRGInfraredEndpointNorm_halfCutoff_le
    (outer : AdaptedInfraredCutoffData) (ε : ConditionalRGDegreeParameter)
    (κ : {x : ℝ // 0 < x}) (W : ConditionalRGOrderedKernelFamily) :
    conditionalRGInfraredEndpointNorm ε (criticalHalfCutoff outer).shell.dStar κ W ≤
      2 * conditionalRGInfraredEndpointNorm ε outer.shell.dStar κ W := by
  have hhalf : (criticalHalfCutoff outer).shell.dStar.val = outer.shell.dStar.val / 2 := rfl
  have hle : (criticalHalfCutoff outer).shell.dStar.val ≤ outer.shell.dStar.val := by
    rw [hhalf]; linarith [outer.shell.dStar.property]
  have h := conditionalRGInfraredEndpointNorm_le_of_scale_le ε _ _ κ hle W
  have hratio : outer.shell.dStar.val / (criticalHalfCutoff outer).shell.dStar.val = 2 := by
    rw [hhalf]; field_simp [outer.shell.dStar.property.ne']
  rwa [hratio, ENNReal.ofReal_ofNat] at h

/-- **Endpoint norm, half chart → outer chart** (§5.4.1 [`sec:infrared-scales`]). The
endpoint norm at the outer scale is bounded by the endpoint norm at the half
scale after `ε ↦ ε/√2` and `κ ↦ √2 κ`. -/
theorem conditionalRGInfraredEndpointNorm_le_halfCutoff
    (outer : AdaptedInfraredCutoffData) (ε ε' : ConditionalRGDegreeParameter)
    (κ κ' : {x : ℝ // 0 < x}) (hε : ε.val = Real.sqrt 2 * ε'.val)
    (hκ : κ'.val = Real.sqrt 2 * κ.val) (W : ConditionalRGOrderedKernelFamily) :
    conditionalRGInfraredEndpointNorm ε outer.shell.dStar κ W ≤
      conditionalRGInfraredEndpointNorm ε' (criticalHalfCutoff outer).shell.dStar κ' W := by
  refine conditionalRGInfraredEndpointNorm_le_of_rescale ε ε' _ _ κ κ' (Real.sqrt 2)
    ?_ ?_ hε hκ W
  · exact Real.one_le_sqrt.mpr one_le_two
  · change outer.shell.dStar.val = Real.sqrt 2 ^ 2 * (outer.shell.dStar.val / 2)
    rw [Real.sq_sqrt zero_le_two]; ring

/-- The first-integration discharge in the outer chart gives the endpoint
hypothesis of `CriticalFlowFixedDispersionStatement`, which is stated in the
half chart, with the budget `2δ`. -/
theorem firstIntegrationHypothesisDischarge_halfCutoffEndpoint
    [LinearOrder FieldOccurrence]
    (outer : AdaptedInfraredCutoffData) (κ c₁ cΓ : {x : ℝ // 0 < x})
    (εtree : ConditionalRGDegreeParameter) (εcrit δ ρ : ℝ)
    (j : ℕ) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (W : ConditionalRGOrderedKernelFamily)
    (Kbulk : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (Hcrit : SourceCriticalHistory)
    (h : FirstIntegrationHypothesisDischargeStatement outer κ c₁ cΓ εtree εcrit δ ρ j g H W
      Kbulk p Hcrit) :
    conditionalRGInfraredEndpointNorm εtree (criticalHalfCutoff outer).shell.dStar κ W ≤
      ENNReal.ofReal (2 * δ) := by
  have hδ : 0 ≤ δ := h.2.2.2.2.1
  calc _ ≤ 2 * conditionalRGInfraredEndpointNorm εtree outer.shell.dStar κ W :=
        conditionalRGInfraredEndpointNorm_halfCutoff_le outer εtree κ W
    _ ≤ 2 * ENNReal.ofReal δ := by gcongr; exact h.2.2.2.2.2.2.2.1
    _ = ENNReal.ofReal (2 * δ) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

end TiltedIsing.Impl.RG

/-!
## `conditionalRGInfraredEndpointNorm_halfCutoff_le`

```lean
theorem conditionalRGInfraredEndpointNorm_halfCutoff_le
 (outer: AdaptedInfraredCutoffData) (ε : ConditionalRGDegreeParameter)
 (κ : {x: ℝ // 0 < x}) (W: ConditionalRGOrderedKernelFamily):
 conditionalRGInfraredEndpointNorm ε (criticalHalfCutoff outer).shell.dStar κ W ≤
 2 * conditionalRGInfraredEndpointNorm ε outer.shell.dStar κ W
```

* Source: an internal estimate of the Lean proof, for the endpoint norm `E(V₀)`; it bridges the outer
 and half charts (§5.4.1 [`sec:infrared-scales`] matches its scales with those of GMT20 up to an initial
 scale shift).
* Use: the discharge (outer chart, `δ`) gives the endpoint hypothesis of
 `CriticalFlowFixedDispersionStatement` (half chart) with budget `2δ`
 (`firstIntegrationHypothesisDischarge_halfCutoffEndpoint`).
* The factor 2 is sharp for the `n = 2` term (`(1/2)^{n/2−2} = 2`).

## `conditionalRGInfraredEndpointNorm_le_halfCutoff`

```lean
theorem conditionalRGInfraredEndpointNorm_le_halfCutoff
 (outer: AdaptedInfraredCutoffData) (ε ε' : ConditionalRGDegreeParameter)
 (κ κ' : {x: ℝ // 0 < x}) (hε : ε.val = Real.sqrt 2 * ε'.val)
 (hκ : κ'.val = Real.sqrt 2 * κ.val) (W: ConditionalRGOrderedKernelFamily):
 conditionalRGInfraredEndpointNorm ε outer.shell.dStar κ W ≤
 conditionalRGInfraredEndpointNorm ε' (criticalHalfCutoff outer).shell.dStar κ' W
```

* The reverse transport costs a change of the degree parameter and of the tree
 exponent; at fixed `ε, κ` no bound of the outer norm by the half norm with a
 constant independent of `n` can hold, because the prefactor ratio is
 `2^{n/2−2}`.
-/
