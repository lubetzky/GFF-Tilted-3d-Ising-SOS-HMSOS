-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic

/-!
# Complex perturbations of a propagator Gram representation

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`].
The inner product in Mathlib is linear in its second argument. Thus
the second perturbed column below contains `θ`, where the opposite inner-product convention prints its conjugate.
-/

public section
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The direct-sum row for a perturbation with relative size `d`. -/
@[expose] noncomputable def jetPropagatorMarkRow
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ℝ) (a : H) (δa : E) : WithLp 2 (H × E) :=
  WithLp.toLp 2 (a, ((Real.sqrt d : ℂ)⁻¹) • δa)

/-- The direct-sum column, with holomorphic dependence on `θ`. -/
@[expose] noncomputable def jetPropagatorMarkColumn
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ℝ) (θ : ℂ) (b : H) (δb : E) : WithLp 2 (H × E) :=
  WithLp.toLp 2 (b, (θ * (Real.sqrt d : ℂ)) • δb)

/-- `hd` is positive relative perturbation size; all
four vectors are the original and difference Gram vectors. The exact
conclusion represents `g + θ δg`, with no restriction on `θ`. -/
theorem jetPropagatorMark_inner
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : ℝ) (hd : 0 < d) (θ : ℂ) (a b : H) (δa δb : E) :
    ⟪jetPropagatorMarkRow d a δa, jetPropagatorMarkColumn d θ b δb⟫_ℂ =
      ⟪a, b⟫_ℂ + θ * ⟪δa, δb⟫_ℂ := by
  have hs : (Real.sqrt d : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
  simp [jetPropagatorMarkRow, jetPropagatorMarkColumn,
    WithLp.prod_inner_apply, inner_smul_left, inner_smul_right, hs,
    mul_left_comm, mul_comm]

/-- The original squared row norm is at most `R`;
the difference squared row norm is at most `d * R`. The direct sum
has squared norm at most `2 * R` (use `R = cΓ * s`). -/
theorem jetPropagatorMark_row_norm_sq
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d R : ℝ) (hd : 0 < d) (a : H) (δa : E)
    (ha : ‖a‖ ^ 2 ≤ R) (hδa : ‖δa‖ ^ 2 ≤ d * R) :
    ‖jetPropagatorMarkRow d a δa‖ ^ 2 ≤ 2 * R := by
  have hs := Real.sq_sqrt hd.le
  have hsp := Real.sqrt_pos.mpr hd
  rw [jetPropagatorMarkRow, WithLp.prod_norm_sq_eq_of_L2]
  change ‖a‖ ^ 2 + ‖(Real.sqrt d : ℂ)⁻¹ • δa‖ ^ 2 ≤ 2 * R
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hsp, mul_pow, inv_pow, hs]
  have hscaled : d⁻¹ * ‖δa‖ ^ 2 ≤ R := by
    calc
      _ ≤ d⁻¹ * (d * R) := mul_le_mul_of_nonneg_left hδa (inv_nonneg.mpr hd.le)
      _ = R := by field_simp
  linarith

/-- The same two squared column bounds, and the closed
disc condition `‖θ‖ ≤ 1/d`, give the identical doubled Gram constant. -/
theorem jetPropagatorMark_column_norm_sq
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d R : ℝ) (hd : 0 < d) (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹)
    (b : H) (δb : E) (hb : ‖b‖ ^ 2 ≤ R) (hδb : ‖δb‖ ^ 2 ≤ d * R) :
    ‖jetPropagatorMarkColumn d θ b δb‖ ^ 2 ≤ 2 * R := by
  have hsp := Real.sqrt_pos.mpr hd
  have hnorm : ‖θ * (Real.sqrt d : ℂ)‖ ≤ (Real.sqrt d)⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsp]
    calc
      _ ≤ d⁻¹ * Real.sqrt d := mul_le_mul_of_nonneg_right hθ hsp.le
      _ = (Real.sqrt d)⁻¹ := by
        apply mul_right_cancel₀ hsp.ne'
        rw [inv_mul_cancel₀ hsp.ne', mul_assoc, Real.mul_self_sqrt hd.le,
          inv_mul_cancel₀ hd.ne']
  have hδ : ‖(θ * (Real.sqrt d : ℂ)) • δb‖ ^ 2 ≤ R := by
    rw [norm_smul]
    calc
      _ ≤ ((Real.sqrt d)⁻¹ * ‖δb‖) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)) 2
      _ = d⁻¹ * ‖δb‖ ^ 2 := by rw [mul_pow, inv_pow, Real.sq_sqrt hd.le]
      _ ≤ d⁻¹ * (d * R) := mul_le_mul_of_nonneg_left hδb (inv_nonneg.mpr hd.le)
      _ = R := by field_simp
  rw [jetPropagatorMarkColumn, WithLp.prod_norm_sq_eq_of_L2]
  change ‖b‖ ^ 2 + ‖(θ * (Real.sqrt d : ℂ)) • δb‖ ^ 2 ≤ 2 * R
  linarith

/-- Squaring a differentiated Gram row bound retains its exact scale power. -/
theorem jetPropagatorMark_square_bound
    {F : Type*} [NormedAddCommGroup F] (v : F) (Q t : ℝ)
    (hQ : 0 ≤ Q) (hv : ‖v‖ ≤ Real.sqrt Q * t) : ‖v‖ ^ 2 ≤ Q * t ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg v) hv 2
  simpa only [mul_pow, Real.sq_sqrt hQ] using h

/-- Differentiated (G2) norms are `√R * t` and
`√(dR) * t`, where `t` is the jet scale power. Both new vectors have
norm at most `√(2R) * t` throughout the closed perturbation disc. -/
theorem jetPropagatorMark_norms
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d R t : ℝ) (hd : 0 < d) (hR : 0 ≤ R) (ht : 0 ≤ t)
    (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹) (a b : H) (δa δb : E)
    (ha : ‖a‖ ≤ Real.sqrt R * t) (hb : ‖b‖ ≤ Real.sqrt R * t)
    (hδa : ‖δa‖ ≤ Real.sqrt (d * R) * t)
    (hδb : ‖δb‖ ≤ Real.sqrt (d * R) * t) :
    ‖jetPropagatorMarkRow d a δa‖ ≤ Real.sqrt (2 * R) * t ∧
      ‖jetPropagatorMarkColumn d θ b δb‖ ≤ Real.sqrt (2 * R) * t := by
  have hrow := jetPropagatorMark_row_norm_sq d (R * t ^ 2) hd a δa
    (jetPropagatorMark_square_bound a R t hR ha) (by
      simpa only [mul_assoc] using
        jetPropagatorMark_square_bound δa (d * R) t (mul_nonneg hd.le hR) hδa)
  have hcol := jetPropagatorMark_column_norm_sq d (R * t ^ 2) hd θ hθ b δb
    (jetPropagatorMark_square_bound b R t hR hb) (by
      simpa only [mul_assoc] using
        jetPropagatorMark_square_bound δb (d * R) t (mul_nonneg hd.le hR) hδb)
  have hout : 0 ≤ Real.sqrt (2 * R) * t := mul_nonneg (Real.sqrt_nonneg _) ht
  have he : (Real.sqrt (2 * R) * t) ^ 2 = 2 * (R * t ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * R)]
    ring
  exact ⟨(sq_le_sq₀ (norm_nonneg _) hout).mp (hrow.trans_eq he.symm),
    (sq_le_sq₀ (norm_nonneg _) hout).mp (hcol.trans_eq he.symm)⟩

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_inner`

```lean
theorem jetPropagatorMark_inner
 {H E: Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [NormedAddCommGroup E] [InnerProductSpace ℂ E]
 (d: ℝ) (hd: 0 < d) (θ : ℂ) (a b: H) (δa δb: E):
 ⟪jetPropagatorMarkRow d a δa, jetPropagatorMarkColumn d θ b δb⟫_ℂ =
 ⟪a, b⟫_ℂ + θ * ⟪δa, δb⟫_ℂ
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the proposition after the final binder colon.
clause and hypothesis roles: the declaration docstring immediately above the theorem.
Scope: internal proof ingredient; no source-node completion is asserted.

### `jetPropagatorMark_row_norm_sq`

```lean
theorem jetPropagatorMark_row_norm_sq
 {H E: Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [NormedAddCommGroup E] [InnerProductSpace ℂ E]
 (d R: ℝ) (hd: 0 < d) (a: H) (δa: E)
 (ha: ‖a‖ ^ 2 ≤ R) (hδa: ‖δa‖ ^ 2 ≤ d * R):
 ‖jetPropagatorMarkRow d a δa‖ ^ 2 ≤ 2 * R
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the proposition after the final binder colon.
clause and hypothesis roles: the declaration docstring immediately above the theorem.
Scope: internal proof ingredient; no source-node completion is asserted.

### `jetPropagatorMark_column_norm_sq`

```lean
theorem jetPropagatorMark_column_norm_sq
 {H E: Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [NormedAddCommGroup E] [InnerProductSpace ℂ E]
 (d R: ℝ) (hd: 0 < d) (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹)
 (b: H) (δb: E) (hb: ‖b‖ ^ 2 ≤ R) (hδb: ‖δb‖ ^ 2 ≤ d * R):
 ‖jetPropagatorMarkColumn d θ b δb‖ ^ 2 ≤ 2 * R
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the proposition after the final binder colon.
clause and hypothesis roles: the declaration docstring immediately above the theorem.
Scope: internal proof ingredient; no source-node completion is asserted.

### `jetPropagatorMark_square_bound`

```lean
theorem jetPropagatorMark_square_bound
 {F: Type*} [NormedAddCommGroup F] (v: F) (Q t: ℝ)
 (hQ: 0 ≤ Q) (hv: ‖v‖ ≤ Real.sqrt Q * t): ‖v‖ ^ 2 ≤ Q * t ^ 2
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the proposition after the final binder colon.
clause and hypothesis roles: the declaration docstring immediately above the theorem.
Scope: internal proof ingredient; no source-node completion is asserted.

### `jetPropagatorMark_norms`

```lean
theorem jetPropagatorMark_norms
 {H E: Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [NormedAddCommGroup E] [InnerProductSpace ℂ E]
 (d R t: ℝ) (hd: 0 < d) (hR: 0 ≤ R) (ht: 0 ≤ t)
 (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹) (a b: H) (δa δb: E)
 (ha: ‖a‖ ≤ Real.sqrt R * t) (hb: ‖b‖ ≤ Real.sqrt R * t)
 (hδa: ‖δa‖ ≤ Real.sqrt (d * R) * t)
 (hδb: ‖δb‖ ≤ Real.sqrt (d * R) * t):
 ‖jetPropagatorMarkRow d a δa‖ ≤ Real.sqrt (2 * R) * t ∧
 ‖jetPropagatorMarkColumn d θ b δb‖ ≤ Real.sqrt (2 * R) * t
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the proposition after the final binder colon.
clause and hypothesis roles: the declaration docstring immediately above the theorem.
Scope: internal proof ingredient; no source-node completion is asserted.
-/
