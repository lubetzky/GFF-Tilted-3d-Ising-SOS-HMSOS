-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreePositiveFamily
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-!
# Equality before absorbing the mixed term
 Marked masses must be estimated before
using `2(l+i)^2 ≤ 4l^2+4i^2`: differentiation does not preserve this
inequality. The recursion here retains that mixed term. The previously
constructed scalar recursion remains a valid upper bound on its values.
These are numerical ingredients, not assertions about a marked tree sum.
-/

public section
namespace TiltedIsing.Impl.RG

/-- Equality in the datum-summed step, before absorbing the mixed term.
A is the initial mass and L is the local mass at each scale. -/
@[expose] noncomputable def jetKernelTreeUnabsorbedMajorant
    (a b L A : ℝ) : ℕ → ℝ
  | 0 => A
  | h + 1 => a * jetKernelTreeUnabsorbedMajorant a b L A h +
      2 * b * (L + jetKernelTreeUnabsorbedMajorant a b L A h) ^ 2

/-- The tangent in the initial mass; this is the exact formal marked
recursion, with the unmarked input mass evaluated before each step. -/
@[expose] noncomputable def jetKernelTreeInitialTangent
    (a b L A : ℝ) : ℕ → ℝ
  | 0 => 1
  | h + 1 => (a + 4 * b * (L + jetKernelTreeUnabsorbedMajorant a b L A h)) *
      jetKernelTreeInitialTangent a b L A h

/-- The formal tangent is the actual derivative of the scalar recursion. -/
theorem jetKernelTreeUnabsorbedMajorant_hasDerivAt
    (a b L A : ℝ) (h : ℕ) :
    HasDerivAt (fun x => jetKernelTreeUnabsorbedMajorant a b L x h)
      (jetKernelTreeInitialTangent a b L A h) A := by
  induction h with
  | zero => exact hasDerivAt_id A
  | succ h ih =>
    have hd := (ih.const_mul a).add
      ((((hasDerivAt_const A L).add ih).pow 2).const_mul (2 * b))
    convert hd using 1 <;> (try funext x) <;>
      simp only [jetKernelTreeUnabsorbedMajorant, jetKernelTreeInitialTangent,
        Pi.add_apply, Pi.mul_apply, Pi.pow_apply, id_eq] <;> ring

/-- Nonnegative primitive constants and input masses give nonnegative
unmarked and marked scalar masses. -/
theorem jetKernelTreeUnabsorbedMajorant_nonneg
    (a b L A : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) :
    ∀ h, 0 ≤ jetKernelTreeUnabsorbedMajorant a b L A h := by
  intro h
  induction h with
  | zero => exact hA
  | succ h ih =>
    change 0 ≤ a * jetKernelTreeUnabsorbedMajorant a b L A h + _
    positivity

/-- A uniform bound on each tangent step gives constant-one decay. -/
theorem jetKernelTreeInitialTangent_le_pow
    (a b L A q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hq : 0 ≤ q)
    (hstep : ∀ h, a + 4 * b * (L + jetKernelTreeUnabsorbedMajorant a b L A h) ≤ q) :
    ∀ h, 0 ≤ jetKernelTreeInitialTangent a b L A h ∧
      jetKernelTreeInitialTangent a b L A h ≤ q ^ h := by
  intro h
  induction h with
  | zero => simp [jetKernelTreeInitialTangent]
  | succ h ih =>
    have hu := jetKernelTreeUnabsorbedMajorant_nonneg a b L A ha hb hA h
    change 0 ≤ (a + 4 * b * (L + jetKernelTreeUnabsorbedMajorant a b L A h)) *
      jetKernelTreeInitialTangent a b L A h ∧ _
    refine ⟨mul_nonneg (by positivity) ih.1, ?_⟩
    rw [jetKernelTreeInitialTangent, pow_succ']
    exact mul_le_mul (hstep h) ih.2 ih.1 hq

/-- The first pre-absorption derivative strictly exceeds the derivative
of the absorbed upper bound whenever the local mass is positive.
This is the precise reason the old value inequality cannot simply be
differentiated to obtain the initial-leaf inequality. -/
theorem jetKernelTree_absorption_derivative_gap
    (a b L : ℝ) (hb : 0 < b) (hL : 0 < L) :
    deriv (fun x : ℝ => a * x + 2 * b * (L + x) ^ 2) 0 >
      deriv (fun x : ℝ => (a + 4 * b * x) * x + 4 * b * L ^ 2) 0 := by
  have h₁ : HasDerivAt (fun x : ℝ => a * x + 2 * b * (L + x) ^ 2)
      (a + 4 * b * L) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).const_mul a).add
      ((((hasDerivAt_const (0 : ℝ) L).add (hasDerivAt_id 0)).pow 2).const_mul (2 * b))
      using 1 <;> (try funext x) <;> simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, id_eq] <;> ring
  have h₂ : HasDerivAt (fun x : ℝ => (a + 4 * b * x) * x + 4 * b * L ^ 2) a 0 := by
    convert ((((hasDerivAt_id (0 : ℝ)).const_mul (4 * b)).const_add a).mul
      (hasDerivAt_id 0)).add_const (4 * b * L ^ 2) using 1 <;> (try funext x) <;> simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, id_eq] <;> ring
  rw [h₁.deriv, h₂.deriv]
  nlinarith [mul_pos hb hL]

/-- Equality before absorption is dominated by the existing scalar
majorant. Both recursions have the same initial value. -/
theorem jetKernelTreeUnabsorbedMajorant_le_majorant
    (C : JetFlowConstants) (ε δ : ℝ) (hδ : 0 ≤ δ) (h : ℕ) :
    jetKernelTreeUnabsorbedMajorant
      (jetFlowCarryDecay + 4 * C.cR * jetKernelOneStepSelfConstant *
        (Real.sqrt C.cΓ / C.ρ) ^ 2)
      (C.cR * (C.c₁ / C.cΓ)) (C.CLoc * ε) (3 * C.cS * δ) h ≤
      jetKernelTreeScalarMajorant C ε δ h := by
  have hcR : 0 ≤ C.cR := by
    dsimp [JetFlowConstants.cR]
    positivity [C.cS_pos, C.mom₁_pos]
  have hb : 0 ≤ C.cR * (C.c₁ / C.cΓ) :=
    mul_nonneg hcR (div_nonneg C.c₁_pos.le C.cΓ_pos.le)
  have hs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  let a := jetFlowCarryDecay + 4 * C.cR * jetKernelOneStepSelfConstant *
    (Real.sqrt C.cΓ / C.ρ) ^ 2
  let b := C.cR * (C.c₁ / C.cΓ)
  have ha : 0 ≤ a := by
    dsimp [a, jetFlowCarryDecay]
    positivity
  have hA : 0 ≤ 3 * C.cS * δ := by positivity [C.cS_pos]
  induction h with
  | zero => rfl
  | succ h ih =>
    let u := jetKernelTreeUnabsorbedMajorant a b (C.CLoc * ε) (3 * C.cS * δ) h
    let v := jetKernelTreeScalarMajorant C ε δ h
    have hu : 0 ≤ u := jetKernelTreeUnabsorbedMajorant_nonneg a b _ _ ha hb hA h
    have hv : 0 ≤ v := jetKernelTreeScalarMajorant_nonneg C ε δ hδ h
    have hi : u ≤ v := ih
    have hsq : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu hi 2
    have hgap := mul_nonneg hb (sq_nonneg (C.CLoc * ε - u))
    have hlin := mul_le_mul_of_nonneg_left hi ha
    have hquad := mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hb)
    change a * u + 2 * b * (C.CLoc * ε + u) ^ 2 ≤ _
    rw [jetKernelTreeScalarMajorant]
    dsimp only [a, b, u, v] at *
    nlinarith

/-- The constants already chosen in the flow bounds control every step of
its pre-absorption tangent. No new scale-dependent reserve is assumed. -/
theorem jetKernelTreeUnabsorbedMajorant_tangent_step_le
    (C : JetFlowConstants) (ε δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε)
    (hε : ε ≤ C.ε₀) (h : ℕ) :
    let a := jetFlowCarryDecay + 4 * C.cR * jetKernelOneStepSelfConstant *
      (Real.sqrt C.cΓ / C.ρ) ^ 2
    let b := C.cR * (C.c₁ / C.cΓ)
    a + 4 * b * (C.CLoc * ε +
      jetKernelTreeUnabsorbedMajorant a b (C.CLoc * ε) (3 * C.cS * δ) h) ≤ jetFlowDecay := by
  dsimp only
  have hcR : 0 ≤ C.cR := by
    dsimp [JetFlowConstants.cR]
    positivity [C.cS_pos, C.mom₁_pos]
  have hb : 0 ≤ C.cR * (C.c₁ / C.cΓ) :=
    mul_nonneg hcR (div_nonneg C.c₁_pos.le C.cΓ_pos.le)
  have hCLoc : 0 ≤ C.CLoc := by dsimp [JetFlowConstants.CLoc]; positivity
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hq1 : jetFlowDecay < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hC₁ : 0 ≤ C.C₁ := by
    dsimp [JetFlowConstants.C₁]
    exact div_nonneg (by positivity [C.c₁_pos, C.cΓ_pos]) (by linarith)
  have he : 0 ≤ ε := hδ.trans hδε
  have hd : δ ≤ C.ε₀ := hδε.trans hε
  have hfirst : jetFlowDecay ^ h * (3 * C.cS * δ) ≤ 3 * C.cS * δ :=
    mul_le_of_le_one_left (by positivity [C.cS_pos]) (pow_le_one₀ hq hq1.le)
  have hu := (jetKernelTreeUnabsorbedMajorant_le_majorant C ε δ hδ h).trans
    (jetKernelTreeScalarMajorant_bound C ε δ hδ hδε hε h)
  have hεsq := pow_le_pow_left₀ he hε 2
  have hlinear := mul_le_mul_of_nonneg_left hε hCLoc
  have hinit := mul_le_mul_of_nonneg_left hd (by positivity [C.cS_pos] : 0 ≤ 3 * C.cS)
  have hforce := mul_le_mul_of_nonneg_left hεsq
    (mul_nonneg hC₁ (sq_nonneg C.CLoc))
  have hmass : C.CLoc * ε +
      jetKernelTreeUnabsorbedMajorant
        (jetFlowCarryDecay + 4 * C.cR * jetKernelOneStepSelfConstant *
          (Real.sqrt C.cΓ / C.ρ) ^ 2)
        (C.cR * (C.c₁ / C.cΓ)) (C.CLoc * ε) (3 * C.cS * δ) h ≤
      (C.CLoc + 3 * C.cS + C.C₁ * C.CLoc ^ 2 * C.ε₀) * C.ε₀ := by
    nlinarith
  have hn := mul_le_mul_of_nonneg_left hmass
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hb)
  have hself := C.self_reserve
  have hnonlin := C.nonlinear_reserve
  change 4 * C.cR * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2 ≤
    (jetFlowDecay - jetFlowCarryDecay) / 2 at hself
  change 8 * C.cR * (C.c₁ / C.cΓ) *
    (C.CLoc + 3 * C.cS + C.C₁ * C.CLoc ^ 2 * C.ε₀) * C.ε₀ ≤
      (jetFlowDecay - jetFlowCarryDecay) / 2 at hnonlin
  have hgap : jetFlowCarryDecay ≤ jetFlowDecay :=
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : -(15 / 16 : ℝ) < -(7 / 8 : ℝ))).le
  nlinarith

/-- Initial scalar marks decay with the exact constant-one bound. This concerns the positive scalar recursion, independently
of the derivative of the signed flow. -/
theorem jetKernelTreeInitialTangent_decay
    (C : JetFlowConstants) (ε δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε)
    (hε : ε ≤ C.ε₀) (h : ℕ) :
    jetKernelTreeInitialTangent
      (jetFlowCarryDecay + 4 * C.cR * jetKernelOneStepSelfConstant *
        (Real.sqrt C.cΓ / C.ρ) ^ 2)
      (C.cR * (C.c₁ / C.cΓ)) (C.CLoc * ε) (3 * C.cS * δ) h ≤ jetFlowDecay ^ h := by
  have hcR : 0 ≤ C.cR := by
    dsimp [JetFlowConstants.cR]
    positivity [C.cS_pos, C.mom₁_pos]
  have hs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have hCLoc : 0 ≤ C.CLoc := by dsimp [JetFlowConstants.CLoc]; positivity
  exact (jetKernelTreeInitialTangent_le_pow _ _ _ _ _
    (add_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity))
    (mul_nonneg hcR (div_nonneg C.c₁_pos.le C.cΓ_pos.le))
    (mul_nonneg hCLoc (hδ.trans hδε)) (by positivity [C.cS_pos])
    (Real.rpow_nonneg (by norm_num) _)
    (jetKernelTreeUnabsorbedMajorant_tangent_step_le C ε δ hδ hδε hε) h).2

/-- Monotonicity in the initial positive mass, before summing any signs. -/
theorem jetKernelTreeUnabsorbedMajorant_mono
    (a b L : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L)
    {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (h : ℕ) :
    jetKernelTreeUnabsorbedMajorant a b L A h ≤
      jetKernelTreeUnabsorbedMajorant a b L B h := by
  induction h with
  | zero => exact hAB
  | succ h ih =>
    have hu := jetKernelTreeUnabsorbedMajorant_nonneg a b L A ha hb hA h
    change a * jetKernelTreeUnabsorbedMajorant a b L A h + _ ≤
      a * jetKernelTreeUnabsorbedMajorant a b L B h + _
    gcongr

/-- The positive part containing at least one initial activity decays
at constant one. It is the difference between the positive generating
functions at A and at zero, rather than a difference of signed kernels. -/
theorem jetKernelTreeUnabsorbedMajorant_initial_part_le
    (a b L A q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hq : 0 ≤ q)
    (hstep : ∀ h, a + 4 * b * (L + jetKernelTreeUnabsorbedMajorant a b L A h) ≤ q) :
    ∀ h, jetKernelTreeUnabsorbedMajorant a b L A h -
      jetKernelTreeUnabsorbedMajorant a b L 0 h ≤ q ^ h * A := by
  intro h
  induction h with
  | zero => simp [jetKernelTreeUnabsorbedMajorant]
  | succ h ih =>
    let u := jetKernelTreeUnabsorbedMajorant a b L A h
    let v := jetKernelTreeUnabsorbedMajorant a b L 0 h
    have hv : 0 ≤ v := jetKernelTreeUnabsorbedMajorant_nonneg a b L 0 ha hb le_rfl h
    have hvu : v ≤ u := jetKernelTreeUnabsorbedMajorant_mono a b L ha hb hL le_rfl hA h
    have hfactor : a + 2 * b * (2 * L + u + v) ≤ q := by
      have ht := hstep h
      change a + 4 * b * (L + u) ≤ q at ht
      nlinarith
    have hd : u - v ≤ q ^ h * A := ih
    have hm := mul_le_mul_of_nonneg_left hd hq
    have hs := mul_le_mul_of_nonneg_right hfactor (sub_nonneg.mpr hvu)
    change a * u + 2 * b * (L + u) ^ 2 -
      (a * v + 2 * b * (L + v) ^ 2) ≤ q ^ (h + 1) * A
    rw [show q ^ (h + 1) = q * q ^ h by rw [pow_succ']]
    nlinarith

/-- One local mark inserted at scale k, propagated n further steps.
The initial factor is the derivative of the pre-absorption quadratic
term with respect to the local activity at scale k. -/
@[expose] noncomputable def jetKernelTreeLocalTangent
    (a b L A M : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 4 * b * (L + jetKernelTreeUnabsorbedMajorant a b L A k) * M
  | n + 1 => (a + 4 * b * (L + jetKernelTreeUnabsorbedMajorant a b L A (k + 1 + n))) *
      jetKernelTreeLocalTangent a b L A M k n

/-- Local scalar marks have the short-memory bound, with the positive
input activity multiplying the marked activity exactly once. -/
theorem jetKernelTreeLocalTangent_le
    (a b L A M q : ℝ) (k : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) (hA : 0 ≤ A) (hM : 0 ≤ M) (hq : 0 ≤ q)
    (hstep : ∀ h, a + 4 * b * (L + jetKernelTreeUnabsorbedMajorant a b L A h) ≤ q) :
    ∀ n, 0 ≤ jetKernelTreeLocalTangent a b L A M k n ∧
      jetKernelTreeLocalTangent a b L A M k n ≤
        q ^ n * (4 * b * (L + jetKernelTreeUnabsorbedMajorant a b L A k) * M) := by
  intro n
  induction n with
  | zero =>
    have hu := jetKernelTreeUnabsorbedMajorant_nonneg a b L A ha hb hA k
    simp only [jetKernelTreeLocalTangent, pow_zero, one_mul]
    exact ⟨by positivity, le_rfl⟩
  | succ n ih =>
    have hu := jetKernelTreeUnabsorbedMajorant_nonneg a b L A ha hb hA (k + 1 + n)
    have hc : 0 ≤ a + 4 * b *
        (L + jetKernelTreeUnabsorbedMajorant a b L A (k + 1 + n)) := by positivity
    refine ⟨mul_nonneg hc ih.1, ?_⟩
    change (a + 4 * b * (L + jetKernelTreeUnabsorbedMajorant a b L A (k + 1 + n))) *
      jetKernelTreeLocalTangent a b L A M k n ≤ _
    calc
      _ ≤ q * (q ^ n * (4 * b * (L + jetKernelTreeUnabsorbedMajorant a b L A k) * M)) :=
        mul_le_mul (hstep _) ih.2 ih.1 hq
      _ = _ := by rw [pow_succ']; ring

end TiltedIsing.Impl.RG

/-!
## Statements

### `jetKernelTreeUnabsorbedMajorant_hasDerivAt`

```lean
theorem jetKernelTreeUnabsorbedMajorant_hasDerivAt
 (a b L A: ℝ) (h: ℕ):
 HasDerivAt (fun x => jetKernelTreeUnabsorbedMajorant a b L x h)
 (jetKernelTreeInitialTangent a b L A h) A
```

Quantifiers and hypotheses: all displayed binders, in order.
Conclusion: the full proposition after the last binder.
mapping: the declaration docstring above; this is a numerical or
primitive-shell ingredient, not a completed source node or marked-tree theorem.

### `jetKernelTreeUnabsorbedMajorant_nonneg`

```lean
theorem jetKernelTreeUnabsorbedMajorant_nonneg
 (a b L A: ℝ) (ha: 0 ≤ a) (hb: 0 ≤ b) (hA: 0 ≤ A):
 ∀ h, 0 ≤ jetKernelTreeUnabsorbedMajorant a b L A h
```

Quantifiers and hypotheses: all displayed binders, in order.
Conclusion: the full proposition after the last binder.
mapping: the declaration docstring above; this is a numerical or
primitive-shell ingredient, not a completed source node or marked-tree theorem.

### `jetKernelTreeInitialTangent_le_pow`

```lean
theorem jetKernelTreeInitialTangent_le_pow
 (a b L A q: ℝ) (ha: 0 ≤ a) (hb: 0 ≤ b) (hL: 0 ≤ L) (hA: 0 ≤ A)
 (hq: 0 ≤ q)
 (hstep: ∀ h, a + 4 * b * (L + jetKernelTreeUnabsorbedMajorant a b L A h) ≤ q):
 ∀ h, 0 ≤ jetKernelTreeInitialTangent a b L A h ∧
 jetKernelTreeInitialTangent a b L A h ≤ q ^ h
```

Quantifiers and hypotheses: all displayed binders, in order.
Conclusion: the full proposition after the last binder.
mapping: the declaration docstring above; this is a numerical or
primitive-shell ingredient, not a completed source node or marked-tree theorem.

### `jetKernelTree_absorption_derivative_gap`

```lean
theorem jetKernelTree_absorption_derivative_gap
 (a b L: ℝ) (hb: 0 < b) (hL: 0 < L):
 deriv (fun x: ℝ => a * x + 2 * b * (L + x) ^ 2) 0 >
 deriv (fun x: ℝ => (a + 4 * b * x) * x + 4 * b * L ^ 2) 0
```

Quantifiers and hypotheses: all displayed binders, in order.
Conclusion: the full proposition after the last binder.
mapping: the declaration docstring above; this is a numerical or
primitive-shell ingredient, not a completed source node or marked-tree theorem.

### `jetKernelTreeUnabsorbedMajorant_le_majorant`

```lean
theorem jetKernelTreeUnabsorbedMajorant_le_majorant
 (C: JetFlowConstants) (ε δ : ℝ) (hδ : 0 ≤ δ) (h: ℕ):
 jetKernelTreeUnabsorbedMajorant
 (jetFlowCarryDecay + 4 * C.cR * jetKernelOneStepSelfConstant *
 (Real.sqrt C.cΓ / C.ρ) ^ 2)
 (C.cR * (C.c₁ / C.cΓ)) (C.CLoc * ε) (3 * C.cS * δ) h ≤
 jetKernelTreeScalarMajorant C ε δ h
```

Quantifiers and hypotheses: all displayed binders, in order.
Conclusion: the full proposition after the last binder.
mapping: the declaration docstring above; this is a numerical or
primitive-shell ingredient, not a completed source node or marked-tree theorem.

### `jetKernelTreeUnabsorbedMajorant_tangent_step_le`

```lean
theorem jetKernelTreeUnabsorbedMajorant_tangent_step_le
 (C: JetFlowConstants) (ε δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε)
 (hε : ε ≤ C.ε₀) (h: ℕ):
 let a := jetFlowCarryDecay + 4 * C.cR * jetKernelOneStepSelfConstant *
 (Real.sqrt C.cΓ / C.ρ) ^ 2
 let b := C.cR * (C.c₁ / C.cΓ)
 a + 4 * b * (C.CLoc * ε +
 jetKernelTreeUnabsorbedMajorant a b (C.CLoc * ε) (3 * C.cS * δ) h) ≤ jetFlowDecay
```

Quantifiers and hypotheses: all displayed binders, in order.
Conclusion: the full proposition after the last binder.
mapping: the declaration docstring above; this is a numerical or
primitive-shell ingredient, not a completed source node or marked-tree theorem.

### `jetKernelTreeInitialTangent_decay`

```lean
theorem jetKernelTreeInitialTangent_decay
 (C: JetFlowConstants) (ε δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε)
 (hε : ε ≤ C.ε₀) (h: ℕ):
 jetKernelTreeInitialTangent
 (jetFlowCarryDecay + 4 * C.cR * jetKernelOneStepSelfConstant *
 (Real.sqrt C.cΓ / C.ρ) ^ 2)
 (C.cR * (C.c₁ / C.cΓ)) (C.CLoc * ε) (3 * C.cS * δ) h ≤ jetFlowDecay ^ h
```

Quantifiers and hypotheses: all displayed binders, in order.
Conclusion: the full proposition after the last binder.
mapping: the declaration docstring above; this is a numerical or
primitive-shell ingredient, not a completed source node or marked-tree theorem.

### `jetKernelTreeUnabsorbedMajorant_mono`

```lean
theorem jetKernelTreeUnabsorbedMajorant_mono
 (a b L: ℝ) (ha: 0 ≤ a) (hb: 0 ≤ b) (hL: 0 ≤ L)
 {A B: ℝ} (hA: 0 ≤ A) (hAB: A ≤ B) (h: ℕ):
 jetKernelTreeUnabsorbedMajorant a b L A h ≤
 jetKernelTreeUnabsorbedMajorant a b L B h
```

Quantifiers and hypotheses: all displayed binders, in order.
Conclusion: the full proposition after the last binder.
mapping: the declaration docstring above; this is a numerical or
primitive-shell ingredient, not a completed source node or marked-tree theorem.

### `jetKernelTreeUnabsorbedMajorant_initial_part_le`

```lean
theorem jetKernelTreeUnabsorbedMajorant_initial_part_le
 (a b L A q: ℝ) (ha: 0 ≤ a) (hb: 0 ≤ b) (hL: 0 ≤ L) (hA: 0 ≤ A)
 (hq: 0 ≤ q)
 (hstep: ∀ h, a + 4 * b * (L + jetKernelTreeUnabsorbedMajorant a b L A h) ≤ q):
 ∀ h, jetKernelTreeUnabsorbedMajorant a b L A h -
 jetKernelTreeUnabsorbedMajorant a b L 0 h ≤ q ^ h * A
```

Quantifiers and hypotheses: all displayed binders, in order.
Conclusion: the full proposition after the last binder.
mapping: the declaration docstring above; this is a numerical or
primitive-shell ingredient, not a completed source node or marked-tree theorem.

### `jetKernelTreeLocalTangent_le`

```lean
theorem jetKernelTreeLocalTangent_le
 (a b L A M q: ℝ) (k: ℕ)
 (ha: 0 ≤ a) (hb: 0 ≤ b) (hL: 0 ≤ L) (hA: 0 ≤ A) (hM: 0 ≤ M) (hq: 0 ≤ q)
 (hstep: ∀ h, a + 4 * b * (L + jetKernelTreeUnabsorbedMajorant a b L A h) ≤ q):
 ∀ n, 0 ≤ jetKernelTreeLocalTangent a b L A M k n ∧
 jetKernelTreeLocalTangent a b L A M k n ≤
 q ^ n * (4 * b * (L + jetKernelTreeUnabsorbedMajorant a b L A k) * M)
```

Quantifiers and hypotheses: all displayed binders, in order.
Conclusion: the full proposition after the last binder.
mapping: the declaration docstring above; this is a numerical or
primitive-shell ingredient, not a completed source node or marked-tree theorem.

-/
