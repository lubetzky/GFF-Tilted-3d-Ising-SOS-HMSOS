-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # Candidate for GMT20 (6.96), pp. 54–55

The scales decrease in the paper's convention. Here step `j` integrates
the slice between outer cutoffs `j` and `j + 1`, with `h = -j`.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The two relativistic symbols in the adapted coordinates `p = Aq`. -/
@[expose] noncomputable def referenceIsotropicDirac (w : Fin 2) (p : ℝ × ℝ) : ℂ :=
  (if w = 0 then (p.1 : ℂ) else -(p.1 : ℂ)) + Complex.I * p.2

/-- The outer reference chart and its common radial cutoff. Shell zero
starts at this chart's upper cutoff, with no preceding shell. -/
structure GMT20ReferenceBetaChart where
  scale : {s : ℝ // 0 < s}
  cutoff : ℝ → ℝ
  cutoff_range : ∀ r, cutoff r ∈ Set.Icc 0 1
  cutoff_one : ∀ r ∈ Set.Icc 0 1, cutoff r = 1
  cutoff_zero : ∀ r ≥ 2, cutoff r = 0

/-- Cutoff at the upper end of integration step `j`. -/
@[expose] noncomputable def GMT20ReferenceBetaChart.shellCutoff
    (P : GMT20ReferenceBetaChart) (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  P.cutoff (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / (P.scale.val / (2 : ℝ) ^ j))

/-- Scalar-absorbed relativistic shell on nonzero momenta. The output is
in the incoming field units of step `j` (GMT20 (6.36), (6.43)–(6.45)).
The propagator is supported off zero by the common cutoff plateau. -/
@[expose] noncomputable def GMT20ReferenceBetaChart.propagator
    (P : GMT20ReferenceBetaChart) (j : ℕ) (z : {z : ℝ // |z| < 1}) (w : Fin 2)
    (p : {p : ℝ × ℝ // p ≠ 0}) : ℂ :=
  let χ := P.shellCutoff j p.val
  (1 + (z.val : ℂ)) * (((χ - P.shellCutoff (j + 1) p.val : ℝ) : ℂ) /
    ((1 + (z.val : ℂ) * (χ : ℂ)) * referenceIsotropicDirac w p.val))

/-- Every relativistic shell in an admissible history has a nonzero
denominator on the punctured momentum plane. -/
theorem GMT20ReferenceBetaChart.propagator_denominator_ne_zero
    (P : GMT20ReferenceBetaChart) (j : ℕ) (z : {z : ℝ // |z| < 1})
    (w : Fin 2) (p : {p : ℝ × ℝ // p ≠ 0}) :
    (1 + (z.val : ℂ) * (P.shellCutoff j p.val : ℂ)) * referenceIsotropicDirac w p.val ≠ 0 := by
  apply mul_ne_zero
  · intro h
    have hc := P.cutoff_range
      (Real.sqrt (p.val.1 ^ 2 + p.val.2 ^ 2) / (P.scale.val / (2 : ℝ) ^ j))
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hr
    have hmul := mul_le_mul_of_nonneg_right (le_abs_self (-z.val)) hc.1
    rw [abs_neg] at hmul
    have hb := mul_le_of_le_one_right (abs_nonneg z.val) hc.2
    change 1 + z.val * P.cutoff _ = 0 at hr
    linarith [z.property]
  · intro h
    have hh := p.property
    apply hh
    have hi := congrArg Complex.im h
    have hr := congrArg Complex.re h
    by_cases hw : w = 0 <;>
      simp [referenceIsotropicDirac, hw, Complex.mul_re, Complex.mul_im] at hi hr <;>
      exact Prod.ext hr hi

/-- One step's signed pre-absorption jets by order. The inputs are the
native local quartic endpoints, completed field ratios and relativistic
shell propagators on the causal prefix. The quartic terms exclude the
identity carry. -/
structure GMT20ReferenceJetTerms where
  scalar : (j : ℕ) → (Fin (j + 1) → ℝ) → (Fin j → ℝ) →
    (Fin (j + 1) → Fin 2 → {p : ℝ × ℝ // p ≠ 0} → ℂ) → ℕ → ℝ
  quartic : (j : ℕ) → (Fin (j + 1) → ℝ) → (Fin j → ℝ) →
    (Fin (j + 1) → Fin 2 → {p : ℝ × ℝ // p ≠ 0} → ℂ) → ℕ → ℝ

/-- Convergent native beta data with the constant local quartic history.
The scalar series fixes the next ratio, which enters only later shells. -/
structure GMT20ReferenceBetaHistory (P : GMT20ReferenceBetaChart)
    (J : GMT20ReferenceJetTerms) (t : ℝ) where
  z : ℕ → ℝ
  z_zero : z 0 = 0
  z_domain : ∀ j, |z j| < 1
  quartic : ℕ → ℝ
  scalar_sum : ∀ j, HasSum
    (J.scalar j (fun _ => t) (fun k => 1 + z (k.val + 1))
      (fun k => P.propagator k.val ⟨z k.val, z_domain k.val⟩)) (z (j + 1))
  quartic_sum : ∀ j, HasSum
    (J.quartic j (fun _ => t) (fun k => 1 + z (k.val + 1))
      (fun k => P.propagator k.val ⟨z k.val, z_domain k.val⟩)) (quartic j)

/-- A family of native constant histories of the same beta functional on
a common outer chart, in the domain of its convergent readouts. -/
structure GMT20ReferenceBetaFamily (P : GMT20ReferenceBetaChart) where
  terms : GMT20ReferenceJetTerms
  radius : {r : ℝ // 0 < r}
  history : (t : {t : ℝ // |t| ≤ radius.val}) → GMT20ReferenceBetaHistory P terms t.val

/-- Normalized increment after the scalar absorption, GMT20 (6.96). -/
@[expose] noncomputable def GMT20ReferenceBetaHistory.beta
    {P : GMT20ReferenceBetaChart} {J : GMT20ReferenceJetTerms} {t : ℝ}
    (H : GMT20ReferenceBetaHistory P J t) (j : ℕ) : ℝ :=
  (t + H.quartic j) / (1 + H.z (j + 1)) ^ 2 - t

/-- GMT20 (6.96) with θ = 1/2 gives
the displayed exponent. BM04 Theorem 3.1 is the underlying cancellation
theorem, where the decay exponent is existential. -/
@[expose] noncomputable def ReferenceConstantHistoryCancellationInput
    {P : GMT20ReferenceBetaChart} (Q : GMT20ReferenceBetaFamily P) : Prop :=
  ∃ ε₀ C : ℝ, 0 < ε₀ ∧ ε₀ ≤ Q.radius.val ∧ 0 < C ∧
    ∀ (t : {t : ℝ // |t| ≤ Q.radius.val}), |t.val| ≤ ε₀ → ∀ j : ℕ,
      |(Q.history t).beta j| ≤ C * |t.val| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)

end TiltedIsing.Impl.RG

/-!
## Statement

```lean
@[expose] noncomputable def ReferenceConstantHistoryCancellationInput
    {P : GMT20ReferenceBetaChart} (Q : GMT20ReferenceBetaFamily P) : Prop :=
  ∃ ε₀ C : ℝ, 0 < ε₀ ∧ ε₀ ≤ Q.radius.val ∧ 0 < C ∧
    ∀ (t : {t : ℝ // |t| ≤ Q.radius.val}), |t.val| ≤ ε₀ → ∀ j : ℕ,
      |(Q.history t).beta j| ≤ C * |t.val| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)
```

* GMT20 (6.96), pp. 54–55: the two positive constants precede the real constant
  quartic history and the scale quantifier. Here its descending scale is `h = -j`
  and the exponent is `θ = 1/2`. BM04 Theorem 3.1 supplies the underlying cancellation.
* GMT20 (6.36)–(6.45): `P` supplies the outer chart, while the history supplies
  the completed ratios and both convergent zero-momentum jet series. The shell at
  index zero uses the upper cutoff of `P`; the first scalar coefficient is zero
  before that shell. Each later ratio comes from the scalar series at the prior step.
* eq. (5.17) [`eq:reference-constant-history`]: the quartic input to the signed jet series is constant at every
  endpoint. The internal comparison must identify these series with those of the
  pure local relativistic reference, starting with zero irrelevant interaction.
* §5.4.1 [`sec:infrared-scales`]: `beta` divides the pre-absorption quartic by the square of the
  outgoing ratio and subtracts the local input quartic. The radius restricts the
  input to convergent histories, and `z_domain` makes every outgoing factor positive.
-/
