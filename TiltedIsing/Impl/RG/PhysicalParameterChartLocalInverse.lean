-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Basic

/-!
# Local inverse at a simple zero of a bare dispersion

This is the inverse-function step for `eq:physical-parameter-chart`,
§5.4.3 [`sec:physical-matching`]. A bare dispersion is smooth, as in the analytic source
setup; its simple zero carries the invertible real differential.
-/

@[expose] public section

open scoped ContDiff

namespace TiltedIsing.Impl.RG

/-- A bare dispersion is the smooth map from the complex momentum plane to the complex symbol
plane used in the physical parameter chart (§5.4.3 [`sec:physical-matching`]). -/
structure BareDispersion where
  μ : ℂ → ℂ
  smooth : ContDiff ℝ ∞ μ

/-- A simple zero has zero value and an invertible real differential. The equivalence records
the differential as a real-linear isomorphism, identifying `ℂ` with `ℝ²` (§5.4.3 [`sec:physical-matching`]). -/
structure IsSimpleDispersionZero (D : BareDispersion) (p₀ : ℂ) : Prop where
  value_eq_zero : D.μ p₀ = 0
  differential : ∃ A : ℂ ≃L[ℝ] ℂ, HasFDerivAt D.μ (A : ℂ →L[ℝ] ℂ) p₀

/-- The inverse function theorem gives a smooth local inverse at the simple zero and uniqueness
on neighborhoods of the zero and its value (§5.4.3 [`sec:physical-matching`]). -/
theorem physicalParameterChart_localInverse
    (D : BareDispersion) (p₀ : ℂ) (hp₀ : IsSimpleDispersionZero D p₀) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ p₀ ∈ U ∧ (0 : ℂ) ∈ V ∧
      ∃ π : ℂ → ℂ,
        ContDiffAt ℝ ∞ π 0 ∧ π 0 = p₀ ∧
        (∀ z ∈ U, π (D.μ z) = z) ∧
        (∀ w ∈ V, D.μ (π w) = w) ∧
        (∀ w ∈ V, ∀ z ∈ U, D.μ z = w → z = π w) := by
  rcases hp₀.differential with ⟨A, hA⟩
  have hTop : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let hD : ContDiffAt ℝ ∞ D.μ p₀ := D.smooth.contDiffAt
  let hStrict := hD.hasStrictFDerivAt' hA hTop
  let e : OpenPartialHomeomorph ℂ ℂ := hStrict.toOpenPartialHomeomorph D.μ
  have hpSource : p₀ ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
  have hpTarget : (0 : ℂ) ∈ e.target := by
    have hmap : D.μ p₀ ∈ e.target := e.map_source hpSource
    simpa [e, hp₀.value_eq_zero] using hmap
  have hpiSmooth : ContDiffAt ℝ ∞ e.symm 0 := by
    have h := hD.to_localInverse hA hTop
    change ContDiffAt ℝ ∞ (hStrict.localInverse D.μ A p₀) (D.μ p₀) at h
    simpa [e, hp₀.value_eq_zero, HasStrictFDerivAt.localInverse_def] using h
  refine ⟨e.source, e.target, e.open_source, e.open_target, hpSource, hpTarget,
    e.symm, hpiSmooth, ?_, ?_, ?_, ?_⟩
  · simpa [e, hp₀.value_eq_zero] using e.left_inv hpSource
  · intro z hz
    exact e.left_inv hz
  · intro w hw
    exact e.right_inv hw
  · intro w hw z hz hzw
    have hmap : e z = w := by simpa [e] using hzw
    have hinv : e (e.symm w) = w := e.right_inv hw
    exact e.injOn hz (e.map_target hw) (hmap.trans hinv.symm)

end TiltedIsing.Impl.RG

/-!
## `eq:physical-parameter-chart#local-inverse`

Verbatim target declaration:

```lean
theorem physicalParameterChart_localInverse
    (D : BareDispersion) (p₀ : ℂ) (hp₀ : IsSimpleDispersionZero D p₀) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ p₀ ∈ U ∧ (0 : ℂ) ∈ V ∧
      ∃ π : ℂ → ℂ,
        ContDiffAt ℝ ∞ π 0 ∧ π 0 = p₀ ∧
        (∀ z ∈ U, π (D.μ z) = z) ∧
        (∀ w ∈ V, D.μ (π w) = w) ∧
        (∀ w ∈ V, ∀ z ∈ U, D.μ z = w → z = π w)
```

* Bare dispersion `μ`: `D.μ`; `BareDispersion.smooth` records the source's smooth/analytic
  dispersion convention.
* `p⁰` is a simple zero with invertible real differential: `p₀` and `hp₀`; its value clause is
  `IsSimpleDispersionZero.value_eq_zero`, and the differential clause is the equivalence in
  `IsSimpleDispersionZero.differential`.
* `w` in a neighborhood of zero: `V` is open and contains `0`; `w ∈ V`.
* Smooth local inverse `π` and `π(0)=p⁰`: `ContDiffAt ℝ ∞ π 0` and `π 0 = p₀`.
* `π` is a two-sided local inverse: the clauses over `U` and `V`.
* Uniqueness of the nearby preimage: the final clause, for every `z ∈ U` with `μ z = w`.

-/

