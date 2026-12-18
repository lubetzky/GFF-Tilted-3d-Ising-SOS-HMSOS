-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwistAssembly
public import TiltedIsing.Impl.RG.InfraredTorusDiscreteGram
public import TiltedIsing.Impl.RG.FirstIntegrationFastSymbolJets

import Mathlib.Tactic

/-! # The first-step Gram bound on the shifted torus grid

The source torus Gram step replaces Fourier integration by a normalized average over the
shifted quotient-character grid (the proof of Theorem 5.15 [`thm:torus-first-step`]). This file states that
finite-grid representation for the actual first-integration multiplier and proves the
interior multiplier bound on the same discrete Hilbert space.
-/

@[expose] public section

open Classical MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG

/-- The real lattice position paired with a Brillouin momentum. -/
def torusFirstStepIntegerPoint (x : ℤ × ℤ) : ℝ × ℝ := ((x.1 : ℝ), (x.2 : ℝ))

/-- The shifted momentum of a quotient character for the first-step grid. -/
@[expose] noncomputable def torusFirstStepGridPoint
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar (ℤ × ℤ) ℂ)
    (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) : ℝ × ℝ :=
  singularTwistTorusMomentum Γ τ χ

/-- Normalized counting measure on the actual shifted quotient-character grid. -/
@[expose] noncomputable def torusFirstStepGridMeasure
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) : Measure (ℝ × ℝ) :=
  infraredDiscreteMomentumMeasure Finset.univ (torusFirstStepGridPoint Γ τ)
    ((Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹)

/-- The discrete Fourier average of the actual first-integration fast multiplier. -/
@[expose] noncomputable def torusFirstStepFastGridCovariance
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ)
    (x y : ℤ × ℤ) : ℂ :=
  (((Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹ : ℝ) : ℂ) *
    ∑ χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
      firstIntegrationFastMultiplier D (torusFirstStepGridPoint Γ τ χ) *
        Complex.exp (Complex.I * (momentumPairing
          (torusFirstStepGridPoint Γ τ χ)
          (torusFirstStepIntegerPoint x - torusFirstStepIntegerPoint y) : ℂ))

/-- The interior-vector representative in the same finite-grid Hilbert space. -/
@[expose] noncomputable def torusFirstStepInteriorVectorFunction
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    (τ : AddChar (ℤ × ℤ) ℂ) (x : ℤ × ℤ) (q : ℝ × ℝ) : ℂ :=
  ((1 - D.chi q : ℝ) : ℂ) *
    Complex.exp (Complex.I * (momentumPairing q (torusFirstStepIntegerPoint x) : ℂ))

private theorem torusFirstStepGridMeasure_isFinite
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) : IsFiniteMeasure (torusFirstStepGridMeasure Γ τ) := by
  classical
  unfold torusFirstStepGridMeasure infraredDiscreteMomentumMeasure
  have hsmul (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :
      IsFiniteMeasure (ENNReal.ofReal (↑(Fintype.card ((ℤ × ℤ) ⧸ Γ)) : ℝ)⁻¹ •
        Measure.dirac (torusFirstStepGridPoint Γ τ χ)) := by
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  letI (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) := hsmul χ
  infer_instance

theorem torusFirstStepInteriorVector_memLp
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ) (x : ℤ × ℤ) :
    MemLp (torusFirstStepInteriorVectorFunction D Γ τ x) 2
      (torusFirstStepGridMeasure Γ τ) := by
  letI := torusFirstStepGridMeasure_isFinite Γ τ
  have hcont : Continuous (torusFirstStepInteriorVectorFunction D Γ τ x) := by
    have hc := D.chi_smooth.continuous
    fun_prop [torusFirstStepInteriorVectorFunction, torusFirstStepIntegerPoint,
      momentumPairing]
  apply MemLp.of_bound hcont.aestronglyMeasurable 1
  filter_upwards [] with q
  rw [torusFirstStepInteriorVectorFunction, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal]
  have hχ := D.chi_range q
  have habs : |1 - D.chi q| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hχ.2], by linarith [hχ.1]⟩
  simpa using habs

/-- The actual interior Fourier vector has norm at most one on every shifted grid. -/
theorem torusFirstStepInteriorVector_norm_le_one
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ) (x : ℤ × ℤ) :
    ‖(torusFirstStepInteriorVector_memLp D Γ τ x).toLp
        (torusFirstStepInteriorVectorFunction D Γ τ x)‖ ≤ 1 := by
  letI := torusFirstStepGridMeasure_isFinite Γ τ
  have hnorm := infraredGram_toLp_norm_sq (torusFirstStepInteriorVector_memLp D Γ τ x)
  have hpoint (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :
      ‖torusFirstStepInteriorVectorFunction D Γ τ x
          (torusFirstStepGridPoint Γ τ χ)‖ ^ 2 ≤ 1 := by
    have hχ := D.chi_range (torusFirstStepGridPoint Γ τ χ)
    rw [torusFirstStepInteriorVectorFunction, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal]
    have habs : |1 - D.chi (torusFirstStepGridPoint Γ τ χ)| ≤ 1 := by
      exact abs_le.mpr ⟨by linarith [hχ.2], by linarith [hχ.1]⟩
    have habs0 := abs_nonneg (1 - D.chi (torusFirstStepGridPoint Γ τ χ))
    nlinarith
  have hint : (∫ q, ‖torusFirstStepInteriorVectorFunction D Γ τ x q‖ ^ 2
      ∂torusFirstStepGridMeasure Γ τ) ≤ 1 := by
    rw [torusFirstStepGridMeasure, infraredDiscreteMomentum_integral]
    · have hsum : (∑ χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
          ‖torusFirstStepInteriorVectorFunction D Γ τ x
            (torusFirstStepGridPoint Γ τ χ)‖ ^ 2) ≤
          (Fintype.card (AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) : ℝ) := by
        calc
          _ ≤ ∑ _χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ, (1 : ℝ) :=
            Finset.sum_le_sum fun χ _ => hpoint χ
          _ = _ := by simp
      have hcard : Fintype.card (AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) =
          Fintype.card ((ℤ × ℤ) ⧸ Γ) := by simp
      rw [hcard] at hsum
      calc
        _ ≤ ((Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹) *
            (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := by field_simp
    · positivity
  have hnormle : ‖(torusFirstStepInteriorVector_memLp D Γ τ x).toLp
      (torusFirstStepInteriorVectorFunction D Γ τ x)‖ ^ 2 ≤ 1 := by
    rw [hnorm]
    exact hint
  nlinarith [norm_nonneg ((torusFirstStepInteriorVector_memLp D Γ τ x).toLp
      (torusFirstStepInteriorVectorFunction D Γ τ x)), hnormle,
    sq_nonneg (‖(torusFirstStepInteriorVector_memLp D Γ τ x).toLp
      (torusFirstStepInteriorVectorFunction D Γ τ x)‖ - 1)]

/-- `thm:torus-first-step#torus-gram` (the proof of Theorem 5.15 [`thm:torus-first-step`]): the actual fast
multiplier has a uniform Gram representation on every shifted finite torus grid, and the
interior multiplier `1-χ_d` gives an actual vector of norm at most one. The constant depends
only on the fixed cutoff, not on the torus or twist. -/
theorem torusFirstStep_torusGram_node (D : FirstIntegrationCutoff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1),
        ∃ A B : (ℤ × ℤ) → Lp ℂ 2 (torusFirstStepGridMeasure Γ τ),
          (∀ x y, torusFirstStepFastGridCovariance D Γ τ x y = ⟪A y, B x⟫_ℂ) ∧
          (∀ x, ‖A x‖ ^ 2 ≤ C) ∧
          (∀ x, ‖B x‖ ^ 2 ≤ C) ∧
          (∀ x, ‖(torusFirstStepInteriorVector_memLp D Γ τ x).toLp
            (torusFirstStepInteriorVectorFunction D Γ τ x)‖ ≤ 1) := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hjet⟩ := firstIntegrationFastMultiplier_uniform_jets D
  refine ⟨A₀, hA₀, ?_⟩
  intro Γ _ τ hτ
  let point := torusFirstStepGridPoint Γ τ
  let v : ℝ := (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹
  have hv : 0 ≤ v := by dsimp [v]; positivity
  obtain ⟨A, B, hinner, hnormA, hnormB⟩ :=
    infraredDiscreteGram_representation Finset.univ point v hv
      (firstIntegrationFastMultiplier D)
  have hcard : Fintype.card (AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) =
      Fintype.card ((ℤ × ℤ) ⧸ Γ) := by simp
  have hmass : v * (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ) = 1 := by
    dsimp [v]
    have hpos : 0 < (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ) := by positivity
    field_simp
  have hmult (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :
      ‖firstIntegrationFastMultiplier D (point χ)‖ ≤ A₀ := by
    have hq := singularTwistTorusMomentum_mem Γ τ χ
    have h := hjet (point χ) hq 0 0
    simpa only [point, torusFirstStepGridPoint, shellMultiPartial,
      shellPartialXIterate, shellPartialYIterate, Nat.zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] using h
  have hsum : v * ∑ χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
      ‖firstIntegrationFastMultiplier D (point χ)‖ ≤ A₀ := by
    calc
      _ ≤ v * (Fintype.card (AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) : ℝ) * A₀ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hv
        calc
          _ ≤ ∑ _χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ, A₀ :=
            Finset.sum_le_sum fun χ _ => hmult χ
          _ = _ := by simp
      _ = A₀ := by rw [hcard, hmass]; ring
  refine ⟨fun x => A (-torusFirstStepIntegerPoint x),
    fun x => B (-torusFirstStepIntegerPoint x), ?_, ?_, ?_, ?_⟩
  · intro x y
    have h := hinner (-torusFirstStepIntegerPoint y) (-torusFirstStepIntegerPoint x)
    have hcoord : -torusFirstStepIntegerPoint y - -torusFirstStepIntegerPoint x =
        torusFirstStepIntegerPoint x - torusFirstStepIntegerPoint y := by
      ext <;> simp [torusFirstStepIntegerPoint] <;> ring
    rw [hcoord] at h
    convert h using 1 <;>
      simp only [point, v, torusFirstStepGridPoint,
        torusFirstStepFastGridCovariance]
    all_goals rfl
  · intro x
    calc
      _ = v * ∑ χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
          ‖firstIntegrationFastMultiplier D (point χ)‖ := hnormA _
      _ ≤ A₀ := hsum
  · intro x
    calc
      _ = v * ∑ χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
          ‖firstIntegrationFastMultiplier D (point χ)‖ := hnormB _
      _ ≤ A₀ := hsum
  · intro x
    exact torusFirstStepInteriorVector_norm_le_one D Γ τ x

/-!
## `thm:torus-first-step#torus-gram`

Lean statement (verbatim):

```lean
theorem torusFirstStep_torusGram_node (D : FirstIntegrationCutoff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1),
        ∃ A B : (ℤ × ℤ) → Lp ℂ 2 (torusFirstStepGridMeasure Γ τ),
          (∀ x y, torusFirstStepFastGridCovariance D Γ τ x y = ⟪A y, B x⟫_ℂ) ∧
          (∀ x, ‖A x‖ ^ 2 ≤ C) ∧
          (∀ x, ‖B x‖ ^ 2 ≤ C) ∧
          (∀ x, ‖(torusFirstStepInteriorVector_memLp D Γ τ x).toLp
            (torusFirstStepInteriorVectorFunction D Γ τ x)‖ ≤ 1)
```

- Fixed cutoff: `D` is universally quantified first; the positive Gram constant `C` is
  chosen after `D` and is independent of the torus and twist.
- Torus and twist: `Γ` ranges over finite quotient lattices, and `τ` is any unitary
  character on the full lattice.
- Grid covariance: the first conjunct is the discrete Fourier average of the actual
  `firstIntegrationFastMultiplier` on every shifted quotient-character momentum.
- Ordinary fast Gram bounds: the next two conjuncts bound both Gram families uniformly.
- Interior vector bound: the last conjunct is the norm bound for the actual multiplier
  `1-χ_d` on the same normalized grid.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`]; graph node
  `thm:torus-first-step#torus-gram`.
-/

end TiltedIsing.Impl.RG

end
