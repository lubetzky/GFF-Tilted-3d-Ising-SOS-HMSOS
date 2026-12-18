-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeSobolevExtension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

import Mathlib.Tactic

/-!
# Zero-extended rectangle sine modes

The Dirichlet sine modes are extended continuously by zero outside their rectangle. The
clamped sine formula below proves a global Lipschitz estimate, which is the input needed by the
compactly supported mollification step (§6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Set
open TiltedIsing.Impl

/-- Clamp a real coordinate to the closed interval `[a,b]` before evaluating a sine mode. -/
noncomputable def coordinateChangeClampedIntervalSine
    (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / (b - a)) *
    Real.sin (Real.pi * (n + 1) * ((min b (max a x) - a) / (b - a)))

/-- The clamped interval sine is globally Lipschitz with its frequency times amplitude. -/
theorem coordinateChangeClampedIntervalSine_lipschitz
    (a b : ℝ) (n : ℕ) (hab : a < b) :
    LipschitzWith (Real.toNNReal
      (Real.sqrt (2 / (b - a)) * (Real.pi * (n + 1) / (b - a))))
      (coordinateChangeClampedIntervalSine a b n) := by
  let c : ℝ → ℝ := fun x => min b (max a x)
  let ω : ℝ := Real.pi * (n + 1) / (b - a)
  let A : ℝ := Real.sqrt (2 / (b - a))
  have hclamp : LipschitzWith 1 c := by
    have hmax : LipschitzWith 1 (fun x : ℝ => max a x) := by
      simpa [c, max_comm] using (LipschitzWith.id.const_max a)
    have hmin := hmax.min_const b
    simpa [c, min_comm] using hmin
  have hω : 0 ≤ ω := by dsimp [ω]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply LipschitzWith.of_dist_le'
  intro x y
  have hc := hclamp.dist_le_mul x y
  have hc' : |c x - c y| ≤ |x - y| := by
    simpa [Real.dist_eq] using hc
  have hphase :
      Real.pi * (n + 1) * ((c x - a) / (b - a)) -
        Real.pi * (n + 1) * ((c y - a) / (b - a)) = ω * (c x - c y) := by
    dsimp [ω]
    field_simp [ne_of_gt (sub_pos.mpr hab)]
    ring
  have hsin := Real.abs_sin_sub_sin_le
    (Real.pi * (n + 1) * ((c x - a) / (b - a)))
    (Real.pi * (n + 1) * ((c y - a) / (b - a)))
  have hsin' :
      |Real.sin (Real.pi * (n + 1) * ((c x - a) / (b - a))) -
        Real.sin (Real.pi * (n + 1) * ((c y - a) / (b - a)))| ≤
        ω * |x - y| := by
    calc
      _ ≤ |ω * (c x - c y)| := by simpa [hphase] using hsin
      _ = ω * |c x - c y| := by rw [abs_mul, abs_of_nonneg hω]
      _ ≤ ω * |x - y| := mul_le_mul_of_nonneg_left hc' hω
  have hfactor :
      coordinateChangeClampedIntervalSine a b n x -
        coordinateChangeClampedIntervalSine a b n y =
      A * (Real.sin (Real.pi * (n + 1) * ((c x - a) / (b - a))) -
        Real.sin (Real.pi * (n + 1) * ((c y - a) / (b - a)))) := by
    simp [coordinateChangeClampedIntervalSine, c, A]
    ring
  rw [Real.dist_eq, hfactor, abs_mul, abs_of_nonneg hA]
  calc
    A * |Real.sin (Real.pi * (n + 1) * ((c x - a) / (b - a))) -
        Real.sin (Real.pi * (n + 1) * ((c y - a) / (b - a)))| ≤
      A * (ω * |x - y|) := mul_le_mul_of_nonneg_left hsin' hA
    _ = (A * ω) * |x - y| := by ring

/-- The clamped interval sine agrees with the Dirichlet mode on its interval. -/
theorem coordinateChangeClampedIntervalSine_eq_intervalSineMode
    (a b : ℝ) (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    coordinateChangeClampedIntervalSine a b n x = intervalSineMode a b n x := by
  rcases hx with ⟨hax, hxb⟩
  simp [coordinateChangeClampedIntervalSine, intervalSineMode,
    max_eq_right hax, min_eq_right hxb]

/-- Outside the interval the clamped sine is zero, including both boundary points. -/
theorem coordinateChangeClampedIntervalSine_eq_zero_of_not_mem_Ioc
    (a b : ℝ) (n : ℕ) (hab : a < b) (x : ℝ) (hx : x ∉ Set.Ioc a b) :
    coordinateChangeClampedIntervalSine a b n x = 0 := by
  have hx' : ¬ (a < x ∧ x ≤ b) := by simpa [Set.mem_Ioc] using hx
  rcases not_and_or.mp hx' with hleft | hright
  · have hxa : x ≤ a := le_of_not_gt hleft
    simp [coordinateChangeClampedIntervalSine, max_eq_left hxa,
      min_eq_right hab.le, Real.sin_zero]
  · have hxb : b ≤ x := le_of_not_ge hright
    have hclamp : min b (max a x) = b := by
      rw [max_eq_right (le_trans hab.le hxb), min_eq_left hxb]
    rw [coordinateChangeClampedIntervalSine, hclamp]
    have hrightEndpoint := (intervalSineMode_endpoints a b n).2
    simpa [intervalSineMode] using hrightEndpoint

/-- The clamped interval sine is bounded by its normalization amplitude. -/
theorem coordinateChangeClampedIntervalSine_abs_le
    (a b : ℝ) (hab : a < b) (n : ℕ) (x : ℝ) :
    |coordinateChangeClampedIntervalSine a b n x| ≤ Real.sqrt (2 / (b - a)) := by
  rw [coordinateChangeClampedIntervalSine, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

/-- The product sine eigenfunction extended by zero from the correction rectangle. -/
noncomputable def coordinateChangeRectangleZeroSineMode
    (U : CorrectionRectangle) (j : ℕ × ℕ) (x : ℝ × ℝ) : ℝ :=
  coordinateChangeClampedIntervalSine U.lower.1 U.upper.1 j.1 x.1 *
    coordinateChangeClampedIntervalSine U.lower.2 U.upper.2 j.2 x.2

/-- The zero extension agrees with the sine mode inside the rectangle. -/
theorem coordinateChangeRectangleZeroSineMode_eq_sineMode_of_mem
    (U : CorrectionRectangle) (j : ℕ × ℕ) (x : ℝ × ℝ)
    (hx : x ∈ U.window) :
    coordinateChangeRectangleZeroSineMode U j x = U.sineMode j x := by
  rcases Set.mem_prod.mp hx with ⟨hx₁, hx₂⟩
  have hx₁' : x.1 ∈ Set.Icc U.lower.1 U.upper.1 := ⟨le_of_lt hx₁.1, hx₁.2⟩
  have hx₂' : x.2 ∈ Set.Icc U.lower.2 U.upper.2 := ⟨le_of_lt hx₂.1, hx₂.2⟩
  simp [coordinateChangeRectangleZeroSineMode,
    coordinateChangeClampedIntervalSine_eq_intervalSineMode _ _ _ _ hx₁',
    coordinateChangeClampedIntervalSine_eq_intervalSineMode _ _ _ _ hx₂',
    CorrectionRectangle.sineMode]

/-- The zero extension is the rectangle indicator of the source Dirichlet eigenfunction. -/
theorem coordinateChangeRectangleZeroSineMode_eq_indicator
    (U : CorrectionRectangle) (j : ℕ × ℕ) (x : ℝ × ℝ) :
    coordinateChangeRectangleZeroSineMode U j x =
      U.window.indicator (U.sineMode j) x := by
  by_cases hx : x ∈ U.window
  · rw [coordinateChangeRectangleZeroSineMode_eq_sineMode_of_mem U j x hx]
    simp [hx]
  · have hx' : x.1 ∉ Set.Ioc U.lower.1 U.upper.1 ∨
        x.2 ∉ Set.Ioc U.lower.2 U.upper.2 := by
      exact not_and_or.mp
        (by simpa [CorrectionRectangle.window, Set.mem_prod] using hx)
    rcases hx' with hx₁ | hx₂
    · rw [coordinateChangeRectangleZeroSineMode,
        coordinateChangeClampedIntervalSine_eq_zero_of_not_mem_Ioc
          U.lower.1 U.upper.1 j.1 U.width_pos x.1 hx₁]
      simp [hx]
    · rw [coordinateChangeRectangleZeroSineMode,
        coordinateChangeClampedIntervalSine_eq_zero_of_not_mem_Ioc
          U.lower.2 U.upper.2 j.2 U.height_pos x.2 hx₂]
      simp [hx]

/-- Uniform amplitude bound for the zero-extended product sine mode. -/
theorem coordinateChangeRectangleZeroSineMode_abs_le
    (U : CorrectionRectangle) (j : ℕ × ℕ) (x : ℝ × ℝ) :
    |coordinateChangeRectangleZeroSineMode U j x| ≤
      Real.sqrt (2 / (U.upper.1 - U.lower.1)) *
        Real.sqrt (2 / (U.upper.2 - U.lower.2)) := by
  rw [coordinateChangeRectangleZeroSineMode, abs_mul]
  have hfirst := coordinateChangeClampedIntervalSine_abs_le
    U.lower.1 U.upper.1 U.width_pos j.1 x.1
  have hsecond := coordinateChangeClampedIntervalSine_abs_le
    U.lower.2 U.upper.2 U.height_pos j.2 x.2
  exact mul_le_mul hfirst hsecond (abs_nonneg _) (Real.sqrt_nonneg _)

/-- The zero-extended mode has the scale `sqrt(λ_j)` Lipschitz bound on the diagonal
coordinate plane. -/
theorem coordinateChangeRectangleZeroSineMode_lipschitz
    (U : CorrectionRectangle) (j : ℕ × ℕ) :
    LipschitzWith (Real.toNNReal
      (coordinateChangeRectangleSineC1Constant U * Real.sqrt (U.eigenvalue j)))
      (coordinateChangeRectangleZeroSineMode U j) := by
  let A₁ := Real.sqrt (2 / (U.upper.1 - U.lower.1))
  let A₂ := Real.sqrt (2 / (U.upper.2 - U.lower.2))
  let ω₁ := Real.pi * (j.1 + 1) / (U.upper.1 - U.lower.1)
  let ω₂ := Real.pi * (j.2 + 1) / (U.upper.2 - U.lower.2)
  let K₁ := A₁ * ω₁
  let K₂ := A₂ * ω₂
  have hwidth₁ : 0 < U.upper.1 - U.lower.1 := sub_pos.mpr U.width_pos
  have hwidth₂ : 0 < U.upper.2 - U.lower.2 := sub_pos.mpr U.height_pos
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  have hω₁ : 0 < ω₁ := by dsimp [ω₁]; positivity
  have hω₂ : 0 < ω₂ := by dsimp [ω₂]; positivity
  have hK₁ : 0 ≤ K₁ := mul_nonneg hA₁ hω₁.le
  have hK₂ : 0 ≤ K₂ := mul_nonneg hA₂ hω₂.le
  have hLip₁ := coordinateChangeClampedIntervalSine_lipschitz
    U.lower.1 U.upper.1 j.1 U.width_pos
  have hLip₂ := coordinateChangeClampedIntervalSine_lipschitz
    U.lower.2 U.upper.2 j.2 U.height_pos
  have hLip₁' (x y : ℝ) :
      |coordinateChangeClampedIntervalSine U.lower.1 U.upper.1 j.1 x -
        coordinateChangeClampedIntervalSine U.lower.1 U.upper.1 j.1 y| ≤
        K₁ * |x - y| := by
    have h := hLip₁.dist_le_mul x y
    rw [Real.dist_eq] at h
    have hcoeff : (Real.toNNReal (A₁ * ω₁) : ℝ) = A₁ * ω₁ := by
      rw [Real.toNNReal_of_nonneg hK₁]
      rfl
    change _ ≤ (Real.toNNReal (A₁ * ω₁) : ℝ) * |x - y| at h
    rw [hcoeff] at h
    simpa [K₁] using h
  have hLip₂' (x y : ℝ) :
      |coordinateChangeClampedIntervalSine U.lower.2 U.upper.2 j.2 x -
        coordinateChangeClampedIntervalSine U.lower.2 U.upper.2 j.2 y| ≤
        K₂ * |x - y| := by
    have h := hLip₂.dist_le_mul x y
    rw [Real.dist_eq] at h
    have hcoeff : (Real.toNNReal (A₂ * ω₂) : ℝ) = A₂ * ω₂ := by
      rw [Real.toNNReal_of_nonneg hK₂]
      rfl
    change _ ≤ (Real.toNNReal (A₂ * ω₂) : ℝ) * |x - y| at h
    rw [hcoeff] at h
    simpa [K₂] using h
  have hbound₁ (x : ℝ) :
      |coordinateChangeClampedIntervalSine U.lower.1 U.upper.1 j.1 x| ≤ A₁ := by
    exact coordinateChangeClampedIntervalSine_abs_le U.lower.1 U.upper.1
      U.width_pos j.1 x
  have hbound₂ (x : ℝ) :
      |coordinateChangeClampedIntervalSine U.lower.2 U.upper.2 j.2 x| ≤ A₂ := by
    exact coordinateChangeClampedIntervalSine_abs_le U.lower.2 U.upper.2
      U.height_pos j.2 x
  have hroot₁ : ω₁ ≤ Real.sqrt (U.eigenvalue j) := by
    have heigen : U.eigenvalue j = ω₁ ^ 2 + ω₂ ^ 2 := by
      simp [CorrectionRectangle.eigenvalue, ω₁, ω₂]
    rw [← Real.sqrt_sq (le_of_lt hω₁)]
    apply Real.sqrt_le_sqrt
    rw [heigen]
    nlinarith [sq_nonneg ω₂]
  have hroot₂ : ω₂ ≤ Real.sqrt (U.eigenvalue j) := by
    have heigen : U.eigenvalue j = ω₁ ^ 2 + ω₂ ^ 2 := by
      simp [CorrectionRectangle.eigenvalue, ω₁, ω₂]
    rw [← Real.sqrt_sq (le_of_lt hω₂)]
    apply Real.sqrt_le_sqrt
    rw [heigen]
    nlinarith [sq_nonneg ω₁]
  have hfreq : ω₁ + ω₂ ≤
      ((U.upper.1 - U.lower.1) / Real.pi + 2) * Real.sqrt (U.eigenvalue j) := by
    have hsum : ω₁ + ω₂ ≤ 2 * Real.sqrt (U.eigenvalue j) := by linarith
    have hcoef : 2 ≤ (U.upper.1 - U.lower.1) / Real.pi + 2 := by
      have hwidth : 0 ≤ U.upper.1 - U.lower.1 := hwidth₁.le
      have hratio : 0 ≤ (U.upper.1 - U.lower.1) / Real.pi :=
        div_nonneg hwidth Real.pi_pos.le
      linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _))
  have hprodLip (x y : ℝ × ℝ) :
      |coordinateChangeRectangleZeroSineMode U j x -
        coordinateChangeRectangleZeroSineMode U j y| ≤
        coordinateChangeRectangleSineC1Constant U * Real.sqrt (U.eigenvalue j) *
          max (|x.1 - y.1|) (|x.2 - y.2|) := by
    have hsplit :
        coordinateChangeRectangleZeroSineMode U j x -
          coordinateChangeRectangleZeroSineMode U j y =
        (coordinateChangeClampedIntervalSine U.lower.1 U.upper.1 j.1 x.1 -
          coordinateChangeClampedIntervalSine U.lower.1 U.upper.1 j.1 y.1) *
            coordinateChangeClampedIntervalSine U.lower.2 U.upper.2 j.2 x.2 +
        coordinateChangeClampedIntervalSine U.lower.1 U.upper.1 j.1 y.1 *
          (coordinateChangeClampedIntervalSine U.lower.2 U.upper.2 j.2 x.2 -
            coordinateChangeClampedIntervalSine U.lower.2 U.upper.2 j.2 y.2) := by
      simp [coordinateChangeRectangleZeroSineMode]
      ring
    rw [hsplit]
    have hdx : 0 ≤ max (|x.1 - y.1|) (|x.2 - y.2|) :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    calc
      _ ≤ |(coordinateChangeClampedIntervalSine U.lower.1 U.upper.1 j.1 x.1 -
            coordinateChangeClampedIntervalSine U.lower.1 U.upper.1 j.1 y.1) *
              coordinateChangeClampedIntervalSine U.lower.2 U.upper.2 j.2 x.2| +
          |coordinateChangeClampedIntervalSine U.lower.1 U.upper.1 j.1 y.1 *
            (coordinateChangeClampedIntervalSine U.lower.2 U.upper.2 j.2 x.2 -
              coordinateChangeClampedIntervalSine U.lower.2 U.upper.2 j.2 y.2)| := abs_add_le _ _
      _ = |coordinateChangeClampedIntervalSine U.lower.1 U.upper.1 j.1 x.1 -
            coordinateChangeClampedIntervalSine U.lower.1 U.upper.1 j.1 y.1| *
          |coordinateChangeClampedIntervalSine U.lower.2 U.upper.2 j.2 x.2| +
          |coordinateChangeClampedIntervalSine U.lower.1 U.upper.1 j.1 y.1| *
          |coordinateChangeClampedIntervalSine U.lower.2 U.upper.2 j.2 x.2 -
            coordinateChangeClampedIntervalSine U.lower.2 U.upper.2 j.2 y.2| := by rw [abs_mul, abs_mul]
      _ ≤ (K₁ * |x.1 - y.1|) * A₂ + A₁ * (K₂ * |x.2 - y.2|) := by
        exact add_le_add
          (mul_le_mul (hLip₁' x.1 y.1) (hbound₂ x.2)
            (abs_nonneg _) (mul_nonneg hK₁ (abs_nonneg _)))
          (mul_le_mul (hbound₁ y.1) (hLip₂' x.2 y.2)
            (abs_nonneg _) hA₁)
      _ ≤ (K₁ * A₂ + A₁ * K₂) *
          max (|x.1 - y.1|) (|x.2 - y.2|) := by
        have h1 : |x.1 - y.1| ≤ max (|x.1 - y.1|) (|x.2 - y.2|) := le_max_left _ _
        have h2 : |x.2 - y.2| ≤ max (|x.1 - y.1|) (|x.2 - y.2|) := le_max_right _ _
        dsimp [K₁, K₂]
        nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hK₁ hA₂),
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hA₁ hK₂)]
      _ = A₁ * A₂ * (ω₁ + ω₂) * max (|x.1 - y.1|) (|x.2 - y.2|) := by
        dsimp [K₁, K₂]
        ring
      _ ≤ A₁ * A₂ * ((U.upper.1 - U.lower.1) / Real.pi + 2) *
          Real.sqrt (U.eigenvalue j) * max (|x.1 - y.1|) (|x.2 - y.2|) := by
        have h := mul_le_mul_of_nonneg_right hfreq hdx
        have hA := mul_le_mul_of_nonneg_left h (mul_nonneg hA₁ hA₂)
        nlinarith [hA]
      _ = _ := by
        simp [coordinateChangeRectangleSineC1Constant, A₁, A₂]
  apply LipschitzWith.of_dist_le'
  intro x y
  have hdist : dist x y = max (|x.1 - y.1|) (|x.2 - y.2|) := by
    rw [dist_eq_norm, Prod.norm_def]
    simp [Real.norm_eq_abs, max_comm]
  rw [Real.dist_eq, hdist]
  have hnonneg : 0 ≤ coordinateChangeRectangleSineC1Constant U *
      Real.sqrt (U.eigenvalue j) := by
    apply mul_nonneg
    · dsimp [coordinateChangeRectangleSineC1Constant]
      positivity
    · exact Real.sqrt_nonneg _
  simpa [Real.toNNReal_of_nonneg hnonneg] using hprodLip x y

/-- Continuity and compact support of the zero-extended mode. -/
theorem coordinateChangeRectangleZeroSineMode_continuous_hasCompactSupport
    (U : CorrectionRectangle) (j : ℕ × ℕ) :
    Continuous (coordinateChangeRectangleZeroSineMode U j) ∧
      HasCompactSupport (coordinateChangeRectangleZeroSineMode U j) := by
  have hLip := coordinateChangeRectangleZeroSineMode_lipschitz U j
  constructor
  · exact hLip.continuous
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc)
    apply Function.support_subset_iff'.mpr
    intro x hx
    rcases not_and_or.mp hx with hx₁ | hx₂
    · have hnot : x.1 ∉ Set.Ioc U.lower.1 U.upper.1 := by
        intro hmem
        exact hx₁ ⟨le_of_lt hmem.1, hmem.2⟩
      simp [coordinateChangeRectangleZeroSineMode,
        coordinateChangeClampedIntervalSine_eq_zero_of_not_mem_Ioc
          U.lower.1 U.upper.1 j.1 U.width_pos x.1 hnot]
    · have hnot : x.2 ∉ Set.Ioc U.lower.2 U.upper.2 := by
        intro hmem
        exact hx₂ ⟨le_of_lt hmem.1, hmem.2⟩
      simp [coordinateChangeRectangleZeroSineMode,
        coordinateChangeClampedIntervalSine_eq_zero_of_not_mem_Ioc
          U.lower.2 U.upper.2 j.2 U.height_pos x.2 hnot]

/-! ### HELPER Statement — zero-extended sine representatives

`coordinateChangeRectangleZeroSineMode_lipschitz` states, verbatim:

```lean
theorem coordinateChangeRectangleZeroSineMode_lipschitz
 (U: CorrectionRectangle) (j: ℕ × ℕ):
 LipschitzWith (Real.toNNReal
 (coordinateChangeRectangleSineC1Constant U * Real.sqrt (U.eigenvalue j)))
 (coordinateChangeRectangleZeroSineMode U j)
```

- `U` is the fixed local rectangle and `j` indexes its Dirichlet product-sine basis.
- The conclusion is a global Lipschitz bound for the zero extension, with the source-required
 rectangle constant times `sqrt(λ_j)`.
- `coordinateChangeRectangleZeroSineMode_continuous_hasCompactSupport` adds continuity and
 compact support; `coordinateChangeRectangleZeroSineMode_eq_indicator` identifies the mode with
 the zero-extended source sine eigenfunction.
- Source: §6.1 [`sec:quantitative-coordinate-change`]; proof.
-/

end TiltedIsing.Impl.Transfer

end
