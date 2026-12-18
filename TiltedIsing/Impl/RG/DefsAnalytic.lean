-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TiltedIsing.Impl.Grassmann.ExpAdd
public import TiltedIsing.Impl.RG.DefsCore

import Mathlib.Tactic

/-!
# Shells, free weights, and RG source conventions
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators
open scoped ContDiff

/-- Momentum radii are nonnegative. -/
theorem momentumNorm_nonneg (q : ℝ × ℝ) : 0 ≤ momentumNorm q :=
  Real.sqrt_nonneg _

/-- The Gevrey-2 condition in two real momentum variables: smoothness and a uniform bound
`C R^n (n!)^2` on every iterated Fréchet derivative (§5.4.1 [`sec:infrared-scales`]). -/
def IsGevreyTwo {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) : Prop :=
  ContDiff ℝ ∞ f ∧ ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
    ∀ n q, ‖iteratedFDeriv ℝ n f q‖ ≤ C * R ^ n * (Nat.factorial n : ℝ) ^ 2

/-- Periodicity with period `2π` in both momentum coordinates (§5.4.1 [`sec:infrared-scales`]). -/
def IsMomentumPeriodic (D : ℝ × ℝ → ℂ) : Prop :=
  ∀ (q : ℝ × ℝ) (m n : ℤ), D (q + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) = D q

/-- Euclidean distance on the momentum torus, defined by minimizing over period translates
(§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def momentumTorusDistance (q p : ℝ × ℝ) : ℝ :=
  sInf {r : ℝ | ∃ m n : ℤ,
    r = momentumNorm (q.1 - p.1 - 2 * Real.pi * (m : ℝ),
      q.2 - p.2 - 2 * Real.pi * (n : ℝ))}

/-! ### `sec:infrared-scales#shell-setup`, §5.4.1 [`sec:infrared-scales`] -/

/-- The source dispersion data before choosing the infrared chart scale. These are the actual
inputs at §5.4.1 [`sec:infrared-scales`]: periodic Gevrey regularity, two distinct simple zeros, and invertible
real differentials. -/
structure ShellDispersionData where
  D : (ℝ × ℝ) → ℂ
  p : Fin 2 → ℝ × ℝ
  differential : Fin 2 → (ℝ × ℝ →L[ℝ] ℂ)
  D_periodic : IsMomentumPeriodic D
  D_gevreyTwo : IsGevreyTwo D
  p_ne : p 0 ≠ p 1
  zero : ∀ (flavor : Fin 2), D (p flavor) = 0
  hasDifferential : ∀ (flavor : Fin 2), HasFDerivAt D (differential flavor) (p flavor)
  differential_bijective : ∀ (flavor : Fin 2), Function.Bijective (differential flavor)

/-- A simple zero of source dispersion data has nonlinear and linear lower bounds in a
neighborhood. This packages the inverse-differential estimate and differentiability argument
used to choose the chart radius at §5.4.1 [`sec:infrared-scales`]. -/
theorem shellLocalLowerBounds_exists (B : ShellDispersionData) (flavor : Fin 2) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ q ∈ Metric.ball (0 : ℝ × ℝ) r,
      c * momentumNorm q ≤ ‖B.D (B.p flavor + q)‖ ∧
        c * momentumNorm q ≤ ‖B.differential flavor q‖ := by
  let f : (ℝ × ℝ) → ℂ := fun q => B.D (B.p flavor + q)
  have hderiv : HasFDerivAt f (B.differential flavor) (0 : ℝ × ℝ) := by
    exact (hasFDerivAt_comp_add_left (B.p flavor)).2 (by simpa using B.hasDifferential flavor)
  have hinj : Function.Injective (B.differential flavor) :=
    (B.differential_bijective flavor).1
  obtain ⟨r, c₀, hr, hc₀, hbound⟩ :=
    hasFDerivAt_local_linear_lower f (B.differential flavor) hderiv hinj
  have hzero : f 0 = 0 := by simpa [f] using B.zero flavor
  let c : ℝ := c₀ / Real.sqrt 2
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨r, c, hr, hc, ?_⟩
  intro q hq
  have hscale : c * momentumNorm q ≤ c₀ * ‖q‖ := by
    have hdiv : momentumNorm q / Real.sqrt 2 ≤ ‖q‖ :=
      (div_le_iff₀ hsqrt).2 (by
        simpa [mul_comm] using momentumNorm_le_sqrt_two_mul_productNorm q)
    have hc₀' : 0 ≤ c₀ := le_of_lt hc₀
    have heq : c * momentumNorm q = c₀ * (momentumNorm q / Real.sqrt 2) := by
      dsimp [c]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hdiv hc₀'
  have hnonlinear : c₀ * ‖q‖ ≤ ‖B.D (B.p flavor + q)‖ := by
    simpa [f, hzero] using (hbound q hq).1
  constructor
  · exact hscale.trans hnonlinear
  · exact hscale.trans (hbound q hq).2

/- The admissible-radius predicate and the two bounded supremum sets below make the selected
radius canonical. The cap `r ≤ 1` is part of the radius set: without it the set is unbounded,
and its real `sSup` would not encode the local scale. -/

/-- A radius is admissible when both simple-zero lower bounds hold on its open ball. -/
def ShellLocalRadiusAdmissible (B : ShellDispersionData) (flavor : Fin 2)
    (r : ℝ) : Prop :=
  0 < r ∧ ∃ c : ℝ, 0 < c ∧
    ∀ q ∈ Metric.ball (0 : ℝ × ℝ) r,
      c * momentumNorm q ≤ ‖B.D (B.p flavor + q)‖ ∧
        c * momentumNorm q ≤ ‖B.differential flavor q‖

/-- The downward-closed set of admissible local radii, capped at one. -/
def shellLocalRadiusSet (B : ShellDispersionData) (flavor : Fin 2) : Set ℝ :=
  {r | ShellLocalRadiusAdmissible B flavor r ∧ r ≤ 1}

/-- The canonical local lower-bound radius, half the capped supremum of admissible radii. -/
noncomputable def shellLocalRadius (B : ShellDispersionData) (flavor : Fin 2) : ℝ :=
  sSup (shellLocalRadiusSet B flavor) / 2

/-- The bounded set of constants valid on the selected half-supremum radius. -/
def shellLocalConstantSet (B : ShellDispersionData) (flavor : Fin 2) : Set ℝ :=
  {c | 0 < c ∧ c ≤ 1 ∧
    ∀ q ∈ Metric.ball (0 : ℝ × ℝ) (shellLocalRadius B flavor),
      c * momentumNorm q ≤ ‖B.D (B.p flavor + q)‖ ∧
        c * momentumNorm q ≤ ‖B.differential flavor q‖}

/-- The canonical positive lower-bound constant on `shellLocalRadius`, half the supremum of
all valid constants capped at one. -/
noncomputable def shellLocalConstant (B : ShellDispersionData) (flavor : Fin 2) : ℝ :=
  sSup (shellLocalConstantSet B flavor) / 2

private theorem shellLocalRadiusSet_nonempty (B : ShellDispersionData) (flavor : Fin 2) :
    (shellLocalRadiusSet B flavor).Nonempty := by
  obtain ⟨r, c, hr, hc, hbound⟩ := shellLocalLowerBounds_exists B flavor
  let r' := min r 1
  have hr' : 0 < r' := lt_min hr (by norm_num)
  have hle : r' ≤ r := min_le_left _ _
  refine ⟨r', ?_⟩
  refine ⟨⟨hr', c, hc, ?_⟩, min_le_right _ _⟩
  intro q hq
  exact hbound q ((Metric.ball_subset_ball hle) hq)

private theorem shellLocalRadiusSet_bddAbove (B : ShellDispersionData)
    (flavor : Fin 2) : BddAbove (shellLocalRadiusSet B flavor) := by
  refine ⟨1, ?_⟩
  intro r hr
  exact hr.2

/-- The new canonical radius is positive. -/
theorem shellLocalRadius_pos (B : ShellDispersionData) (flavor : Fin 2) :
    0 < shellLocalRadius B flavor := by
  obtain ⟨r, hr⟩ := shellLocalRadiusSet_nonempty B flavor
  have hrpos : 0 < r := hr.1.1
  have hrle : r ≤ sSup (shellLocalRadiusSet B flavor) :=
    le_csSup (shellLocalRadiusSet_bddAbove B flavor) hr
  unfold shellLocalRadius
  linarith

/-- A strict larger admissible radius witnesses lower bounds on the canonical half-radius. -/
private theorem shellLocalRadius_has_lower_bounds (B : ShellDispersionData)
    (flavor : Fin 2) :
    ∃ c : ℝ, 0 < c ∧
      ∀ q ∈ Metric.ball (0 : ℝ × ℝ) (shellLocalRadius B flavor),
        c * momentumNorm q ≤ ‖B.D (B.p flavor + q)‖ ∧
          c * momentumNorm q ≤ ‖B.differential flavor q‖ := by
  let S := shellLocalRadiusSet B flavor
  have hSnonempty : S.Nonempty := shellLocalRadiusSet_nonempty B flavor
  have hSbdd : BddAbove S := shellLocalRadiusSet_bddAbove B flavor
  have hRpos : 0 < sSup S := by
    obtain ⟨r, hr⟩ := hSnonempty
    have hrle : r ≤ sSup S := le_csSup hSbdd hr
    exact lt_of_lt_of_le hr.1.1 hrle
  have hhalf : sSup S / 2 < sSup S := by linarith
  obtain ⟨r, hrS, hhalfR⟩ := (lt_csSup_iff hSbdd hSnonempty).mp hhalf
  rcases hrS.1 with ⟨hrpos, c, hc, hbound⟩
  have hball : Metric.ball (0 : ℝ × ℝ) (shellLocalRadius B flavor) ⊆
      Metric.ball (0 : ℝ × ℝ) r := by
    apply Metric.ball_subset_ball
    simpa [shellLocalRadius, S] using (le_of_lt hhalfR)
  exact ⟨c, hc, fun q hq => hbound q (hball hq)⟩

private theorem shellLocalConstantSet_nonempty (B : ShellDispersionData)
    (flavor : Fin 2) : (shellLocalConstantSet B flavor).Nonempty := by
  obtain ⟨c, hc, hbound⟩ := shellLocalRadius_has_lower_bounds B flavor
  let c' := min c 1
  have hc' : 0 < c' := lt_min hc (by norm_num)
  refine ⟨c', ⟨hc', min_le_right _ _, ?_⟩⟩
  intro q hq
  have hnorm : 0 ≤ momentumNorm q := momentumNorm_nonneg q
  have hmul : c' * momentumNorm q ≤ c * momentumNorm q :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hnorm
  exact ⟨hmul.trans (hbound q hq).1, hmul.trans (hbound q hq).2⟩

private theorem shellLocalConstantSet_bddAbove (B : ShellDispersionData)
    (flavor : Fin 2) : BddAbove (shellLocalConstantSet B flavor) := by
  refine ⟨1, ?_⟩
  intro c hc
  exact hc.2.1

/-- The canonical local radius and constant satisfy the simple-zero estimates. -/
theorem shellLocalRadius_spec (B : ShellDispersionData) (flavor : Fin 2) :
    0 < shellLocalRadius B flavor ∧ 0 < shellLocalConstant B flavor ∧
      ∀ q ∈ Metric.ball (0 : ℝ × ℝ) (shellLocalRadius B flavor),
        shellLocalConstant B flavor * momentumNorm q ≤ ‖B.D (B.p flavor + q)‖ ∧
          shellLocalConstant B flavor * momentumNorm q ≤ ‖B.differential flavor q‖ := by
  have hR := shellLocalRadius_pos B flavor
  have hCnonempty := shellLocalConstantSet_nonempty B flavor
  have hCbdd := shellLocalConstantSet_bddAbove B flavor
  obtain ⟨c, hc⟩ := hCnonempty
  have hcle : c ≤ sSup (shellLocalConstantSet B flavor) := le_csSup hCbdd hc
  have hSupPos : 0 < sSup (shellLocalConstantSet B flavor) := lt_of_lt_of_le hc.1 hcle
  have hhalf : sSup (shellLocalConstantSet B flavor) / 2 <
      sSup (shellLocalConstantSet B flavor) := by linarith
  obtain ⟨c', hc'mem, hQlt⟩ :=
    (lt_csSup_iff hCbdd (shellLocalConstantSet_nonempty B flavor)).mp hhalf
  have hCpos : 0 < shellLocalConstant B flavor := by
    unfold shellLocalConstant
    linarith
  refine ⟨hR, hCpos, ?_⟩
  intro q hq
  have hC'ge : shellLocalConstant B flavor ≤ c' := by
    simpa [shellLocalConstant] using le_of_lt hQlt
  have hnorm : 0 ≤ momentumNorm q := momentumNorm_nonneg q
  have hmul : shellLocalConstant B flavor * momentumNorm q ≤ c' * momentumNorm q :=
    mul_le_mul_of_nonneg_right hC'ge hnorm
  exact ⟨hmul.trans (hc'mem.2.2 q hq).1, hmul.trans (hc'mem.2.2 q hq).2⟩

/-- A common simple-zero lower bound over a parameter family gives a common canonical chart
radius. The resulting bound is `min 1 r₀ / 2`, even though each local radius is defined by its
own supremum (§5.4.1 [`sec:infrared-scales`]). -/
theorem shellLocalRadius_ge_half_min_one_of_uniform_lower_bounds
    {ι : Type*} (B : ι → ShellDispersionData) (r₀ c₀ : ℝ)
    (hr₀ : 0 < r₀) (hc₀ : 0 < c₀)
    (hbound : ∀ i flavor q, q ∈ Metric.ball (0 : ℝ × ℝ) r₀ →
      c₀ * momentumNorm q ≤ ‖(B i).D ((B i).p flavor + q)‖ ∧
        c₀ * momentumNorm q ≤ ‖(B i).differential flavor q‖)
    (i : ι) (flavor : Fin 2) :
    min 1 r₀ / 2 ≤ shellLocalRadius (B i) flavor := by
  let r := min 1 r₀
  have hr : 0 < r := lt_min (by norm_num) hr₀
  have hrle1 : r ≤ 1 := min_le_left _ _
  have hrler₀ : r ≤ r₀ := min_le_right _ _
  have hmem : r ∈ shellLocalRadiusSet (B i) flavor := by
    refine ⟨⟨hr, c₀, hc₀, ?_⟩, hrle1⟩
    intro q hq
    exact hbound i flavor q ((Metric.ball_subset_ball hrler₀) hq)
  have hle : r ≤ sSup (shellLocalRadiusSet (B i) flavor) :=
    le_csSup (shellLocalRadiusSet_bddAbove (B i) flavor) hmem
  unfold shellLocalRadius
  dsimp [r] at hle ⊢
  linarith

/-- A datum for the source shell construction. The chart scale is a choice smaller than the
neighborhoods proved from the simple-zero data; no local lower-bound estimate is assumed as a
field (§5.4.1 [`sec:infrared-scales`]). -/
structure InfraredShellData extends ShellDispersionData where
  dStar : {x : ℝ // 0 < x}
  chi : (ℝ × ℝ) → ℝ
  chart_radius : 4 * dStar.1 < Real.pi
  dStar_small : ∀ flavor, 4 * dStar.1 < shellLocalRadius toShellDispersionData flavor
  zero_separation : 8 * dStar.1 <
    momentumTorusDistance (p 0) (p 1)
  chi_gevreyTwo : IsGevreyTwo chi
  chi_even : ∀ q, chi (-q) = chi q
  chi_radial : ∀ q r, momentumNorm q = momentumNorm r → chi q = chi r
  chi_antitone : ∀ q r, momentumNorm q ≤ momentumNorm r → chi r ≤ chi q
  chi_one : ∀ q, momentumNorm q ≤ 1 → chi q = 1
  chi_zero : ∀ q, 2 ≤ momentumNorm q → chi q = 0

/-- The dyadic momentum scale `s_j=d_* 2^{-j}` in §5.4.1 [`sec:infrared-scales`]. -/
noncomputable def infraredScale (D : InfraredShellData) (j : ℕ) : ℝ :=
  D.dStar.1 / (2 : ℝ) ^ j

/-- The local dispersion `D_ω(q)=D(p^ω+q)` in §5.4.1 [`sec:infrared-scales`]. -/
noncomputable def localDispersion (D : InfraredShellData) (flavor : Fin 2)
    (q : ℝ × ℝ) : ℂ := D.D (D.p flavor + q)

/-- The linearized dispersion `L_ω(q)=∇D(p^ω)·q` in §5.4.1 [`sec:infrared-scales`]. -/
noncomputable def linearDispersion (D : InfraredShellData) (flavor : Fin 2)
    (q : ℝ × ℝ) : ℂ := D.differential flavor q

/-- The shell cutoff `f_j(q)=χ(q/s_j)-χ(q/s_{j+1})` in §5.4.1 [`sec:infrared-scales`]. -/
noncomputable def infraredShellCutoff (D : InfraredShellData) (j : ℕ)
    (q : ℝ × ℝ) : ℝ :=
  D.chi (q.1 * (infraredScale D j)⁻¹, q.2 * (infraredScale D j)⁻¹) -
    D.chi (q.1 * (infraredScale D (j + 1))⁻¹, q.2 * (infraredScale D (j + 1))⁻¹)

/-- Consecutive infrared scales satisfy `s_{j+1}=s_j/2`, by the definition in §5.4.1 [`sec:infrared-scales`]. -/
theorem infraredScale_succ (D : InfraredShellData) (j : ℕ) :
    infraredScale D (j + 1) = infraredScale D j / 2 := by
  simp [infraredScale, pow_succ]
  ring

/-- Scaling both momentum coordinates by a positive scalar scales the Euclidean momentum
radius by the reciprocal scalar. -/
theorem momentumNorm_div (q : ℝ × ℝ) (s : ℝ) (hs : 0 < s) :
    momentumNorm (q.1 / s, q.2 / s) = momentumNorm q / s := by
  unfold momentumNorm
  have hsq : (q.1 / s) ^ 2 + (q.2 / s) ^ 2 =
      (q.1 ^ 2 + q.2 ^ 2) / s ^ 2 := by field_simp
  have hqnonneg : 0 ≤ q.1 ^ 2 + q.2 ^ 2 := by positivity
  rw [hsq, Real.sqrt_div hqnonneg, Real.sqrt_sq_eq_abs, abs_of_pos hs]

/-- Below the inner shell radius the two cutoffs are both one. -/
theorem infraredShellCutoff_eq_zero_below (D : InfraredShellData) (j : ℕ)
    (q : ℝ × ℝ) (hq : momentumNorm q < infraredScale D (j + 1)) :
    infraredShellCutoff D j q = 0 := by
  have hs0 : 0 < infraredScale D j := by
    simp [infraredScale, D.dStar.property]
  have hs1 : 0 < infraredScale D (j + 1) := by
    simp [infraredScale, D.dStar.property]
  have hratio := infraredScale_succ D j
  rw [infraredShellCutoff]
  have hnorm0 : momentumNorm
      (q.1 / infraredScale D j, q.2 / infraredScale D j) < 1 := by
    rw [momentumNorm_div q _ hs0]
    rw [hratio] at hq
    rw [div_lt_iff₀ hs0]
    nlinarith
  have hnorm1 : momentumNorm
      (q.1 / infraredScale D (j + 1), q.2 / infraredScale D (j + 1)) < 1 := by
    rw [momentumNorm_div q _ hs1]
    exact (div_lt_one hs1).2 hq
  have hnorm0_le : momentumNorm
      (q.1 / infraredScale D j, q.2 / infraredScale D j) ≤ 1 := le_of_lt hnorm0
  have hnorm1_le : momentumNorm
      (q.1 / infraredScale D (j + 1), q.2 / infraredScale D (j + 1)) ≤ 1 := le_of_lt hnorm1
  have hchi0 : D.chi
      (q.1 * (infraredScale D j)⁻¹, q.2 * (infraredScale D j)⁻¹) = 1 := by
    simpa [div_eq_mul_inv] using D.chi_one
      (q.1 / infraredScale D j, q.2 / infraredScale D j) hnorm0_le
  have hchi1 : D.chi
      (q.1 * (infraredScale D (j + 1))⁻¹,
        q.2 * (infraredScale D (j + 1))⁻¹) = 1 := by
    simpa [div_eq_mul_inv] using D.chi_one
      (q.1 / infraredScale D (j + 1), q.2 / infraredScale D (j + 1)) hnorm1_le
  rw [hchi0, hchi1]
  ring

/-- Above the outer shell radius both cutoffs vanish. -/
theorem infraredShellCutoff_eq_zero_above (D : InfraredShellData) (j : ℕ)
    (q : ℝ × ℝ) (hq : 2 * infraredScale D j < momentumNorm q) :
    infraredShellCutoff D j q = 0 := by
  have hs0 : 0 < infraredScale D j := by
    simp [infraredScale, D.dStar.property]
  have hs1 : 0 < infraredScale D (j + 1) := by
    simp [infraredScale, D.dStar.property]
  have hratio := infraredScale_succ D j
  rw [infraredShellCutoff]
  have hnorm0 : 2 < momentumNorm
      (q.1 / infraredScale D j, q.2 / infraredScale D j) := by
    rw [momentumNorm_div q _ hs0]
    exact (lt_div_iff₀ hs0).2 hq
  have hnorm1 : 2 < momentumNorm
      (q.1 / infraredScale D (j + 1), q.2 / infraredScale D (j + 1)) := by
    rw [momentumNorm_div q _ hs1]
    rw [hratio]
    have htwice : 2 * infraredScale D j < momentumNorm q := hq
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith
  have hchi0 : D.chi
      (q.1 * (infraredScale D j)⁻¹, q.2 * (infraredScale D j)⁻¹) = 0 := by
    simpa [div_eq_mul_inv] using D.chi_zero
      (q.1 / infraredScale D j, q.2 / infraredScale D j) (le_of_lt hnorm0)
  have hchi1 : D.chi
      (q.1 * (infraredScale D (j + 1))⁻¹,
        q.2 * (infraredScale D (j + 1))⁻¹) = 0 := by
    simpa [div_eq_mul_inv] using D.chi_zero
      (q.1 / infraredScale D (j + 1), q.2 / infraredScale D (j + 1))
      (le_of_lt hnorm1)
  rw [hchi0, hchi1]
  ring

/-- The nonzero support of `f_j` lies in the source shell window
`s_{j+1} ≤ |q| ≤ 2s_j = [s_j/2,2s_j]` (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredShellCutoff_ne_zero_implies_window (D : InfraredShellData) (j : ℕ)
    (q : ℝ × ℝ) (hf : infraredShellCutoff D j q ≠ 0) :
    infraredScale D (j + 1) ≤ momentumNorm q ∧
      momentumNorm q ≤ 2 * infraredScale D j := by
  constructor
  · by_contra h
    have hlt : momentumNorm q < infraredScale D (j + 1) := by
      exact lt_of_not_ge h
    exact hf (infraredShellCutoff_eq_zero_below D j q hlt)
  · by_contra h
    have hlt : 2 * infraredScale D j < momentumNorm q := by
      exact lt_of_not_ge h
    exact hf (infraredShellCutoff_eq_zero_above D j q hlt)

/-- The topological support of `f_j` lies in the closed source shell window
`[s_j/2,2s_j]` (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredShellCutoff_tsupport_subset_window (D : InfraredShellData) (j : ℕ) :
    tsupport (infraredShellCutoff D j) ⊆
      {q | infraredScale D (j + 1) ≤ momentumNorm q ∧
        momentumNorm q ≤ 2 * infraredScale D j} := by
  have hcont : Continuous momentumNorm := by fun_prop [momentumNorm]
  have hclosed : IsClosed
      (momentumNorm ⁻¹' Set.Icc (infraredScale D (j + 1))
        (2 * infraredScale D j)) := isClosed_Icc.preimage hcont
  change closure {q : ℝ × ℝ | infraredShellCutoff D j q ≠ 0} ⊆
    momentumNorm ⁻¹' Set.Icc (infraredScale D (j + 1))
      (2 * infraredScale D j)
  refine closure_minimal ?_ hclosed
  intro q hq
  exact (infraredShellCutoff_ne_zero_implies_window D j q hq)

/-- In the chosen radius-`4d_*` charts, both the nonlinear and linear dispersions have the
source lower bound, with one positive constant uniform over the two zeros (§5.4.1 [`sec:infrared-scales`]).
This derives the estimates from the invertible differentials and the chosen chart radius. -/
theorem local_and_linear_dispersion_lower_bound (D : InfraredShellData)
    : ∃ c : {x : ℝ // 0 < x},
      ∀ (flavor : Fin 2) (q : ℝ × ℝ), momentumNorm q ≤ 4 * D.dStar.1 →
        c.1 * momentumNorm q ≤ ‖localDispersion D flavor q‖ ∧
          c.1 * momentumNorm q ≤ ‖linearDispersion D flavor q‖ := by
  let cVal : ℝ := min
    (shellLocalConstant D.toShellDispersionData 0)
    (shellLocalConstant D.toShellDispersionData 1)
  have hspec0 := shellLocalRadius_spec D.toShellDispersionData 0
  have hspec1 := shellLocalRadius_spec D.toShellDispersionData 1
  have hcVal : 0 < cVal := by
    dsimp [cVal]
    exact lt_min hspec0.2.1 hspec1.2.1
  refine ⟨⟨cVal, hcVal⟩, ?_⟩
  intro flavor q hq
  have hspec := shellLocalRadius_spec D.toShellDispersionData flavor
  have hball : q ∈ Metric.ball (0 : ℝ × ℝ)
      (shellLocalRadius D.toShellDispersionData flavor) := by
    have hsmall : momentumNorm q < shellLocalRadius D.toShellDispersionData flavor :=
      lt_of_le_of_lt hq (D.dStar_small flavor)
    have hnorm : ‖q‖ < shellLocalRadius D.toShellDispersionData flavor :=
      lt_of_le_of_lt (momentumProductNorm_le q) hsmall
    simpa [Metric.mem_ball, dist_eq_norm] using hnorm
  have hcLE : cVal ≤ shellLocalConstant D.toShellDispersionData flavor := by
    fin_cases flavor <;> simp [cVal]
  have hn : 0 ≤ momentumNorm q := momentumNorm_nonneg q
  have hbound := hspec.2.2 q hball
  constructor
  · exact (mul_le_mul_of_nonneg_right hcLE hn).trans hbound.1
  · exact (mul_le_mul_of_nonneg_right hcLE hn).trans hbound.2

/-- Finite telescoping of the shell cutoffs. This is the finite partial-sum form of the
decomposition stated for nonzero momentum in §5.4.1 [`sec:infrared-scales`]. -/
theorem infraredShellCutoff_sum_range (D : InfraredShellData) (q : ℝ × ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, infraredShellCutoff D j q) =
      D.chi (q.1 * (infraredScale D 0)⁻¹, q.2 * (infraredScale D 0)⁻¹) -
        D.chi (q.1 * (infraredScale D n)⁻¹, q.2 * (infraredScale D n)⁻¹) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      rw [ih]
      simp only [infraredShellCutoff]
      ring

/-! ### `lem:all-order-reference-sampling#cutoff-identification`, §5.4.1 [`sec:infrared-scales`] -/

/-- The real coordinate change from the linearized dispersion, with the determinant
normalization used by the reference radial cutoff (§5.4.1 [`sec:infrared-scales`]). The determinant is
computed in the standard basis of `ℝ × ℝ`. -/
structure AdaptedCutoffConvention where
  A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)
  delta : ℝ
  delta_eq : delta = (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2
  delta_pos : 0 < delta
  A_bijective : Function.Bijective A
  s0 : {x : ℝ // 0 < x}
  chi : (ℝ × ℝ) → ℝ
  chi_gevreyTwo : IsGevreyTwo chi
  chi_even : ∀ q, chi (-q) = chi q
  chi_radial : ∀ q r, momentumNorm q = momentumNorm r → chi q = chi r
  chi_antitone : ∀ q r, momentumNorm q ≤ momentumNorm r → chi r ≤ chi q
  chi_one : ∀ q, momentumNorm q ≤ 1 → chi q = 1
  chi_zero : ∀ q, 2 ≤ momentumNorm q → chi q = 0

/-- The reference matrix norm `|M⁻¹q|=|Aq|/√Δ` in §5.4.1 [`sec:infrared-scales`]. -/
noncomputable def adaptedReferenceRadius (C : AdaptedCutoffConvention)
    (q : ℝ × ℝ) : ℝ := momentumNorm (C.A q) / Real.sqrt C.delta

/-- The scalar radial profile `barχ(r)=χ(√Δ r/s₀)` from §5.4.1 [`sec:infrared-scales`]. -/
noncomputable def adaptedReferenceProfile (C : AdaptedCutoffConvention) (r : ℝ) : ℝ :=
  C.chi (Real.sqrt C.delta * r / C.s0.1, 0)

/-- Inner transition radius of the adapted scalar profile, `s₀/√Δ` (§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def adaptedCutoffInnerRadius (C : AdaptedCutoffConvention) : ℝ :=
  C.s0.1 / Real.sqrt C.delta

/-- Outer transition radius `c₀=2s₀/√Δ` of the adapted scalar profile
(§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def adaptedCutoffOuterRadius (C : AdaptedCutoffConvention) : ℝ :=
  2 * C.s0.1 / Real.sqrt C.delta

/-- The adapted profile is one on the source inner plateau through radius `c₀/2`
(§5.4.1 [`sec:infrared-scales`]). -/
theorem adaptedReferenceProfile_eq_one_of_le_innerRadius
    (C : AdaptedCutoffConvention) {r : ℝ} (hr : 0 ≤ r)
    (h : r ≤ adaptedCutoffInnerRadius C) : adaptedReferenceProfile C r = 1 := by
  have hsqrt : 0 < Real.sqrt C.delta := Real.sqrt_pos.2 C.delta_pos
  have hinner : r ≤ C.s0.1 / Real.sqrt C.delta := by
    simpa [adaptedCutoffInnerRadius] using h
  have hscaled : Real.sqrt C.delta * r / C.s0.1 ≤ 1 := by
    apply (div_le_iff₀ C.s0.property).2
    have h' : r * Real.sqrt C.delta ≤ C.s0.1 := by
      exact (le_div_iff₀ hsqrt).1 hinner
    nlinarith
  have hnorm : momentumNorm (Real.sqrt C.delta * r / C.s0.1, 0) ≤ 1 := by
    have harg : 0 ≤ Real.sqrt C.delta * r / C.s0.1 :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hr) C.s0.property.le
    rw [show momentumNorm (Real.sqrt C.delta * r / C.s0.1, 0) =
      |Real.sqrt C.delta * r / C.s0.1| by
        simp [momentumNorm, Real.sqrt_sq_eq_abs], abs_of_nonneg harg]
    exact hscaled
  exact C.chi_one _ hnorm

/-- The adapted profile vanishes at and beyond its source outer transition radius `c₀`
(§5.4.1 [`sec:infrared-scales`]). -/
theorem adaptedReferenceProfile_eq_zero_of_outerRadius_le
    (C : AdaptedCutoffConvention) {r : ℝ}
    (h : adaptedCutoffOuterRadius C ≤ r) : adaptedReferenceProfile C r = 0 := by
  have hsqrt : 0 < Real.sqrt C.delta := Real.sqrt_pos.2 C.delta_pos
  have houter : 2 * C.s0.1 / Real.sqrt C.delta ≤ r := by
    simpa [adaptedCutoffOuterRadius] using h
  have hscaled : 2 ≤ Real.sqrt C.delta * r / C.s0.1 := by
    apply (le_div_iff₀ C.s0.property).2
    have h' : 2 * C.s0.1 ≤ r * Real.sqrt C.delta := by
      exact (div_le_iff₀ hsqrt).1 houter
    nlinarith
  have hnorm : 2 ≤ momentumNorm (Real.sqrt C.delta * r / C.s0.1, 0) := by
    have harg : 0 ≤ Real.sqrt C.delta * r / C.s0.1 := by linarith
    rw [show momentumNorm (Real.sqrt C.delta * r / C.s0.1, 0) =
      |Real.sqrt C.delta * r / C.s0.1| by
        simp [momentumNorm, Real.sqrt_sq_eq_abs], abs_of_nonneg harg]
    exact hscaled
  exact C.chi_zero _ hnorm

/-- The source outer radius is twice the inner transition radius, `c₀=2(s₀/√Δ)`
(§5.4.1 [`sec:infrared-scales`]). -/
theorem adaptedCutoffOuterRadius_eq_two_mul_innerRadius (C : AdaptedCutoffConvention) :
    adaptedCutoffOuterRadius C = 2 * adaptedCutoffInnerRadius C := by
  simp only [adaptedCutoffOuterRadius, adaptedCutoffInnerRadius]
  ring

/-- The reference profile at `h=-j`, using the scale shift in §5.4.1 [`sec:infrared-scales`]. -/
noncomputable def adaptedReferenceCutoff (C : AdaptedCutoffConvention) (j : ℕ)
    (q : ℝ × ℝ) : ℝ :=
  adaptedReferenceProfile C ((2 : ℝ) ^ j * adaptedReferenceRadius C q)

/-- The same cutoff in the dispersion coordinates is `χ(Aq/s_j)`, exactly as in
§5.4.1 [`sec:infrared-scales`]. -/
noncomputable def adaptedDispersionCutoff (C : AdaptedCutoffConvention) (j : ℕ)
    (q : ℝ × ℝ) : ℝ :=
  C.chi ((C.A q).1 / (C.s0.1 / (2 : ℝ) ^ j),
    (C.A q).2 / (C.s0.1 / (2 : ℝ) ^ j))

/-- The reference radial profile agrees with the adapted dispersion cutoff after the
coordinate change and scale shift `h=-j` (§5.4.1 [`sec:infrared-scales`]). -/
theorem adaptedReferenceCutoff_eq_adaptedDispersionCutoff
    (C : AdaptedCutoffConvention) (j : ℕ) (q : ℝ × ℝ) :
    adaptedReferenceCutoff C j q = adaptedDispersionCutoff C j q := by
  have hpow : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) _
  have hs : 0 < C.s0.1 / (2 : ℝ) ^ j := div_pos C.s0.property hpow
  have hdelta : 0 < Real.sqrt C.delta := Real.sqrt_pos.2 C.delta_pos
  have hscale :
      Real.sqrt C.delta * ((2 : ℝ) ^ j *
        (momentumNorm (C.A q) / Real.sqrt C.delta)) / C.s0.1 =
        momentumNorm (C.A q) / (C.s0.1 / (2 : ℝ) ^ j) := by
    field_simp [ne_of_gt hdelta, ne_of_gt C.s0.property]
    <;> ring
  rw [adaptedReferenceCutoff, adaptedReferenceProfile, adaptedReferenceRadius,
    adaptedDispersionCutoff, hscale]
  apply C.chi_radial
  have hleft : momentumNorm (momentumNorm (C.A q) / (C.s0.1 / (2 : ℝ) ^ j), 0) =
      momentumNorm (C.A q) / (C.s0.1 / (2 : ℝ) ^ j) := by
    have hx : 0 ≤ momentumNorm (C.A q) / (C.s0.1 / (2 : ℝ) ^ j) :=
      div_nonneg (momentumNorm_nonneg _) (le_of_lt hs)
    change Real.sqrt ((momentumNorm (C.A q) / (C.s0.1 / (2 : ℝ) ^ j)) ^ 2 +
      (0 : ℝ) ^ 2) = _
    simp [Real.sqrt_sq_eq_abs, abs_of_nonneg hx]
  rw [hleft]
  exact (momentumNorm_div (C.A q) _ hs).symm

/-- The full local covariance multiplier `f_j/D_ω` in §5.4.1 [`sec:infrared-scales`]. Division is totalized in the
usual Lean field convention, so this is defined on the entire momentum chart. -/
noncomputable def shellMultiplier (D : InfraredShellData) (j : ℕ) (flavor : Fin 2)
    (q : ℝ × ℝ) : ℂ :=
  if _h : localDispersion D flavor q ≠ 0 then
    (infraredShellCutoff D j q : ℂ) / localDispersion D flavor q
  else 0

/-- The linear comparison multiplier `f_j/L_ω` in §5.4.1 [`sec:infrared-scales`]. -/
noncomputable def linearShellMultiplier (D : InfraredShellData) (j : ℕ) (flavor : Fin 2)
    (q : ℝ × ℝ) : ℂ :=
  if _h : linearDispersion D flavor q ≠ 0 then
    (infraredShellCutoff D j q : ℂ) / linearDispersion D flavor q
  else 0

/-- Inverse Fourier transform of a shell multiplier on `ℤ²`, normalized by `dq/(2π)²`. -/
noncomputable def shellInverseFourier (m : ℝ × ℝ → ℂ) (x : ℤ × ℤ) : ℂ :=
  by
    exact (((2 * Real.pi) ^ 2) : ℝ)⁻¹ • ∫ q : ℝ × ℝ,
      m q * Complex.exp (Complex.I * ((q.1 * x.1 + q.2 * x.2 : ℝ) : ℂ))
      ∂(volume.prod volume)

/-- The retained Fermi-point phase `exp(i p^ω·x)` of §5.4.1 [`sec:infrared-scales`]. -/
noncomputable def shellQuasiparticlePhase (D : InfraredShellData) (flavor : Fin 2)
    (x : ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.I *
    (((D.p flavor).1 * x.1 + (D.p flavor).2 * x.2 : ℝ) : ℂ))

/-- The continuous Fourier interpolation of the unphased shell covariance `g_{j,ω}` from
§5.4.1 [`sec:infrared-scales`]. The Fermi-point phase is kept in `shellLatticeKernel`, as specified at
§5.4.1 [`sec:infrared-scales`]. -/
noncomputable def shellCovariance (D : InfraredShellData) (j : ℕ) (flavor : Fin 2)
    (x : ℤ × ℤ) : ℂ :=
  shellInverseFourier (shellMultiplier D j flavor) x

/-- The continuous Fourier interpolation of the unphased linear shell covariance
`g^lin_{j,ω}` from §5.4.1 [`sec:infrared-scales`]. -/
noncomputable def linearShellCovariance (D : InfraredShellData) (j : ℕ) (flavor : Fin 2)
    (x : ℤ × ℤ) : ℂ :=
  shellInverseFourier (linearShellMultiplier D j flavor) x

/-- The lattice covariance with the retained Fermi-point phase, as in §5.4.1 [`sec:infrared-scales`]. -/
noncomputable def shellLatticeKernel (D : InfraredShellData) (j : ℕ) (flavor : Fin 2)
    (x : ℤ × ℤ) : ℂ :=
  shellQuasiparticlePhase D flavor x * shellCovariance D j flavor x

/-- The lattice kernel of the linear comparison with the retained Fermi-point phase. -/
noncomputable def linearShellLatticeKernel (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (x : ℤ × ℤ) : ℂ :=
  shellQuasiparticlePhase D flavor x * linearShellCovariance D j flavor x

/-! ### `sec:critical-flow#tree-exponents`,  -/

/-- Short-memory exponent `ϑ=3/4`, chosen from the published determinant-tree estimate. -/
noncomputable def shortMemoryExponent : ℝ := 3 / 4

/-- Differentiated-recursion exponent `α=7/8`, reserved. -/
noncomputable def recursionDerivativeExponent : ℝ := 7 / 8

/-- The source exponent choices lie strictly between zero and one, with `ϑ<α`. -/
theorem treeExponents_sanity :
    0 < shortMemoryExponent ∧ shortMemoryExponent < recursionDerivativeExponent ∧
      recursionDerivativeExponent < 1 := by
  norm_num [shortMemoryExponent, recursionDerivativeExponent]

/-! ### `sec:critical-flow#history-exponents`, §5.4.2 [`sec:critical-flow`] -/

/-- The history norm exponent `r=1/8` fixed in §5.4.2 [`sec:critical-flow`]. -/
noncomputable def criticalHistoryExponent : ℝ := 1 / 8

/-- The half-decay exponent `θ=1/2` fixed in §5.4.2 [`sec:critical-flow`]. -/
noncomputable def criticalHistoryHalfLossExponent : ℝ := 1 / 2

/-- The source's strict ordering `2r < θ < ϑ`, with `ϑ=3/4`,
§5.4.2 [`sec:critical-flow`]. -/
theorem criticalHistoryExponents_sanity :
    2 * criticalHistoryExponent < criticalHistoryHalfLossExponent ∧
      criticalHistoryHalfLossExponent < shortMemoryExponent := by
  norm_num [criticalHistoryExponent, criticalHistoryHalfLossExponent, shortMemoryExponent]

/-! ### §5.5.3 [`sec:fixed-sector-limit`] -/

/-- Density vectors in the open three-orientation simplex (§5.5.3 [`sec:fixed-sector-limit`]). -/
def OpenDensitySimplex :=
  {ρ : Fin 3 → ℝ // (∀ i, 0 < ρ i) ∧ ∑ i : Fin 3, ρ i = 1}

/-- The denominator `sin(πρ₁)` is nonzero on the open simplex, so the ratios in the free
weights of §5.5.3 [`sec:fixed-sector-limit`] are well-defined. -/
theorem freeWeightDenominator_ne_zero (ρ : OpenDensitySimplex) :
    Real.sin (Real.pi * ρ.1 0) ≠ 0 := by
  have hsum : ρ.1 0 + ρ.1 1 + ρ.1 2 = 1 := by
    have h := ρ.2.2
    norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero] at h
    calc
      ρ.1 0 + ρ.1 1 + ρ.1 2 = ρ.1 0 + (ρ.1 1 + ρ.1 2) := by ring
      _ = 1 := h
  have h00 : 0 < ρ.1 0 := ρ.2.1 0
  have h01 : 0 < ρ.1 1 := ρ.2.1 1
  have h02 : 0 < ρ.1 2 := ρ.2.1 2
  have hlt : ρ.1 0 < 1 := by nlinarith
  have harg0 : 0 < Real.pi * ρ.1 0 := mul_pos Real.pi_pos h00
  have harg1 : Real.pi * ρ.1 0 < Real.pi :=
    (mul_lt_mul_of_pos_left hlt Real.pi_pos).trans_eq (by ring)
  intro hs
  have hzero := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) harg1).mp hs
  linarith

/-- The density ratios at a supplied nonvanishing denominator. -/
noncomputable def freeWeightsAtNonzero (ρ : OpenDensitySimplex)
    (_hDen : Real.sin (Real.pi * ρ.1 0) ≠ 0) : Fin 3 → ℝ := fun i =>
  match i with
  | 0 => 1
  | 1 => Real.sin (Real.pi * ρ.1 1) / Real.sin (Real.pi * ρ.1 0)
  | 2 => Real.sin (Real.pi * ρ.1 2) / Real.sin (Real.pi * ρ.1 0)

/-- The free weights `ω̄(ρ)` normalized by `ω̄₁=1`, from §5.5.3 [`sec:fixed-sector-limit`]. The denominator
condition is discharged by openness of the density simplex. -/
noncomputable def freeWeights (ρ : OpenDensitySimplex) : Fin 3 → ℝ :=
  freeWeightsAtNonzero ρ (freeWeightDenominator_ne_zero ρ)

/-- The Fermi momentum `p(ρ)` from §5.5.3 [`sec:fixed-sector-limit`]. -/
noncomputable def freeFermiMomentum (ρ : OpenDensitySimplex) : ℝ × ℝ :=
  (Real.pi * (1 - ρ.1 2), -Real.pi * (1 - ρ.1 1))

/-- The normalized free dispersion `μ_ω(k)` from §5.5.3 [`sec:fixed-sector-limit`]. -/
noncomputable def freeDispersion (weights : Fin 3 → ℝ) (k : ℝ × ℝ) : ℂ :=
  1 + (weights 1 : ℂ) * Complex.exp ((k.1 : ℂ) * Complex.I) +
    (weights 2 : ℂ) * Complex.exp ((k.2 : ℂ) * Complex.I)

/-- The tuned free dispersion vanishes at `p(ρ)`, the trigonometric identity asserted in
§5.5.3 [`sec:fixed-sector-limit`]. -/
theorem freeDispersion_freeWeights_zero (ρ : OpenDensitySimplex) :
    freeDispersion (freeWeights ρ) (freeFermiMomentum ρ) = 0 := by
  let x : ℝ := Real.pi * ρ.1 1
  let y : ℝ := Real.pi * ρ.1 2
  let z : ℝ := Real.pi * ρ.1 0
  have hsum : ρ.1 0 + ρ.1 1 + ρ.1 2 = 1 := by
    have h := ρ.2.2
    norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero] at h
    calc
      ρ.1 0 + ρ.1 1 + ρ.1 2 = ρ.1 0 + (ρ.1 1 + ρ.1 2) := by ring
      _ = 1 := h
  have h01 : 0 < ρ.1 1 := ρ.2.1 1
  have h02 : 0 < ρ.1 2 := ρ.2.1 2
  have h00 : 0 < ρ.1 0 := ρ.2.1 0
  have hlt : ρ.1 0 < 1 := by nlinarith
  have hx : x = Real.pi * ρ.1 1 := rfl
  have hy : y = Real.pi * ρ.1 2 := rfl
  have hz : z = Real.pi * ρ.1 0 := rfl
  have hxy : x + y = Real.pi - z := by
    have hrest : ρ.1 1 + ρ.1 2 = 1 - ρ.1 0 := by linarith [hsum]
    calc
      x + y = Real.pi * (ρ.1 1 + ρ.1 2) := by dsimp [x, y]; ring
      _ = Real.pi * (1 - ρ.1 0) := by rw [hrest]
      _ = Real.pi - z := by dsimp [z]; ring
  have hsin : Real.sin z ≠ 0 := by
    have harg0 : 0 < Real.pi * ρ.1 0 := mul_pos Real.pi_pos h00
    have harg1 : Real.pi * ρ.1 0 < Real.pi :=
      (mul_lt_mul_of_pos_left hlt Real.pi_pos).trans_eq (by ring)
    intro hs
    have hz0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) harg1).mp
      (by simpa [z] using hs)
    linarith
  have hsin' : Real.sin (Real.pi * ρ.1 0) ≠ 0 := by simpa [z] using hsin
  have htrig : Real.sin x * Real.cos y + Real.sin y * Real.cos x = Real.sin z := by
    calc
      Real.sin x * Real.cos y + Real.sin y * Real.cos x =
          Real.sin x * Real.cos y + Real.cos x * Real.sin y := by ring
      _ = Real.sin (x + y) := (Real.sin_add x y).symm
      _ = Real.sin z := by rw [hxy, Real.sin_pi_sub]
  have htrig' :
      Real.sin (Real.pi * ρ.1 1) * Real.cos y +
        Real.sin (Real.pi * ρ.1 2) * Real.cos x = Real.sin (Real.pi * ρ.1 0) := by
    rw [← hx, ← hy, ← hz]
    exact htrig
  have hexp₁ : Complex.exp (((Real.pi * (1 - ρ.1 2) : ℝ) : ℂ) * Complex.I) =
      -(Real.cos y : ℂ) + (Real.sin y : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I]
    rw [show Real.pi * (1 - ρ.1 2) = Real.pi - y by dsimp [y]; ring]
    rw [Real.cos_pi_sub, Real.sin_pi_sub]
    simp [Complex.ofReal_neg]
  have hexp₂ : Complex.exp (((-Real.pi * (1 - ρ.1 1) : ℝ) : ℂ) * Complex.I) =
      -(Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I]
    rw [show -Real.pi * (1 - ρ.1 1) = x - Real.pi by dsimp [x]; ring]
    rw [Real.cos_sub_pi, Real.sin_sub_pi]
    simp [Complex.ofReal_neg]
    ring
  simp only [freeDispersion, freeWeights, freeWeightsAtNonzero, freeFermiMomentum]
  rw [hexp₁, hexp₂]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, zero_mul, one_mul, add_zero, zero_add]
    field_simp [hsin']
    norm_num
    nlinarith [htrig']
  · simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, one_mul, add_zero, zero_add, sub_zero]
    rw [← hx, ← hy]
    field_simp [hsin']
    norm_num
    ring_nf

/-! ### Lemma 5.22 [`lem:reference-history-derivatives`], §5.4.1 [`sec:infrared-scales`] -/

/-- Data for the scalar quadratic jet `𝒵_j`, with inputs truncated to histories through scale
`j`. The finite history domains enforce causality as stated in §5.4.1 [`sec:infrared-scales`]. -/
structure ReferenceNormalizationJet where
  lambda : ℕ → ℝ
  scalarJet : ∀ j : ℕ, (Fin (j + 1) → ℝ) → (Fin (j + 1) → ℝ) → ℝ

/-- A history following the reference normalization recursion of §5.4.1 [`sec:infrared-scales`]. The scalar
jet sees only `λ_{≤j}` and `z_{≤j}`; the update is `Z_{j+1}=Z_j(1+z_{j+1})`. -/
structure ReferenceNormalizationRecursion (J : ReferenceNormalizationJet) where
  z : ℕ → ℝ
  Z : ℕ → ℝ
  z_zero : z 0 = 0
  Z_zero : Z 0 = 1
  step : ∀ j, z (j + 1) = J.scalarJet j (fun i => J.lambda i.1) (fun i => z i.1) ∧
    Z (j + 1) = Z j * (1 + z (j + 1))

/-! ### Lemma 5.22 [`lem:reference-history-derivatives`], §5.4.1 [`sec:infrared-scales`] -/

/-- The normalized reference beta function before eliminating `z`, as displayed in
§5.4.1 [`sec:infrared-scales`]. The explicit nonzero premise is the well-definedness condition for its
denominator. -/
noncomputable def referenceBetaAtHistories (J : ReferenceNormalizationJet)
    (z : ℕ → ℝ)
    (b4 : ∀ j : ℕ, (Fin (j + 1) → ℝ) → (Fin (j + 1) → ℝ) → ℝ)
    (j : ℕ) (_hden :
      1 + J.scalarJet j (fun i => J.lambda i.1) (fun i => z i.1) ≠ 0) : ℝ :=
  (J.lambda j + b4 j (fun i => J.lambda i.1) (fun i => z i.1)) /
      (1 + J.scalarJet j (fun i => J.lambda i.1) (fun i => z i.1)) ^ 2 - J.lambda j

/-- The function `widehat B_j^R(λ)` obtained by substituting the causal normalization history
into `𝓑_j`, §5.4.1 [`sec:infrared-scales`]. -/
noncomputable def normalizedReferenceBeta (J : ReferenceNormalizationJet)
    (R : ReferenceNormalizationRecursion J)
    (b4 : ∀ j : ℕ, (Fin (j + 1) → ℝ) → (Fin (j + 1) → ℝ) → ℝ)
    (j : ℕ) (hden :
      1 + J.scalarJet j (fun i => J.lambda i.1) (fun i => R.z i.1) ≠ 0) : ℝ :=
  referenceBetaAtHistories J R.z b4 j hden

/-! ### `eq:local-edge-source`, §5.5.1 [`sec:bulk-sources`] -/

/-- A Grassmann field index consisting of a source site and one of the two Fermi labels. -/
abbrev LocalSourceFieldIndex (sources : Finset (ℤ × ℤ)) :=
  {x : ℤ × ℤ // x ∈ sources} × Fin 2

/-- The finite Grassmann algebra carrying distinct fields for each source-site/Fermi-label
index, with black and white generators for every such index. -/
abbrev LocalSourceGrassmann (sources : Finset (ℤ × ℤ)) :=
  Grassmann.Algebra (Fintype.card (LocalSourceFieldIndex sources))

/-- The localized source bilinear at a site, with its black and white generators indexed by
`(x,ω)` and `(x,ω')`, and phase `exp(i(p^ω-p^{ω'})·x)` (§5.5.1 [`sec:bulk-sources`]). -/
noncomputable def localEdgeSourceTerm (sources : Finset (ℤ × ℤ)) (A : ℂ)
    (p : Fin 2 → ℝ × ℝ) (site : ℤ × ℤ) (hsite : site ∈ sources) (_r : Fin 3)
    (sector sector' : Fin 2) : LocalSourceGrassmann sources := by
  classical
  let e : LocalSourceFieldIndex sources ≃
      Fin (Fintype.card (LocalSourceFieldIndex sources)) :=
    Fintype.equivFin (LocalSourceFieldIndex sources)
  let phase : ℝ := ((p sector).1 - (p sector').1) * (site.1 : ℝ) +
    ((p sector).2 - (p sector').2) * (site.2 : ℝ)
  exact (A * Complex.exp (Complex.I * (phase : ℂ))) •
    Grassmann.pair (e (⟨site, hsite⟩, sector)) (e (⟨site, hsite⟩, sector'))

/-- Coefficient `Γ=Y/Z` in normalized fields, from §5.5.1 [`sec:bulk-sources`]. The nonzero field
normalization is explicit. -/
noncomputable def normalizedSourceCoefficient (Y Z : ℂ) (_hZ : Z ≠ 0) : ℂ := Y / Z

/-- The localized source sum for a fixed edge type and Fermi-label pair, with distinct
site-indexed generators throughout the finite support (eq. (5.27) [`eq:local-edge-source`]). -/
noncomputable def localEdgeSource (sources : Finset (ℤ × ℤ))
    (A : (ℤ × ℤ) × Fin 3 → ℂ) (r : Fin 3) (p : Fin 2 → ℝ × ℝ)
    (sector sector' : Fin 2) : LocalSourceGrassmann sources := by
  classical
  exact ∑ x ∈ sources.attach,
    localEdgeSourceTerm sources (A (x.1, r)) p x.1 x.2 r sector sector'

/-! ### `lem:source-endpoints-localization#power-counting`, the proof of Lemma 5.30 [`lem:source-endpoints-localization`] -/

/-- Engineering dimension assigned to a kernel with `f` fermions and `m` source occurrences
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
noncomputable def sourceEngineeringDimension (f m : ℕ) : ℝ :=
  2 - (f : ℝ) / 2 - (m : ℝ)

/-- For at least two fermions and one source, the source dimension is nonpositive, and it
vanishes only for the marginal pair `(f,m)=(2,1)` (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceEngineeringDimension_power_counting (f m : ℕ)
    (hf : 2 ≤ f) (hm : 1 ≤ m) :
    sourceEngineeringDimension f m ≤ 0 ∧
      (sourceEngineeringDimension f m = 0 ↔ f = 2 ∧ m = 1) := by
  have hf' : (2 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  constructor
  · dsimp [sourceEngineeringDimension]
    nlinarith
  · constructor
    · intro heq
      have heq' : (f : ℝ) + 2 * (m : ℝ) = 4 := by
        dsimp [sourceEngineeringDimension] at heq
        nlinarith
      have heqNat : f + 2 * m = 4 := by exact_mod_cast heq'
      constructor <;> omega
    · rintro ⟨rfl, rfl⟩
      norm_num [sourceEngineeringDimension]

/-- The Euclidean dot product on the two momentum coordinates used in the source phase. -/
def sourceMomentumDot (q u : ℝ × ℝ) : ℝ := q.1 * u.1 + q.2 * u.2

/-- The phase difference in the localization estimate in the proof of Lemma 5.30 [`lem:source-endpoints-localization`]. -/
def sourceEndpointPhase (q₁ q₂ u v : ℝ × ℝ) : ℝ :=
  sourceMomentumDot q₁ u - sourceMomentumDot q₂ v

/-- Cauchy–Schwarz for the Euclidean norm used by the shell setup. -/
private theorem sourceMomentumDot_abs_le (q u : ℝ × ℝ) :
    |sourceMomentumDot q u| ≤ momentumNorm q * momentumNorm u := by
  have hq : momentumNorm q ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
    unfold momentumNorm
    rw [Real.sq_sqrt (by positivity)]
  have hu : momentumNorm u ^ 2 = u.1 ^ 2 + u.2 ^ 2 := by
    unfold momentumNorm
    rw [Real.sq_sqrt (by positivity)]
  have hsq : sourceMomentumDot q u ^ 2 ≤ momentumNorm q ^ 2 * momentumNorm u ^ 2 := by
    rw [hq, hu]
    dsimp [sourceMomentumDot]
    nlinarith [sq_nonneg (q.1 * u.2 - q.2 * u.1)]
  have hnq : 0 ≤ momentumNorm q := momentumNorm_nonneg q
  have hnu : 0 ≤ momentumNorm u := momentumNorm_nonneg u
  have hp : 0 ≤ momentumNorm q * momentumNorm u := mul_nonneg hnq hnu
  have hp2 : (momentumNorm q * momentumNorm u) ^ 2 =
      momentumNorm q ^ 2 * momentumNorm u ^ 2 := by ring
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (sourceMomentumDot q u + momentumNorm q * momentumNorm u),
    sq_nonneg (sourceMomentumDot q u - momentumNorm q * momentumNorm u)]

/-- Scalar exponential phase estimate used after the dot products have been bounded. -/
private theorem sourceEndpointScalarPhase_remainder_bound (q₁ q₂ u v : ℝ) :
    ‖Complex.exp (Complex.I * ((q₁ * u - q₂ * v : ℝ) : ℂ)) - 1‖ ≤
      |q₁| * |u| + |q₂| * |v| := by
  have hs : |Real.sin ((q₁ * u - q₂ * v) / 2)| ≤ |(q₁ * u - q₂ * v) / 2| :=
    Real.abs_sin_le_abs
  have hbound : |q₁ * u - q₂ * v| ≤ |q₁| * |u| + |q₂| * |v| := by
    calc
      |q₁ * u - q₂ * v| ≤ |q₁ * u| + |q₂ * v| := abs_sub _ _
      _ = |q₁| * |u| + |q₂| * |v| := by rw [abs_mul, abs_mul]
  have hhalf : 2 * |(q₁ * u - q₂ * v) / 2| = |q₁ * u - q₂ * v| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  calc
    ‖Complex.exp (Complex.I * ((q₁ * u - q₂ * v : ℝ) : ℂ)) - 1‖ =
        ‖2 * Real.sin ((q₁ * u - q₂ * v) / 2)‖ :=
          Complex.norm_exp_I_mul_ofReal_sub_one _
    _ = 2 * |Real.sin ((q₁ * u - q₂ * v) / 2)| := by
          simp [norm_mul, Real.norm_eq_abs]
    _ ≤ 2 * |(q₁ * u - q₂ * v) / 2| := by nlinarith
    _ = |q₁ * u - q₂ * v| := hhalf
    _ ≤ |q₁| * |u| + |q₂| * |v| := hbound

/-- Phase localization costs one power of each external fermion momentum, in the vector norm
and with the precise phase convention of the proof of Lemma 5.30 [`lem:source-endpoints-localization`]. -/
theorem sourceEndpointPhase_remainder_bound (q₁ q₂ u v : ℝ × ℝ) :
    ‖Complex.exp (Complex.I * ((sourceEndpointPhase q₁ q₂ u v : ℝ) : ℂ)) - 1‖ ≤
      momentumNorm q₁ * momentumNorm u + momentumNorm q₂ * momentumNorm v := by
  have hscalar := sourceEndpointScalarPhase_remainder_bound
    (sourceMomentumDot q₁ u) (sourceMomentumDot q₂ v) 1 1
  have h₁ := sourceMomentumDot_abs_le q₁ u
  have h₂ := sourceMomentumDot_abs_le q₂ v
  have hphase : sourceEndpointPhase q₁ q₂ u v =
      sourceMomentumDot q₁ u * 1 - sourceMomentumDot q₂ v * 1 := by
    simp [sourceEndpointPhase]
  calc
    ‖Complex.exp (Complex.I * ((sourceEndpointPhase q₁ q₂ u v : ℝ) : ℂ)) - 1‖ =
        ‖Complex.exp (Complex.I *
          ((sourceMomentumDot q₁ u * 1 - sourceMomentumDot q₂ v * 1 : ℝ) : ℂ)) - 1‖ := by
            rw [hphase]
    _ ≤ |sourceMomentumDot q₁ u| * |1| + |sourceMomentumDot q₂ v| * |1| := hscalar
    _ = |sourceMomentumDot q₁ u| + |sourceMomentumDot q₂ v| := by norm_num
    _ ≤ momentumNorm q₁ * momentumNorm u + momentumNorm q₂ * momentumNorm v :=
      add_le_add h₁ h₂

/-- The quantitative power-counting clauses used in source-endpoint localization: only the
two-fermion, one-source term is marginal, its first-momentum remainder has negative dimension,
and the endpoint phase difference is paid by one power of each external momentum
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceEndpointPowerCounting (f m : ℕ) (hf : 2 ≤ f) (hm : 1 ≤ m)
    (q₁ q₂ u v : ℝ × ℝ) :
    sourceEngineeringDimension f m ≤ 0 ∧
      (sourceEngineeringDimension f m = 0 ↔ f = 2 ∧ m = 1) ∧
      (f = 2 ∧ m = 1 → sourceEngineeringDimension f m - 1 < 0) ∧
      ‖Complex.exp (Complex.I * ((sourceEndpointPhase q₁ q₂ u v : ℝ) : ℂ)) - 1‖ ≤
        momentumNorm q₁ * momentumNorm u + momentumNorm q₂ * momentumNorm v := by
  have hdim := sourceEngineeringDimension_power_counting f m hf hm
  refine ⟨hdim.1, hdim.2, ?_, sourceEndpointPhase_remainder_bound q₁ q₂ u v⟩
  rintro ⟨rfl, rfl⟩
  norm_num [sourceEngineeringDimension]

/-! ### `sec:sharp-source-flow#notation`, §5.7.1 [`sec:sharp-source-flow`] -/

/-- The two Fermi labels used by the density and mass source bilinears. -/
abbrev FermiSector := Fin 2

/-- The label opposite to a given Fermi point, representing multiplication of its sign by `-1`
in §5.7.1 [`sec:sharp-source-flow`]. -/
def oppositeFermiSector (w : FermiSector) : FermiSector := if w = 0 then 1 else 0

/-- A source pair is a density bilinear exactly when its two Fermi labels agree
(§5.7.1 [`sec:sharp-source-flow`]). -/
def IsDensitySourcePair (a : FermiSector × FermiSector) : Prop := a.1 = a.2

/-- A source pair is a mass bilinear exactly when its two Fermi labels are opposite
(§5.7.1 [`sec:sharp-source-flow`]). -/
def IsMassSourcePair (a : FermiSector × FermiSector) : Prop :=
  a.2 = oppositeFermiSector a.1

/-- Density and mass labels partition all four source bilinears (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem sourcePair_density_or_mass (a : FermiSector × FermiSector) :
    IsDensitySourcePair a ∨ IsMassSourcePair a := by
  rcases a with ⟨w, w'⟩
  fin_cases w <;> fin_cases w' <;>
    simp [IsDensitySourcePair, IsMassSourcePair, oppositeFermiSector]

/-- The density label is the diagonal pair (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem sourcePair_density_iff_eq (a : FermiSector × FermiSector) :
    IsDensitySourcePair a ↔ a.1 = a.2 := Iff.rfl

/-- The mass label is the opposite-sector pair, i.e. `ω=-ω'` for the two source labels
(§5.7.1 [`sec:sharp-source-flow`]). -/
theorem sourcePair_mass_iff_opposite (a : FermiSector × FermiSector) :
    IsMassSourcePair a ↔ a.2 = oppositeFermiSector a.1 := Iff.rfl

/-- The sharp-flow source parameter `δ=d_β` (§5.7.1 [`sec:sharp-source-flow`]). -/
noncomputable def sharpSourceDelta (dBeta : ℝ) : ℝ := dBeta

/-- The critical-history exponent `r_*=1/8` (§5.7.1 [`sec:sharp-source-flow`]). -/
noncomputable def sharpSourceHistoryExponent : ℝ := 1 / 8

end TiltedIsing.Impl.RG
