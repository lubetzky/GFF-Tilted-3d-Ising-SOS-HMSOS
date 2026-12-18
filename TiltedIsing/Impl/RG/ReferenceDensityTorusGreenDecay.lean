-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreen
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Dyadic coordinate jets for the reference torus shells

The unit shell profile is smooth and has factorial-square coordinate jets. The physical shell at
scale `h` is its degree-minus-one dyadic rescaling. These lemmas record the
one-coordinate derivative bounds needed when estimating the discrete Fourier differences.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

/-- A repeated directional jet is the iterated Fréchet derivative evaluated on that direction. -/
theorem referenceDensityDirectionalJet_eq_iteratedFDeriv
    (v : ℝ × ℝ) (n : ℕ) (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (q : ℝ × ℝ) :
    infraredDirectionalJet v n f q =
      iteratedFDeriv ℝ n f q (fun _ : Fin n => v) := by
  have hword : infraredDirectionalJet v n f = infraredWordJet n (fun _ : Fin n => v) f := by
    induction n with
    | zero => rfl
    | succ n ih =>
        funext x
        simp only [infraredDirectionalJet, infraredWordJet]
        have htail : Fin.tail (fun _ : Fin (n + 1) => v) = fun _ : Fin n => v := by
          funext i
          rfl
        rw [htail, ih]
  rw [hword]
  exact (infraredWordJet_eq_iteratedFDeriv isOpen_univ hf.contDiffOn n
    (fun _ : Fin n => v) q (Set.mem_univ q))

/-- Dilation by `s` multiplies an `n`-fold directional derivative by `s^n`. -/
theorem referenceDensityDirectionalJet_smul_scale
    (v : ℝ × ℝ) (n : ℕ) (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (s : ℝ) (q : ℝ × ℝ) :
    infraredDirectionalJet v n (fun y => f (s • y)) q =
      (s : ℂ) ^ n * infraredDirectionalJet v n f (s • q) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := s • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hL (y : ℝ × ℝ) : L y = s • y := by simp [L]
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right L hf q
    (i := n) (by simp)
  have hcomp' : iteratedFDeriv ℝ n (fun y => f (s • y)) q =
      (iteratedFDeriv ℝ n f (s • q)).compContinuousLinearMap (fun _ => L) := by
    simpa [Function.comp_def, hL] using hcomp
  have hleft := referenceDensityDirectionalJet_eq_iteratedFDeriv v n
    (fun y => f (s • y)) (hf.comp (contDiff_id.const_smul s)) q
  have hright := referenceDensityDirectionalJet_eq_iteratedFDeriv v n f hf (s • q)
  have happly := congrArg (fun T => T (fun _ : Fin n => v)) hcomp'
  rw [hleft, hright]
  simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousMultilinearMap.map_smul_univ] using happly

/-- A scalar multiple commutes with repeated directional differentiation. -/
theorem referenceDensityDirectionalJet_const_mul
    (v : ℝ × ℝ) (n : ℕ) (c : ℂ) (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f) :
    infraredDirectionalJet v n (fun y => c * f y) =
      fun y => c * infraredDirectionalJet v n f y := by
  funext y
  have h := infraredDirectionalJet_sum v n {()} (fun _ => c) (fun _ => f)
    isOpen_univ (fun _ _ => hf.contDiffOn) y (Set.mem_univ y)
  simpa using h

/-- The spatial-coordinate derivatives of the source-scale shell inherit the scaled
factorial-square bounds from the unit shell. In each coordinate the bound has one extra factor
`2⁻ʰ` from the degree-minus-one multiplier and one factor per derivative from dilation. -/
theorem referenceDensityShellProfilePropagator_scaled_coordinate_jets
    (chirality : Bool) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ h q n,
      ‖shellMultiPartial (referenceDensityShellProfilePropagator h chirality) (n, 0) q‖ ≤
        A * (2 : ℝ) ^ (-h) * (B * (2 : ℝ) ^ (-h)) ^ n *
          (Nat.factorial n : ℝ) ^ 2 ∧
      ‖shellMultiPartial (referenceDensityShellProfilePropagator h chirality) (0, n) q‖ ≤
        A * (2 : ℝ) ^ (-h) * (B * (2 : ℝ) ^ (-h)) ^ n *
          (Nat.factorial n : ℝ) ^ 2 := by
  obtain ⟨A, B, hA, hB, hjet⟩ :=
    referenceDensityShellProfilePropagator_zero_coordinate_jets chirality
  refine ⟨A, B, hA, hB, ?_⟩
  intro h q n
  let s : ℝ := (2 : ℝ) ^ (-h)
  have hs : 0 < s := by dsimp [s]; positivity
  have hrescale (y : ℝ × ℝ) :
      referenceDensityShellProfilePropagator h chirality y =
        (s : ℂ) * referenceDensityShellProfilePropagator 0 chirality (s • y) := by
    simpa [s] using referenceDensityShellProfilePropagator_rescale h chirality y
  have hx := referenceDensityDirectionalJet_smul_scale (1, 0) n
    (referenceDensityShellProfilePropagator 0 chirality)
    (referenceDensityShellProfilePropagator_zero_contDiff chirality) s q
  have hy := referenceDensityDirectionalJet_smul_scale (0, 1) n
    (referenceDensityShellProfilePropagator 0 chirality)
    (referenceDensityShellProfilePropagator_zero_contDiff chirality) s q
  have hxmul := referenceDensityDirectionalJet_const_mul (1, 0) n (s : ℂ)
    (fun y => referenceDensityShellProfilePropagator 0 chirality (s • y))
    ((referenceDensityShellProfilePropagator_zero_contDiff chirality).comp
      (contDiff_id.const_smul s))
  have hymul := referenceDensityDirectionalJet_const_mul (0, 1) n (s : ℂ)
    (fun y => referenceDensityShellProfilePropagator 0 chirality (s • y))
    ((referenceDensityShellProfilePropagator_zero_contDiff chirality).comp
      (contDiff_id.const_smul s))
  have hxEq : shellMultiPartial (referenceDensityShellProfilePropagator h chirality)
      (n, 0) q = (s : ℂ) ^ (n + 1) *
        shellMultiPartial (referenceDensityShellProfilePropagator 0 chirality) (n, 0) (s • q) := by
    calc
      _ = infraredDirectionalJet (1, 0) n
          (referenceDensityShellProfilePropagator h chirality) q := by
            simp only [shellMultiPartial, infraredDirectionalJet_eq_partialX,
              shellPartialYIterate, Nat.add_zero]
      _ = infraredDirectionalJet (1, 0) n
          (fun y => (s : ℂ) * referenceDensityShellProfilePropagator 0 chirality (s • y)) q := by
            congr 1
            funext y
            exact hrescale y
      _ = (s : ℂ) * infraredDirectionalJet (1, 0) n
          (fun y => referenceDensityShellProfilePropagator 0 chirality (s • y)) q := by
            exact congrFun hxmul q
      _ = (s : ℂ) ^ (n + 1) *
          shellMultiPartial (referenceDensityShellProfilePropagator 0 chirality) (n, 0) (s • q) := by
            rw [hx]
            simp only [shellMultiPartial, infraredDirectionalJet_eq_partialX,
              shellPartialYIterate, Nat.add_zero]
            rw [pow_succ]
            ring
  have hyEq : shellMultiPartial (referenceDensityShellProfilePropagator h chirality)
      (0, n) q = (s : ℂ) ^ (n + 1) *
        shellMultiPartial (referenceDensityShellProfilePropagator 0 chirality) (0, n) (s • q) := by
    calc
      _ = infraredDirectionalJet (0, 1) n
          (referenceDensityShellProfilePropagator h chirality) q := by
            simp only [shellMultiPartial, infraredDirectionalJet_eq_partialY,
              shellPartialXIterate, Nat.zero_add]
      _ = infraredDirectionalJet (0, 1) n
          (fun y => (s : ℂ) * referenceDensityShellProfilePropagator 0 chirality (s • y)) q := by
            congr 1
            funext y
            exact hrescale y
      _ = (s : ℂ) * infraredDirectionalJet (0, 1) n
          (fun y => referenceDensityShellProfilePropagator 0 chirality (s • y)) q := by
            exact congrFun hymul q
      _ = (s : ℂ) ^ (n + 1) *
          shellMultiPartial (referenceDensityShellProfilePropagator 0 chirality) (0, n) (s • q) := by
            rw [hy]
            simp only [shellMultiPartial, infraredDirectionalJet_eq_partialY,
              shellPartialXIterate, Nat.zero_add]
            rw [pow_succ]
            ring
  constructor
  · rw [hxEq, norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs]
    calc
      s ^ (n + 1) * ‖shellMultiPartial (referenceDensityShellProfilePropagator 0 chirality)
          (n, 0) (s • q)‖ ≤ s ^ (n + 1) *
            (A * B ^ n * (Nat.factorial n : ℝ) ^ 2) := by
              gcongr
              simpa [Nat.add_zero] using hjet (s • q) n 0
      _ = A * s * (B * s) ^ n * (Nat.factorial n : ℝ) ^ 2 := by rw [pow_succ, mul_pow]; ring
      _ = A * (2 : ℝ) ^ (-h) * (B * (2 : ℝ) ^ (-h)) ^ n *
            (Nat.factorial n : ℝ) ^ 2 := by rfl

  · rw [hyEq, norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs]
    calc
      s ^ (n + 1) * ‖shellMultiPartial (referenceDensityShellProfilePropagator 0 chirality)
          (0, n) (s • q)‖ ≤ s ^ (n + 1) *
            (A * B ^ n * (Nat.factorial n : ℝ) ^ 2) := by
              gcongr
              simpa [Nat.zero_add] using hjet (s • q) 0 n
      _ = A * s * (B * s) ^ n * (Nat.factorial n : ℝ) ^ 2 := by rw [pow_succ, mul_pow]; ring
      _ = A * (2 : ℝ) ^ (-h) * (B * (2 : ℝ) ^ (-h)) ^ n *
            (Nat.factorial n : ℝ) ^ 2 := by rfl

/-- A one-dimensional forward difference with physical step `δ`. -/
def referenceDensityRealForwardDifference (δ : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun x => f (x + δ) - f x

/-- Iterated one-dimensional forward differences. -/
def referenceDensityIteratedRealForwardDifference (δ : ℝ) :
    ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, f => f
  | n + 1, f => referenceDensityRealForwardDifference δ
      (referenceDensityIteratedRealForwardDifference δ n f)

/-- Forward differences preserve smoothness. -/
theorem referenceDensityRealForwardDifference_contDiff
    (δ : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (referenceDensityRealForwardDifference δ f) := by
  unfold referenceDensityRealForwardDifference
  exact (hf.comp (contDiff_id.add contDiff_const)).sub hf

/-- Differentiation commutes with one forward difference. -/
theorem referenceDensityRealForwardDifference_deriv
    (δ : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) :
    deriv (referenceDensityRealForwardDifference δ f) =
      referenceDensityRealForwardDifference δ (deriv f) := by
  funext x
  unfold referenceDensityRealForwardDifference
  have hshift : DifferentiableAt ℝ (fun y => f (y + δ)) x := by
    exact ((hf.comp (contDiff_id.add contDiff_const)).contDiffAt (x := x)).differentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hbase : DifferentiableAt ℝ f x := by
    exact (hf.contDiffAt (x := x)).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  change deriv ((fun y => f (y + δ)) - f) x = _
  rw [deriv_sub hshift hbase, deriv_comp_add_const]

/-- Iterated forward differences preserve smoothness. -/
theorem referenceDensityIteratedRealForwardDifference_contDiff
    (δ : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (referenceDensityIteratedRealForwardDifference δ n f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
      exact referenceDensityRealForwardDifference_contDiff δ _ ih

/-- Differentiation commutes with every iterated forward difference. -/
theorem referenceDensityIteratedRealForwardDifference_deriv
    (δ : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    deriv (referenceDensityIteratedRealForwardDifference δ n f) =
      referenceDensityIteratedRealForwardDifference δ n (deriv f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [show referenceDensityIteratedRealForwardDifference δ (n + 1) f =
        referenceDensityRealForwardDifference δ
          (referenceDensityIteratedRealForwardDifference δ n f) by rfl]
      rw [referenceDensityRealForwardDifference_deriv δ _
        (referenceDensityIteratedRealForwardDifference_contDiff δ f hf n), ih]
      simp [referenceDensityIteratedRealForwardDifference]

/-- Repeated forward differences are bounded by the corresponding derivative bound, with one
factor of the step per difference. The proof applies the one-variable mean-value estimate at each
stage and keeps the derivative bound as an order-indexed sequence. -/
theorem referenceDensityIteratedRealForwardDifference_norm_le_of_derivative_bounds
    (n : ℕ) (δ : ℝ) (M : ℕ → ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hderiv : ∀ k x, ‖iteratedDeriv k f x‖ ≤ M k) (x : ℝ) :
    ‖referenceDensityIteratedRealForwardDifference δ n f x‖ ≤ |δ| ^ n * M n := by
  induction n generalizing δ M f x with
  | zero =>
      simpa [referenceDensityIteratedRealForwardDifference] using hderiv 0 x
  | succ n ih =>
      let g := referenceDensityIteratedRealForwardDifference δ n f
      have hg : ContDiff ℝ ∞ g :=
        referenceDensityIteratedRealForwardDifference_contDiff δ f hf n
      have hfderiv : ContDiff ℝ ∞ (deriv f) :=
        (contDiff_infty_iff_deriv).1 hf |>.2
      have hderivF : ∀ k y, ‖iteratedDeriv k (deriv f) y‖ ≤ M (k + 1) := by
        intro k y
        rw [← iteratedDeriv_succ']
        exact hderiv (k + 1) y
      have hstep (y : ℝ) : ‖deriv g y‖ ≤ |δ| ^ n * M (n + 1) := by
        rw [show deriv g = referenceDensityIteratedRealForwardDifference δ n (deriv f) by
          dsimp [g]
          exact referenceDensityIteratedRealForwardDifference_deriv δ f hf n]
        have h := ih δ (fun k => M (k + 1)) (deriv f) hfderiv hderivF y
        simpa [g] using h
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (s := Set.univ)
        (fun y _ => (hg.contDiffAt (x := y)).differentiableAt (by simp))
        (fun y _ => hstep y) convex_univ (Set.mem_univ x) (Set.mem_univ (x + δ))
      have hdiff :
          ‖referenceDensityRealForwardDifference δ g x‖ ≤
            (|δ| ^ n * M (n + 1)) * |δ| := by
        simpa [referenceDensityRealForwardDifference, Real.norm_eq_abs,
          add_sub_cancel_left] using hmv
      change ‖referenceDensityRealForwardDifference δ g x‖ ≤ _
      calc
        _ ≤ (|δ| ^ n * M (n + 1)) * |δ| := hdiff
        _ = |δ| ^ (n + 1) * M (n + 1) := by rw [pow_succ]; ring

/-- Factorial-square derivative bounds give factorial-square bounds for all iterated forward
differences, with the physical step included in the Gevrey scale. -/
theorem referenceDensityIteratedRealForwardDifference_norm_le_factorialSquare
    (n : ℕ) (δ A B : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hderiv : ∀ k x, ‖iteratedDeriv k f x‖ ≤
      A * B ^ k * (Nat.factorial k : ℝ) ^ 2) (x : ℝ) :
    ‖referenceDensityIteratedRealForwardDifference δ n f x‖ ≤
      A * (B * |δ|) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  have h := referenceDensityIteratedRealForwardDifference_norm_le_of_derivative_bounds
    n δ (fun k => A * B ^ k * (Nat.factorial k : ℝ) ^ 2) f hf hderiv x
  calc
    _ ≤ |δ| ^ n * (A * B ^ n * (Nat.factorial n : ℝ) ^ 2) := h
    _ = A * (B * |δ|) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
      rw [mul_pow]
      ring

/-- Restricting a smooth planar function to a horizontal line identifies its iterated ordinary
derivatives with the iterated first-coordinate derivatives. -/
theorem referenceDensityShellPartialXIterate_slice_iteratedDeriv
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (y : ℝ) :
    ∀ n x, iteratedDeriv n (fun t => F (t, y)) x = shellPartialXIterate n F (x, y) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
      intro x
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv n (fun t => F (t, y)) =
          fun t => shellPartialXIterate n F (t, y) := funext ih
      rw [hfun]
      have hjet : ContDiff ℝ ∞ (shellPartialXIterate n F) :=
        shellPartialXIterate_contDiff n hF
      have hderiv : HasDerivAt
          (fun t => shellPartialXIterate n F (t, y))
          (shellPartialX (shellPartialXIterate n F) (x, y)) x := by
        have hfa := (hjet.contDiffAt (x := (x, y))).differentiableAt (by simp)
        exact hfa.hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
      simpa [shellPartialXIterate] using hderiv.deriv

/-- Restricting a smooth planar function to a vertical line identifies its iterated ordinary
derivatives with the iterated second-coordinate derivatives. -/
theorem referenceDensityShellPartialYIterate_slice_iteratedDeriv
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (x : ℝ) :
    ∀ n y, iteratedDeriv n (fun t => F (x, t)) y = shellPartialYIterate n F (x, y) := by
  intro n
  induction n with
  | zero => intro y; rfl
  | succ n ih =>
      intro y
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv n (fun t => F (x, t)) =
          fun t => shellPartialYIterate n F (x, t) := funext ih
      rw [hfun]
      have hjet : ContDiff ℝ ∞ (shellPartialYIterate n F) :=
        shellPartialYIterate_contDiff n hF
      have hderiv : HasDerivAt
          (fun t => shellPartialYIterate n F (x, t))
          (shellPartialY (shellPartialYIterate n F) (x, y)) y := by
        have hfa := (hjet.contDiffAt (x := (x, y))).differentiableAt (by simp)
        exact hfa.hasFDerivAt.comp_hasDerivAt y
          ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
      simpa [shellPartialYIterate] using hderiv.deriv

/-- The source-scale shell propagator is smooth because it is a dilation and scalar multiple of
the smooth unit profile. -/
theorem referenceDensityShellProfilePropagator_contDiff_all
    (h : ℤ) (chirality : Bool) :
    ContDiff ℝ ∞ (referenceDensityShellProfilePropagator h chirality) := by
  let s : ℝ := (2 : ℝ) ^ (-h)
  have hcomp : ContDiff ℝ ∞
      (fun q => referenceDensityShellProfilePropagator 0 chirality (s • q)) :=
    (referenceDensityShellProfilePropagator_zero_contDiff chirality).comp
      (contDiff_id.const_smul s)
  have hmul : ContDiff ℝ ∞
      (fun q => (s : ℂ) * referenceDensityShellProfilePropagator 0 chirality (s • q)) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (s : ℂ))).mul hcomp
  have heq : referenceDensityShellProfilePropagator h chirality =
      fun q => (s : ℂ) * referenceDensityShellProfilePropagator 0 chirality (s • q) := by
    funext q
    simpa [s] using referenceDensityShellProfilePropagator_rescale h chirality q
  rw [heq]
  exact hmul

/-- The shell-scale Gevrey bound on the first coordinate holds on every horizontal slice. -/
theorem referenceDensityShellProfilePropagator_horizontal_slice_jets
    (h : ℤ) (chirality : Bool) (y : ℝ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ n x,
      ‖iteratedDeriv n (fun t => referenceDensityShellProfilePropagator h chirality (t, y)) x‖ ≤
        A * (2 : ℝ) ^ (-h) * (B * (2 : ℝ) ^ (-h)) ^ n *
          (Nat.factorial n : ℝ) ^ 2 := by
  obtain ⟨A, B, hA, hB, hjets⟩ :=
    referenceDensityShellProfilePropagator_scaled_coordinate_jets chirality
  refine ⟨A, B, hA, hB, ?_⟩
  intro n x
  rw [referenceDensityShellPartialXIterate_slice_iteratedDeriv
    (referenceDensityShellProfilePropagator h chirality)
    (referenceDensityShellProfilePropagator_contDiff_all h chirality) y n x]
  simpa [shellMultiPartial, shellPartialYIterate] using
    (hjets h (x, y) n).1

/-- The shell-scale Gevrey bound on the second coordinate holds on every vertical slice. -/
theorem referenceDensityShellProfilePropagator_vertical_slice_jets
    (h : ℤ) (chirality : Bool) (x : ℝ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ n y,
      ‖iteratedDeriv n (fun t => referenceDensityShellProfilePropagator h chirality (x, t)) y‖ ≤
        A * (2 : ℝ) ^ (-h) * (B * (2 : ℝ) ^ (-h)) ^ n *
          (Nat.factorial n : ℝ) ^ 2 := by
  obtain ⟨A, B, hA, hB, hjets⟩ :=
    referenceDensityShellProfilePropagator_scaled_coordinate_jets chirality
  refine ⟨A, B, hA, hB, ?_⟩
  intro n y
  rw [referenceDensityShellPartialYIterate_slice_iteratedDeriv
    (referenceDensityShellProfilePropagator h chirality)
    (referenceDensityShellProfilePropagator_contDiff_all h chirality) x n y]
  simpa [shellMultiPartial, shellPartialXIterate] using
    (hjets h (x, y) n).2

/-- Adding one horizontal lattice step adds exactly one physical mesh width to momentum. -/
theorem referenceDensityShellMomentum_add_unitX (L : ℝ) (k : ℤ × ℤ) :
    referenceDensityShellMomentum L (k + (1, 0)) =
      referenceDensityShellMomentum L k + (2 * Real.pi / L, 0) := by
  unfold referenceDensityShellMomentum referenceDensityPhysicalModeMomentum
    referenceDensityModeCoordinate
  ext <;> simp [Prod.smul_mk] <;> ring

/-- Sampling the continuous shell profile on the shifted torus carrier is the discrete shell
propagator. -/
theorem referenceDensityShellPropagator_eq_profile_sample
    (L : ℝ) (h : ℤ) (chirality : Bool) (k : ℤ × ℤ) :
    referenceDensityShellPropagator L h chirality k =
      referenceDensityShellProfilePropagator h chirality
        (referenceDensityShellMomentum L k) := by
  rfl

/-- Repeated forward differences of the sampled shell agree exactly with differences of its
horizontal momentum slice. -/
theorem referenceDensityIteratedForwardDifference_shell_eq_horizontal_slice
    (L : ℝ) (h : ℤ) (chirality : Bool) (m : ℕ) (k : ℤ × ℤ) :
    referenceDensityIteratedForwardDifference (1, 0) m
        (referenceDensityShellPropagator L h chirality) k =
      referenceDensityIteratedRealForwardDifference (2 * Real.pi / L) m
        (fun t => referenceDensityShellProfilePropagator h chirality
          (t, (referenceDensityShellMomentum L k).2))
        (referenceDensityShellMomentum L k).1 := by
  induction m generalizing k with
  | zero =>
      rw [referenceDensityIteratedForwardDifference,
        referenceDensityIteratedRealForwardDifference,
        referenceDensityShellPropagator_eq_profile_sample]
  | succ m ih =>
      rw [referenceDensityIteratedForwardDifference,
        referenceDensityForwardDifference,
        referenceDensityIteratedRealForwardDifference,
        referenceDensityRealForwardDifference]
      rw [ih (k + (1, 0)), ih k]
      rw [referenceDensityShellMomentum_add_unitX]
      simp [referenceDensityShellMomentum_add_unitX, add_assoc]

/-- Every horizontal discrete shell difference inherits the factorial-square derivative bound.
The step is exactly the physical mesh `2π/L`. -/
theorem referenceDensityIteratedForwardDifference_shell_horizontal_bound
    (L : ℝ) (hL : 0 < L) (h : ℤ) (chirality : Bool) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ m k, ‖referenceDensityIteratedForwardDifference (1, 0) m
          (referenceDensityShellPropagator L h chirality) k‖ ≤
        A * (2 : ℝ) ^ (-h) *
          (B * (2 : ℝ) ^ (-h) * (2 * Real.pi / L)) ^ m *
            (Nat.factorial m : ℝ) ^ 2 := by
  obtain ⟨A, B, hA, hB, hjets⟩ :=
    referenceDensityShellProfilePropagator_scaled_coordinate_jets chirality
  have hcont := referenceDensityShellProfilePropagator_contDiff_all h chirality
  refine ⟨A, B, hA, hB, ?_⟩
  intro m k
  let y := (referenceDensityShellMomentum L k).2
  let f : ℝ → ℂ := fun t => referenceDensityShellProfilePropagator h chirality (t, y)
  have hslice : ContDiff ℝ ∞ f := by
    exact hcont.comp (contDiff_id.prodMk contDiff_const)
  have hderiv (n : ℕ) (t : ℝ) :
      ‖iteratedDeriv n f t‖ ≤
        A * (2 : ℝ) ^ (-h) * (B * (2 : ℝ) ^ (-h)) ^ n *
          (Nat.factorial n : ℝ) ^ 2 := by
    rw [referenceDensityShellPartialXIterate_slice_iteratedDeriv
      (referenceDensityShellProfilePropagator h chirality) hcont y n t]
    simpa [f, y, shellMultiPartial, shellPartialYIterate] using
      (hjets h (t, y) n).1
  have hdiff := referenceDensityIteratedRealForwardDifference_norm_le_factorialSquare
    m (2 * Real.pi / L) (A * (2 : ℝ) ^ (-h)) (B * (2 : ℝ) ^ (-h))
    f hslice hderiv (referenceDensityShellMomentum L k).1
  rw [referenceDensityIteratedForwardDifference_shell_eq_horizontal_slice]
  have hδ : 0 < 2 * Real.pi / L := div_pos (by positivity) hL
  simpa [f, y, mul_assoc, abs_of_pos hδ] using hdiff

/-- If an iterated horizontal difference is nonzero, at least one of the original samples in
its finite difference stencil is nonzero. -/
theorem referenceDensityIteratedForwardDifference_nonzero_has_stencil_sample
    (m : ℕ) (f : ℤ × ℤ → ℂ) (k : ℤ × ℤ)
    (hk : referenceDensityIteratedForwardDifference (1, 0) m f k ≠ 0) :
    ∃ j : ℕ, j ≤ m ∧ f (k + ((j : ℤ), 0)) ≠ 0 := by
  induction m generalizing k with
  | zero =>
      refine ⟨0, le_rfl, ?_⟩
      cases k with
      | mk k₁ k₂ =>
          simpa [referenceDensityIteratedForwardDifference] using hk
  | succ m ih =>
      have hdiff := hk
      rw [referenceDensityIteratedForwardDifference, referenceDensityForwardDifference] at hdiff
      by_cases hshift :
          referenceDensityIteratedForwardDifference (1, 0) m f (k + (1, 0)) ≠ 0
      · obtain ⟨j, hj, hfj⟩ := ih (k + (1, 0)) hshift
        refine ⟨j + 1, by omega, ?_⟩
        have hindex : (k + (1, 0)) + ((j : ℤ), 0) =
            k + (((j + 1 : ℕ) : ℤ), 0) := by
          ext <;> simp [Int.natCast_succ, add_assoc] <;> omega
        rw [← hindex]
        exact hfj
      · have hshift0 :
            referenceDensityIteratedForwardDifference (1, 0) m f (k + (1, 0)) = 0 :=
          not_ne_iff.mp hshift
        have hbase : referenceDensityIteratedForwardDifference (1, 0) m f k ≠ 0 := by
          intro hz
          apply hdiff
          simp [hshift0, hz]
        obtain ⟨j, hj, hfj⟩ := ih k hbase
        exact ⟨j, by omega, hfj⟩

/-- Integer horizontal shifts act on the physical carrier by the corresponding number of mesh
widths. -/
theorem referenceDensityShellMomentum_add_nat_unitX
    (L : ℝ) (k : ℤ × ℤ) (j : ℕ) :
    referenceDensityShellMomentum L (k + ((j : ℤ), 0)) =
      referenceDensityShellMomentum L k + ((j : ℝ) * (2 * Real.pi / L), 0) := by
  induction j with
  | zero =>
      cases k with
      | mk k₁ k₂ =>
          simp [referenceDensityShellMomentum, referenceDensityPhysicalModeMomentum,
            referenceDensityModeCoordinate]
  | succ j ih =>
      have hindex : k + ((↑(j + 1) : ℤ), 0) =
          (k + ((↑j : ℤ), 0)) + (1, 0) := by
        ext <;> simp [Int.natCast_succ, add_assoc] <;> omega
      rw [hindex, referenceDensityShellMomentum_add_unitX, ih]
      ext <;> simp [Nat.cast_succ] <;> ring

/-- Every source shell at or below the ultraviolet scale lies inside the retained-mode support.
The strict outer annulus bound for the shell and the radius-two support of the smooth UV cutoff
give the inclusion when `h ≤ N`. -/
theorem referenceDensityShellPropagator_nonzero_mem_retainedModeSet
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (chirality : Bool)
    (hN : h ≤ (N : ℤ)) (k : ℤ × ℤ)
    (hk : referenceDensityShellPropagator L h chirality k ≠ 0) :
    k ∈ referenceDensityRetainedModeSet L N := by
  have hcut : referenceDensityShellCutoff L h k ≠ 0 := by
    intro hzero
    apply hk
    simp [referenceDensityShellPropagator, hzero]
  have hsupp := referenceDensityShellCutoff_ne_zero_support L h k hcut
  have hpow : (2 : ℝ) ^ (h + 1) ≤ 2 * (2 : ℝ) ^ (N : ℤ) := by
    calc
      (2 : ℝ) ^ (h + 1) ≤ (2 : ℝ) ^ ((N : ℤ) + 1) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = 2 * (2 : ℝ) ^ (N : ℤ) := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        ring
  have hscale : 0 < (2 : ℝ) ^ (N : ℤ) := zpow_pos (by norm_num) _
  have hscaled :
      momentumNorm (((2 : ℝ) ^ (N : ℤ))⁻¹ • referenceDensityShellMomentum L k) < 2 := by
    change momentumNorm
      (((2 : ℝ) ^ (N : ℤ))⁻¹ * (referenceDensityShellMomentum L k).1,
        ((2 : ℝ) ^ (N : ℤ))⁻¹ * (referenceDensityShellMomentum L k).2) < 2
    rw [momentumNorm_scale _ _ (inv_pos.mpr hscale)]
    calc
      ((2 : ℝ) ^ (N : ℤ))⁻¹ * momentumNorm (referenceDensityShellMomentum L k) <
          ((2 : ℝ) ^ (N : ℤ))⁻¹ * (2 : ℝ) ^ (h + 1) :=
        mul_lt_mul_of_pos_left hsupp.2 (inv_pos.mpr hscale)
      _ ≤ ((2 : ℝ) ^ (N : ℤ))⁻¹ * (2 * (2 : ℝ) ^ (N : ℤ)) :=
        mul_le_mul_of_nonneg_left hpow (le_of_lt (inv_pos.mpr hscale))
      _ = 2 := by field_simp [ne_of_gt hscale]
  have hnormSq :
      momentumNorm (((2 : ℝ) ^ (N : ℤ))⁻¹ • referenceDensityShellMomentum L k) ^ 2 =
        (((2 : ℝ) ^ (N : ℤ))⁻¹ • referenceDensityShellMomentum L k).1 ^ 2 +
          (((2 : ℝ) ^ (N : ℤ))⁻¹ • referenceDensityShellMomentum L k).2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have harg : 0 <
      (4 - ((((2 : ℝ) ^ (N : ℤ))⁻¹ • referenceDensityShellMomentum L k).1 ^ 2 +
        (((2 : ℝ) ^ (N : ℤ))⁻¹ • referenceDensityShellMomentum L k).2 ^ 2)) / 3 := by
    have hnormNonneg := momentumNorm_nonneg
      (((2 : ℝ) ^ (N : ℤ))⁻¹ • referenceDensityShellMomentum L k)
    nlinarith [hnormSq, hscaled]
  have hcutoff : referenceDensityCutoffMultiplier L N k ≠ 0 := by
    change honeycombShellCutoff
      (((2 : ℝ) ^ (N : ℕ))⁻¹ • referenceDensityShellMomentum L k) ≠ 0
    have hscaleEq : (2 : ℝ) ^ (N : ℕ) = (2 : ℝ) ^ (N : ℤ) := by norm_cast
    rw [hscaleEq]
    unfold honeycombShellCutoff
    exact ne_of_gt (Real.smoothTransition.pos_of_pos harg)
  exact hcutoff

/-- A nonzero horizontal `m`th shell difference is supported in the original shell ball enlarged
by at most `m` physical mesh widths. -/
theorem referenceDensityIteratedForwardDifference_shell_nonzero_in_ball
    (L : ℝ) (hL : 0 < L) (h : ℤ) (chirality : Bool) (m : ℕ)
    (k : ℤ × ℤ)
    (hk : referenceDensityIteratedForwardDifference (1, 0) m
      (referenceDensityShellPropagator L h chirality) k ≠ 0) :
    momentumNorm (referenceDensityShellMomentum L k) ≤
      Real.sqrt 2 * ((2 : ℝ) ^ (h + 1) + (m : ℝ) * (2 * Real.pi / L)) := by
  obtain ⟨j, hj, hsample⟩ :=
    referenceDensityIteratedForwardDifference_nonzero_has_stencil_sample m
      (referenceDensityShellPropagator L h chirality) k hk
  have hsupport := referenceDensityShellCutoff_ne_zero_support L h
    (k + ((j : ℤ), 0)) (by
      intro hz
      apply hsample
      simp [referenceDensityShellPropagator, hz])
  have hshift := referenceDensityShellMomentum_add_nat_unitX L k j
  let δ : ℝ := 2 * Real.pi / L
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hvec : referenceDensityShellMomentum L k =
      referenceDensityShellMomentum L (k + ((j : ℤ), 0)) - ((j : ℝ) * δ, (0 : ℝ)) := by
    rw [hshift]
    ext <;> simp [δ] <;> ring
  have hn : ‖referenceDensityShellMomentum L k‖ ≤
      ‖referenceDensityShellMomentum L (k + ((j : ℤ), 0))‖ +
        ‖((j : ℝ) * δ, (0 : ℝ))‖ := by
    rw [hvec]
    exact norm_sub_le _ _
  have hstepNorm : ‖((j : ℝ) * δ, (0 : ℝ))‖ = (j : ℝ) * δ := by
    have hjδ : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg j) hδ.le
    rw [Prod.norm_def]
    simp only [Real.norm_eq_abs, abs_zero, abs_of_nonneg hjδ]
    exact max_eq_left hjδ
  have hjReal : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
  have hnormBound : ‖referenceDensityShellMomentum L k‖ ≤
      (2 : ℝ) ^ (h + 1) + (m : ℝ) * δ := by
    rw [hstepNorm] at hn
    calc
      ‖referenceDensityShellMomentum L k‖ ≤
          ‖referenceDensityShellMomentum L (k + ((j : ℤ), 0))‖ + (j : ℝ) * δ := hn
      _ ≤ (2 : ℝ) ^ (h + 1) + (m : ℝ) * δ := by
        have hjδ : (j : ℝ) * δ ≤ (m : ℝ) * δ :=
          mul_le_mul_of_nonneg_right hjReal hδ.le
        exact add_le_add
          ((momentumProductNorm_le _).trans hsupport.2.le) hjδ
  have hmomentum := momentumNorm_le_sqrt_two_mul_productNorm
    (referenceDensityShellMomentum L k)
  calc
    momentumNorm (referenceDensityShellMomentum L k) ≤
        Real.sqrt 2 * ‖referenceDensityShellMomentum L k‖ := hmomentum
    _ ≤ Real.sqrt 2 * ((2 : ℝ) ^ (h + 1) + (m : ℝ) * δ) :=
      mul_le_mul_of_nonneg_left hnormBound (Real.sqrt_nonneg _)
    _ = Real.sqrt 2 * ((2 : ℝ) ^ (h + 1) + (m : ℝ) * (2 * Real.pi / L)) := by
      simp [δ]

/-- The support of every iterated shell difference is a finite shifted-lattice set, uniformly in
the Fourier cutoff. -/
theorem referenceDensityIteratedForwardDifference_shell_support_finite
    (L : ℝ) (hL : 1 ≤ L) (h : ℤ) (chirality : Bool) (m : ℕ) :
    (Function.support (referenceDensityIteratedForwardDifference (1, 0) m
      (referenceDensityShellPropagator L h chirality))).Finite := by
  let R : ℝ := Real.sqrt 2 *
    ((2 : ℝ) ^ (h + 1) + (m : ℝ) * (2 * Real.pi / L))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hball := referenceDensityShiftedLatticeBall_ncard_le L R hL hR
  apply hball.1.subset
  intro k hk
  have hpoint : referenceDensityIteratedForwardDifference (1, 0) m
      (referenceDensityShellPropagator L h chirality) k ≠ 0 := by
    simpa [Function.mem_support] using hk
  exact referenceDensityIteratedForwardDifference_shell_nonzero_in_ball
    L (lt_of_lt_of_le (by norm_num) hL) h chirality m k hpoint

/-- Fourier characters multiplied by every iterated shell difference are summable, since the
discrete shell has finite support and each difference enlarges its stencil only finitely. -/
theorem referenceDensityIteratedForwardDifference_shell_character_summable
    (L : ℝ) (hL : 1 ≤ L) (h : ℤ) (chirality : Bool) (m : ℕ)
    (x : ℝ × ℝ) :
    Summable (fun k : ℤ × ℤ =>
      referenceDensityIteratedForwardDifference (1, 0) m
        (referenceDensityShellPropagator L h chirality) k *
          Complex.exp (referenceDensityTorusRawFourierPhase L k x)) := by
  have hfinite := referenceDensityIteratedForwardDifference_shell_support_finite
    L hL h chirality m
  apply summable_of_hasFiniteSupport
  apply hfinite.subset
  intro k hk
  change (referenceDensityIteratedForwardDifference (1, 0) m
      (referenceDensityShellPropagator L h chirality) k *
        Complex.exp (referenceDensityTorusRawFourierPhase L k x)) ≠ 0 at hk
  change referenceDensityIteratedForwardDifference (1, 0) m
      (referenceDensityShellPropagator L h chirality) k ≠ 0
  intro hzero
  apply hk
  simp [hzero]

/-- Below the UV endpoint, the finite retained-mode shell is exactly the full shifted-lattice
Fourier sum because the shell annulus is strictly inside the radius-two UV support. -/
theorem referenceDensityFiniteTorusShellKernel_eq_full_tsum
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (hN : h ≤ (N : ℤ))
    (chirality : Bool) (x : ℝ × ℝ) :
    referenceDensityFiniteTorusShellKernel L hL N h chirality x =
      ((L : ℂ) ^ 2)⁻¹ *
        ∑' k : ℤ × ℤ,
          referenceDensityShellPropagator L h chirality k *
            Complex.exp (referenceDensityTorusRawFourierPhase L k x) := by
  classical
  let f : ℤ × ℤ → ℂ := fun k =>
    referenceDensityShellPropagator L h chirality k *
      Complex.exp (referenceDensityTorusRawFourierPhase L k x)
  have hsupport : Function.support f ⊆ referenceDensityRetainedModeSet L N := by
    intro k hk
    change (referenceDensityShellPropagator L h chirality k *
      Complex.exp (referenceDensityTorusRawFourierPhase L k x)) ≠ 0 at hk
    have hprop : referenceDensityShellPropagator L h chirality k ≠ 0 := by
      intro hz
      apply hk
      simp [hz]
    exact referenceDensityShellPropagator_nonzero_mem_retainedModeSet
      L hL N h chirality hN k hprop
  have hrestrict :
      (∑' k : ReferenceDensityRetainedMode L hL N, f k.1) = ∑' k : ℤ × ℤ, f k :=
    tsum_subtype_eq_of_support_subset (f := f) (s := referenceDensityRetainedModeSet L N)
      hsupport
  have hfinite :
      (∑ k : ReferenceDensityRetainedMode L hL N,
        Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x) *
          referenceDensityShellPropagator L h chirality k.1) =
        ∑' k : ReferenceDensityRetainedMode L hL N, f k.1 := by
    calc
      _ = ∑ k : ReferenceDensityRetainedMode L hL N, f k.1 := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [f, mul_comm]
      _ = _ := by
        rw [← tsum_fintype
          (L := SummationFilter.unconditional (ReferenceDensityRetainedMode L hL N))]
  unfold referenceDensityFiniteTorusShellKernel
  rw [hfinite, hrestrict]

/-- The shifted shell differences retain finite support after multiplying the character, including
the translated sequence needed on the shifted side of summation by parts. -/
theorem referenceDensityIteratedForwardDifference_shell_shifted_character_summable
    (L : ℝ) (hL : 1 ≤ L) (h : ℤ) (chirality : Bool) (m : ℕ)
    (x : ℝ × ℝ) :
    Summable (fun k : ℤ × ℤ =>
      referenceDensityIteratedForwardDifference (1, 0) m
        (referenceDensityShellPropagator L h chirality) (k + (1, 0)) *
          Complex.exp (referenceDensityTorusRawFourierPhase L k x)) := by
  have hfinite := referenceDensityIteratedForwardDifference_shell_support_finite
    L hL h chirality m
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.addRight (1, 0)
  have hpre : e ⁻¹' Function.support (referenceDensityIteratedForwardDifference (1, 0) m
      (referenceDensityShellPropagator L h chirality)) |>.Finite :=
    Set.Finite.preimage_embedding e.toEmbedding hfinite
  apply summable_of_hasFiniteSupport
  apply hpre.subset
  intro k hk
  change (referenceDensityIteratedForwardDifference (1, 0) m
      (referenceDensityShellPropagator L h chirality) (k + (1, 0)) *
        Complex.exp (referenceDensityTorusRawFourierPhase L k x)) ≠ 0 at hk
  change referenceDensityIteratedForwardDifference (1, 0) m
      (referenceDensityShellPropagator L h chirality) (k + (1, 0)) ≠ 0
  intro hz
  apply hk
  simp [hz]

/-- The horizontal phase character for a torus lift. -/
noncomputable def referenceDensityTorusHorizontalCharacter (L : ℝ) (x : ℝ × ℝ) : ℂ :=
  Complex.exp (-Complex.I * (((2 * Real.pi / L) * x.1 : ℝ) : ℂ))

/-- Shifting the antiperiodic mode by one horizontal lattice unit changes the Fourier character
by the inverse of `referenceDensityTorusHorizontalCharacter`. -/
theorem referenceDensityTorusRawFourierPhase_sub_unitX
    (L : ℝ) (hL : 0 < L) (k : ℤ × ℤ) (x : ℝ × ℝ) :
    referenceDensityTorusRawFourierPhase L (k - (1, 0)) x =
      referenceDensityTorusRawFourierPhase L k x +
        Complex.I * (((2 * Real.pi / L) * x.1 : ℝ) : ℂ) := by
  have hmom : referenceDensityShellMomentum L (k - (1, 0)) =
      referenceDensityShellMomentum L k - (2 * Real.pi / L, (0 : ℝ)) := by
    have hadd := referenceDensityShellMomentum_add_unitX L (k - (1, 0))
    have hi : (k - (1, 0)) + (1, 0) = k := by ext <;> simp
    rw [hi] at hadd
    rw [hadd]
    ext <;> simp <;> ring
  unfold referenceDensityTorusRawFourierPhase
  have hdot :
      (referenceDensityShellMomentum L (k - (1, 0))).1 * x.1 +
          (referenceDensityShellMomentum L (k - (1, 0))).2 * x.2 =
        ((referenceDensityShellMomentum L k).1 * x.1 +
          (referenceDensityShellMomentum L k).2 * x.2) - (2 * Real.pi / L) * x.1 := by
    rw [hmom]
    simp
    ring
  rw [hdot]
  push_cast
  ring

/-- The horizontal character increment is bounded below by the linear displacement on the
fundamental square. -/
theorem referenceDensityTorusHorizontalCharacter_increment_lower
    (L : ℝ) (hL : 0 < L) (x : ℝ × ℝ) (hx : |x.1| ≤ L / 2) :
    4 * |x.1| / L ≤
      ‖(referenceDensityTorusHorizontalCharacter L x)⁻¹ - 1‖ := by
  let θ : ℝ := (2 * Real.pi / L) * x.1
  have hθabs : |θ / 2| = Real.pi * |x.1| / L := by
    dsimp [θ]
    rw [show (2 * Real.pi / L * x.1) / 2 = Real.pi * x.1 / L by field_simp,
      abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hL]
  have hθbound : |θ / 2| ≤ Real.pi / 2 := by
    rw [hθabs]
    have hmul : Real.pi * |x.1| ≤ Real.pi * (L / 2) :=
      mul_le_mul_of_nonneg_left hx Real.pi_pos.le
    calc
      Real.pi * |x.1| / L ≤ Real.pi * (L / 2) / L :=
        div_le_div_of_nonneg_right hmul hL.le
      _ = Real.pi / 2 := by field_simp [ne_of_gt hL]
  have hqinv : (referenceDensityTorusHorizontalCharacter L x)⁻¹ =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    dsimp [referenceDensityTorusHorizontalCharacter, θ]
    simp [Complex.exp_neg]
  have hnorm :
      ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one]
    simp [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsine := Real.mul_abs_le_abs_sin hθbound
  rw [hqinv, hnorm]
  calc
    4 * |x.1| / L = 4 / Real.pi * (Real.pi * |x.1| / L) := by
      field_simp [ne_of_gt Real.pi_pos]
    _ = 4 / Real.pi * |θ / 2| := by rw [hθabs]
    _ ≤ 2 * |Real.sin (θ / 2)| := by
      calc
        4 / Real.pi * |θ / 2| = 2 * (2 / Real.pi * |θ / 2|) := by ring
        _ ≤ 2 * |Real.sin (θ / 2)| :=
          mul_le_mul_of_nonneg_left hsine (by norm_num)

/-- A finitely supported complex sum is bounded by the support cardinality times a uniform term
bound. -/
theorem referenceDensityNormTsum_le_finiteSupportCard_mul_bound
    {α : Type*} [DecidableEq α] (f : α → ℂ)
    (hfinite : (Function.support f).Finite) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ a, ‖f a‖ ≤ M) :
    ‖∑' a, f a‖ ≤ (hfinite.toFinset.card : ℝ) * M := by
  have hsum : Summable f := summable_of_hasFiniteSupport hfinite
  calc
    ‖∑' a, f a‖ ≤ ∑' a, ‖f a‖ := norm_tsum_le_tsum_norm hsum.norm
    _ = ∑ a ∈ hfinite.toFinset, ‖f a‖ := by
      rw [tsum_eq_sum (s := hfinite.toFinset)]
      intro a ha
      have hnot : a ∉ Function.support f := by
        simpa using ha
      have hz : f a = 0 := by
        simpa [Function.mem_support] using hnot
      simp [hz]
    _ ≤ ∑ _a ∈ hfinite.toFinset, M := by
      apply Finset.sum_le_sum
      intro a ha
      exact hbound a
    _ = (hfinite.toFinset.card : ℝ) * M := by simp

/-- A nonempty difference stencil forces its shell scale above the antiperiodic infrared floor. -/
theorem referenceDensityIteratedForwardDifference_shell_support_scale_lower
    (L : ℝ) (hL : 1 ≤ L) (h : ℤ) (chirality : Bool) (m : ℕ)
    (hne : (Function.support (referenceDensityIteratedForwardDifference (1, 0) m
      (referenceDensityShellPropagator L h chirality))).Nonempty) :
    (1 / 2 : ℝ) < L * (2 : ℝ) ^ h := by
  rcases hne with ⟨k, hk⟩
  have hdiff : referenceDensityIteratedForwardDifference (1, 0) m
      (referenceDensityShellPropagator L h chirality) k ≠ 0 := by
    simpa [Function.mem_support] using hk
  obtain ⟨j, hj, hsample⟩ :=
    referenceDensityIteratedForwardDifference_nonzero_has_stencil_sample m
      (referenceDensityShellPropagator L h chirality) k hdiff
  have hcut : referenceDensityShellCutoff L h (k + ((j : ℤ), 0)) ≠ 0 := by
    intro hz
    apply hsample
    simp [referenceDensityShellPropagator, hz]
  exact referenceDensityShellCutoff_ne_zero_scale_lower L
    (lt_of_lt_of_le (by norm_num) hL) h (k + ((j : ℤ), 0)) hcut

/-- The stencil support count is controlled by the physical shell area times a quadratic factor
in the difference order. The scale-floor hypothesis is automatic whenever that support is
nonempty. -/
theorem referenceDensityIteratedForwardDifference_shell_support_card_le
    (L : ℝ) (hL : 1 ≤ L) (h : ℤ) (chirality : Bool) (m : ℕ)
    (hscale : (1 / 2 : ℝ) < L * (2 : ℝ) ^ h) :
    ((Function.support (referenceDensityIteratedForwardDifference (1, 0) m
      (referenceDensityShellPropagator L h chirality))).ncard : ℝ) ≤
      128000 * (L * (2 : ℝ) ^ h) ^ 2 * (1 + (m : ℝ) ^ 2) := by
  let R : ℝ := Real.sqrt 2 *
    ((2 : ℝ) ^ (h + 1) + (m : ℝ) * (2 * Real.pi / L))
  let S : ℝ := L * (2 : ℝ) ^ h
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hball := referenceDensityShiftedLatticeBall_ncard_le L R hL hR
  have hsubset : Function.support (referenceDensityIteratedForwardDifference (1, 0) m
      (referenceDensityShellPropagator L h chirality)) ⊆
      referenceDensityShiftedLatticeBall L R := by
    intro k hk
    have hpoint : referenceDensityIteratedForwardDifference (1, 0) m
        (referenceDensityShellPropagator L h chirality) k ≠ 0 := by
      simpa [Function.mem_support] using hk
    exact referenceDensityIteratedForwardDifference_shell_nonzero_in_ball
      L hLpos h chirality m k hpoint
  have hcard := Set.ncard_le_ncard hsubset hball.1
  have hpow : (2 : ℝ) ^ (h + 1) = 2 * (2 : ℝ) ^ h := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp
    ring
  have hLR : L * R ≤ 4 * S + 16 * (m : ℝ) := by
    have hsqrt : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hcalc : L * R ≤ 2 * (L * (2 : ℝ) ^ (h + 1) + (m : ℝ) * (2 * Real.pi)) := by
      dsimp [R]
      calc
        L * (Real.sqrt 2 *
            ((2 : ℝ) ^ (h + 1) + (m : ℝ) * (2 * Real.pi / L))) ≤
          L * (2 * ((2 : ℝ) ^ (h + 1) + (m : ℝ) * (2 * Real.pi / L))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsqrt (by positivity)) hLpos.le
        _ = 2 * (L * (2 : ℝ) ^ (h + 1) + (m : ℝ) * (2 * Real.pi)) := by
          field_simp [ne_of_gt hLpos]
    calc
      L * R ≤ 2 * (L * (2 : ℝ) ^ (h + 1) + (m : ℝ) * (2 * Real.pi)) := hcalc
      _ = 4 * S + 4 * Real.pi * (m : ℝ) := by rw [hpow]; dsimp [S]; ring
      _ ≤ 4 * S + 16 * (m : ℝ) := by
        have hpiM : Real.pi * (m : ℝ) ≤ 4 * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hpi.le (Nat.cast_nonneg m)
        nlinarith [hpiM]
  have hSpos : 0 < S := by dsimp [S]; positivity
  have hSfloor : 1 ≤ 4 * S ^ 2 := by nlinarith [hscale]
  have hsq : (L * R) ^ 2 ≤ (4 * S + 16 * (m : ℝ)) ^ 2 := by
    exact (sq_le_sq₀ (by positivity) (by positivity)).2 hLR
  have hcross : 128 * S * (m : ℝ) ≤ 64 * S ^ 2 + 64 * (m : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (8 * S - 8 * (m : ℝ))]
  have hmterm : (m : ℝ) ^ 2 ≤ 4 * S ^ 2 * (m : ℝ) ^ 2 := by
    calc
      (m : ℝ) ^ 2 = 1 * (m : ℝ) ^ 2 := by ring
      _ ≤ 4 * S ^ 2 * (m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hSfloor (sq_nonneg (m : ℝ))
  have hquadratic :
      (4 * S + 16 * (m : ℝ)) ^ 2 + 1 ≤
        1280 * S ^ 2 * (1 + (m : ℝ) ^ 2) := by
    nlinarith [hcross, hSfloor, hmterm]
  have hcount :
      ((referenceDensityShiftedLatticeBall L R).ncard : ℝ) ≤
        100 * ((L * R) ^ 2 + 1) := hball.2
  have hcast :
      ((Function.support (referenceDensityIteratedForwardDifference (1, 0) m
        (referenceDensityShellPropagator L h chirality))).ncard : ℝ) ≤
        ((referenceDensityShiftedLatticeBall L R).ncard : ℝ) := by exact_mod_cast hcard
  calc
    _ ≤ ((referenceDensityShiftedLatticeBall L R).ncard : ℝ) := hcast
    _ ≤ 100 * ((L * R) ^ 2 + 1) := hcount
    _ ≤ 100 * ((4 * S + 16 * (m : ℝ)) ^ 2 + 1) := by
      gcongr
    _ ≤ 128000 * S ^ 2 * (1 + (m : ℝ) ^ 2) := by nlinarith [hquadratic]

/-- The elementary polynomial loss from the enlarged stencil is absorbed by a fixed exponential
in the difference order. -/
theorem referenceDensity_one_add_nat_sq_le_four_pow (m : ℕ) :
    1 + (m : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      have hstep : 1 + ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (1 + (m : ℝ) ^ 2) := by
        norm_num [Nat.cast_succ]
        nlinarith [sq_nonneg (3 * (m : ℝ) - 1)]
      calc
        1 + ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (1 + (m : ℝ) ^ 2) := hstep
        _ ≤ 4 * (4 : ℝ) ^ m := by gcongr
        _ = (4 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

/-- Uniform factorial-square moments for the full shifted-lattice Fourier sum of a shell. The
factor `L²` comes from the number of antiperiodic modes in the enlarged finite-difference stencil;
it cancels the torus normalization in the shell kernel. -/
theorem referenceDensityIteratedForwardDifference_shell_character_norm_bound_uniform
    (chirality : Bool) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ L, 1 ≤ L → ∀ h x m,
      ‖∑' k : ℤ × ℤ,
        referenceDensityIteratedForwardDifference (1, 0) m
          (referenceDensityShellPropagator L h chirality) k *
            Complex.exp (referenceDensityTorusRawFourierPhase L k x)‖ ≤
        A * L ^ 2 * (2 : ℝ) ^ h *
          (B * (2 : ℝ) ^ (-h) / L) ^ m * (Nat.factorial m : ℝ) ^ 2 := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hjets⟩ :=
    referenceDensityShellProfilePropagator_scaled_coordinate_jets chirality
  refine ⟨128000 * A₀, 8 * Real.pi * B₀, by positivity, by positivity, ?_⟩
  intro L hL h x m
  have hcont := referenceDensityShellProfilePropagator_contDiff_all h chirality
  have hpoint (k : ℤ × ℤ) :
      ‖referenceDensityIteratedForwardDifference (1, 0) m
          (referenceDensityShellPropagator L h chirality) k‖ ≤
        A₀ * (2 : ℝ) ^ (-h) *
          (B₀ * (2 : ℝ) ^ (-h) * (2 * Real.pi / L)) ^ m *
            (Nat.factorial m : ℝ) ^ 2 := by
    let y := (referenceDensityShellMomentum L k).2
    let f : ℝ → ℂ := fun t => referenceDensityShellProfilePropagator h chirality (t, y)
    have hslice : ContDiff ℝ ∞ f := by
      exact hcont.comp (contDiff_id.prodMk contDiff_const)
    have hderiv (n : ℕ) (t : ℝ) :
        ‖iteratedDeriv n f t‖ ≤
          A₀ * (2 : ℝ) ^ (-h) * (B₀ * (2 : ℝ) ^ (-h)) ^ n *
            (Nat.factorial n : ℝ) ^ 2 := by
      rw [referenceDensityShellPartialXIterate_slice_iteratedDeriv
        (referenceDensityShellProfilePropagator h chirality) hcont y n t]
      simpa [f, y, shellMultiPartial, shellPartialYIterate] using
        (hjets h (t, y) n).1
    have hdiff := referenceDensityIteratedRealForwardDifference_norm_le_factorialSquare
      m (2 * Real.pi / L) (A₀ * (2 : ℝ) ^ (-h))
      (B₀ * (2 : ℝ) ^ (-h)) f hslice hderiv
      (referenceDensityShellMomentum L k).1
    rw [referenceDensityIteratedForwardDifference_shell_eq_horizontal_slice]
    have hδ : 0 < 2 * Real.pi / L := div_pos (by positivity) (lt_of_lt_of_le (by norm_num) hL)
    simpa [f, y, mul_assoc, abs_of_pos hδ] using hdiff
  let f : ℤ × ℤ → ℂ := fun k =>
    referenceDensityIteratedForwardDifference (1, 0) m
      (referenceDensityShellPropagator L h chirality) k *
        Complex.exp (referenceDensityTorusRawFourierPhase L k x)
  let M : ℝ := A₀ * (2 : ℝ) ^ (-h) *
    (B₀ * (2 : ℝ) ^ (-h) * (2 * Real.pi / L)) ^ m *
      (Nat.factorial m : ℝ) ^ 2
  have hM : 0 ≤ M := by positivity
  have hphase (k : ℤ × ℤ) :
      ‖Complex.exp (referenceDensityTorusRawFourierPhase L k x)‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (referenceDensityTorusRawFourierPhase L k x).re = 0 := by
      simp [referenceDensityTorusRawFourierPhase]
    simp [hre]
  have hbound (k : ℤ × ℤ) : ‖f k‖ ≤ M := by
    change ‖referenceDensityIteratedForwardDifference (1, 0) m
      (referenceDensityShellPropagator L h chirality) k *
        Complex.exp (referenceDensityTorusRawFourierPhase L k x)‖ ≤ M
    rw [norm_mul, hphase k, mul_one]
    exact hpoint k
  have hfiniteDiff := referenceDensityIteratedForwardDifference_shell_support_finite
    L hL h chirality m
  have hfiniteF : (Function.support f).Finite := by
    apply hfiniteDiff.subset
    intro k hk
    change (referenceDensityIteratedForwardDifference (1, 0) m
        (referenceDensityShellPropagator L h chirality) k *
          Complex.exp (referenceDensityTorusRawFourierPhase L k x)) ≠ 0 at hk
    change referenceDensityIteratedForwardDifference (1, 0) m
        (referenceDensityShellPropagator L h chirality) k ≠ 0
    intro hz
    apply hk
    simp [hz]
  have hsmall : ‖∑' k : ℤ × ℤ, f k‖ ≤
      (hfiniteF.toFinset.card : ℝ) * M :=
    referenceDensityNormTsum_le_finiteSupportCard_mul_bound f hfiniteF M hM hbound
  by_cases hne : (Function.support (referenceDensityIteratedForwardDifference (1, 0) m
      (referenceDensityShellPropagator L h chirality))).Nonempty
  · have hscale := referenceDensityIteratedForwardDifference_shell_support_scale_lower
      L hL h chirality m hne
    have hcard := referenceDensityIteratedForwardDifference_shell_support_card_le
      L hL h chirality m hscale
    have hcardF : (hfiniteF.toFinset.card : ℝ) ≤
        128000 * (L * (2 : ℝ) ^ h) ^ 2 * (1 + (m : ℝ) ^ 2) := by
      have hsubset : Function.support f ⊆ Function.support
          (referenceDensityIteratedForwardDifference (1, 0) m
            (referenceDensityShellPropagator L h chirality)) := by
        intro k hk
        change (referenceDensityIteratedForwardDifference (1, 0) m
          (referenceDensityShellPropagator L h chirality) k *
            Complex.exp (referenceDensityTorusRawFourierPhase L k x)) ≠ 0 at hk
        change referenceDensityIteratedForwardDifference (1, 0) m
          (referenceDensityShellPropagator L h chirality) k ≠ 0
        intro hz
        apply hk
        simp [hz]
      have hncard := Set.ncard_le_ncard hsubset hfiniteDiff
      have hcardF_eq : hfiniteF.toFinset.card = (Function.support f).ncard :=
        (Set.ncard_eq_toFinset_card (Function.support f) hfiniteF).symm
      have hcardDiff_eq : hfiniteDiff.toFinset.card =
          (Function.support (referenceDensityIteratedForwardDifference (1, 0) m
            (referenceDensityShellPropagator L h chirality))).ncard :=
        (Set.ncard_eq_toFinset_card _ hfiniteDiff).symm
      have hncardReal : ((Function.support f).ncard : ℝ) ≤
          ((Function.support (referenceDensityIteratedForwardDifference (1, 0) m
            (referenceDensityShellPropagator L h chirality))).ncard : ℝ) := by
        exact_mod_cast hncard
      rw [hcardF_eq]
      exact hncardReal.trans hcard
    have hSfactor :
        (L * (2 : ℝ) ^ h) ^ 2 * (2 : ℝ) ^ (-h) = L ^ 2 * (2 : ℝ) ^ h := by
      calc
        (L * (2 : ℝ) ^ h) ^ 2 * (2 : ℝ) ^ (-h) =
            L ^ 2 * ((2 : ℝ) ^ h * (2 : ℝ) ^ h * (2 : ℝ) ^ (-h)) := by ring
        _ = L ^ 2 * (2 : ℝ) ^ h := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀
            (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1
          congr 1
          omega
    have hbase : 4 * (B₀ * (2 : ℝ) ^ (-h) * (2 * Real.pi / L)) =
        (8 * Real.pi * B₀) * (2 : ℝ) ^ (-h) / L := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    have hfinal : (hfiniteF.toFinset.card : ℝ) * M ≤
        (128000 * A₀) * L ^ 2 * (2 : ℝ) ^ h *
          ((8 * Real.pi * B₀) * (2 : ℝ) ^ (-h) / L) ^ m *
            (Nat.factorial m : ℝ) ^ 2 := by
      calc
        _ ≤ (128000 * (L * (2 : ℝ) ^ h) ^ 2 * (1 + (m : ℝ) ^ 2)) * M :=
          mul_le_mul_of_nonneg_right hcardF hM
        _ = (128000 * A₀) * L ^ 2 * (2 : ℝ) ^ h *
            (B₀ * (2 : ℝ) ^ (-h) * (2 * Real.pi / L)) ^ m *
              (1 + (m : ℝ) ^ 2) * (Nat.factorial m : ℝ) ^ 2 := by
          dsimp [M]
          calc
            _ = (128000 * A₀) *
                ((L * (2 : ℝ) ^ h) ^ 2 * (2 : ℝ) ^ (-h)) *
                  (B₀ * (2 : ℝ) ^ (-h) * (2 * Real.pi / L)) ^ m *
                    (1 + (m : ℝ) ^ 2) * (Nat.factorial m : ℝ) ^ 2 := by ring
            _ = _ := by rw [hSfactor]; ring
        _ ≤ (128000 * A₀) * L ^ 2 * (2 : ℝ) ^ h *
            (B₀ * (2 : ℝ) ^ (-h) * (2 * Real.pi / L)) ^ m *
              (4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2 := by
          have hcoef : 0 ≤ (128000 * A₀) * L ^ 2 * (2 : ℝ) ^ h *
              (B₀ * (2 : ℝ) ^ (-h) * (2 * Real.pi / L)) ^ m *
                (Nat.factorial m : ℝ) ^ 2 := by positivity
          have hstep := mul_le_mul_of_nonneg_left
            (referenceDensity_one_add_nat_sq_le_four_pow m) hcoef
          calc
            _ = ((128000 * A₀) * L ^ 2 * (2 : ℝ) ^ h *
                  (B₀ * (2 : ℝ) ^ (-h) * (2 * Real.pi / L)) ^ m *
                    (Nat.factorial m : ℝ) ^ 2) * (1 + (m : ℝ) ^ 2) := by ring
            _ ≤ ((128000 * A₀) * L ^ 2 * (2 : ℝ) ^ h *
                  (B₀ * (2 : ℝ) ^ (-h) * (2 * Real.pi / L)) ^ m *
                    (Nat.factorial m : ℝ) ^ 2) * (4 : ℝ) ^ m := hstep
            _ = _ := by ring
        _ = (128000 * A₀) * L ^ 2 * (2 : ℝ) ^ h *
            ((8 * Real.pi * B₀) * (2 : ℝ) ^ (-h) / L) ^ m *
              (Nat.factorial m : ℝ) ^ 2 := by
          have hp :
              (B₀ * (2 : ℝ) ^ (-h) * (2 * Real.pi / L)) ^ m * (4 : ℝ) ^ m =
                ((8 * Real.pi * B₀) * (2 : ℝ) ^ (-h) / L) ^ m := by
            calc
              _ = ((B₀ * (2 : ℝ) ^ (-h) * (2 * Real.pi / L)) * 4) ^ m := by
                rw [← mul_pow]
              _ = (4 * (B₀ * (2 : ℝ) ^ (-h) * (2 * Real.pi / L))) ^ m := by
                congr 1
                ring
              _ = _ := by rw [hbase]
          calc
            _ = (128000 * A₀) * L ^ 2 * (2 : ℝ) ^ h *
                  ((B₀ * (2 : ℝ) ^ (-h) * (2 * Real.pi / L)) ^ m * 4 ^ m) *
                    (Nat.factorial m : ℝ) ^ 2 := by ring
            _ = _ := by rw [hp]
    simpa [f, M] using hsmall.trans hfinal
  · have hzero : ∀ k, referenceDensityIteratedForwardDifference (1, 0) m
        (referenceDensityShellPropagator L h chirality) k = 0 := by
      intro k
      by_contra hk
      exact hne ⟨k, by simpa [Function.mem_support] using hk⟩
    have hzeroF : ∀ k, f k = 0 := by intro k; simp [f, hzero k]
    simp [f, hzeroF]
    positivity

/-- For fixed torus, shell, and spatial point, the same factorial-square moments follow from
the uniform shell estimate above. -/
theorem referenceDensityIteratedForwardDifference_shell_character_norm_bound
    (L : ℝ) (hL : 1 ≤ L) (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ m,
      ‖∑' k : ℤ × ℤ,
        referenceDensityIteratedForwardDifference (1, 0) m
          (referenceDensityShellPropagator L h chirality) k *
            Complex.exp (referenceDensityTorusRawFourierPhase L k x)‖ ≤
        A * L ^ 2 * (2 : ℝ) ^ h *
          (B * (2 : ℝ) ^ (-h) / L) ^ m * (Nat.factorial m : ℝ) ^ 2 := by
  obtain ⟨A, B, hA, hB, hmoment⟩ :=
    referenceDensityIteratedForwardDifference_shell_character_norm_bound_uniform chirality
  refine ⟨A, B, hA, hB, ?_⟩
  intro m
  exact hmoment L hL h x m

/-- Uniform horizontal off-collision decay for every retained source shell, torus size, and
ultraviolet cutoff. Its constants come from the fixed unit-scale Gevrey profile. -/
theorem referenceDensityFiniteTorusShellKernel_horizontal_decay_uniform
    (chirality : Bool) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ (L : ℝ), 1 ≤ L →
      ∀ (hLpos : 0 < L) (N : ℕ) (h : ℤ), h ≤ (N : ℤ) →
      ∀ x : ℝ × ℝ, |x.1| ≤ L / 2 →
      ‖referenceDensityFiniteTorusShellKernel L hLpos N h chirality x‖ ≤
        A * (2 : ℝ) ^ h * Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * |x.1|)) := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hmomentAll⟩ :=
    referenceDensityIteratedForwardDifference_shell_character_norm_bound_uniform chirality
  have hc : 0 < Real.log 4 / 2 / Real.sqrt B₀ := by positivity
  refine ⟨4 * A₀, Real.log 4 / 2 / Real.sqrt B₀, by positivity, hc, ?_⟩
  intro L hL hLpos N h hN x hx
  have hmoment (m : ℕ) :
      ‖∑' k : ℤ × ℤ,
          referenceDensityIteratedForwardDifference (1, 0) m
            (referenceDensityShellPropagator L h chirality) k *
              Complex.exp (referenceDensityTorusRawFourierPhase L k x)‖ ≤
        A₀ * L ^ 2 * (2 : ℝ) ^ h *
          (B₀ * (2 : ℝ) ^ (-h) / L) ^ m * (Nat.factorial m : ℝ) ^ 2 := by
    have h := hmomentAll L hL h x m
    simpa using h
  let f : ℤ × ℤ → ℂ := fun k =>
    referenceDensityShellPropagator L h chirality k
  let χ : ℤ × ℤ → ℂ := fun k =>
    Complex.exp (referenceDensityTorusRawFourierPhase L k x)
  let q := referenceDensityTorusHorizontalCharacter L x
  let r : ℝ := |x.1| / L
  let s : ℝ := 1 / 4
  let A : ℝ := A₀ * L ^ 2 * (2 : ℝ) ^ h
  let B : ℝ := B₀ * (2 : ℝ) ^ (-h) / L
  have hLpos' : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hs : 0 < s := by norm_num [s]
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hcurrent (m : ℕ) : Summable (fun k : ℤ × ℤ =>
      referenceDensityIteratedForwardDifference (1, 0) m
        (referenceDensityShellPropagator L h chirality) k * χ k) := by
    simpa [χ] using referenceDensityIteratedForwardDifference_shell_character_summable
      L hL h chirality m x
  have hshift (m : ℕ) : Summable (fun k : ℤ × ℤ =>
      referenceDensityIteratedForwardDifference (1, 0) m
        (referenceDensityShellPropagator L h chirality) (k + (1, 0)) * χ k) := by
    simpa [χ] using referenceDensityIteratedForwardDifference_shell_shifted_character_summable
      L hL h chirality m x
  have hcharacter (k : ℤ × ℤ) : χ (k - (1, 0)) = q⁻¹ * χ k := by
    have hphase := referenceDensityTorusRawFourierPhase_sub_unitX L hLpos k x
    have hq : q⁻¹ = Complex.exp
        (Complex.I * (((2 * Real.pi / L) * x.1 : ℝ) : ℂ)) := by
      dsimp [q, referenceDensityTorusHorizontalCharacter]
      rw [← Complex.exp_neg]
      congr 1
      ring
    dsimp [χ]
    rw [hphase, Complex.exp_add, hq]
    ring
  have hphase := referenceDensityTorusHorizontalCharacter_increment_lower
    L hLpos x hx
  have hphase' : r ≤ s * ‖q⁻¹ - 1‖ := by
    dsimp [r, s]
    change 4 * |x.1| / L ≤ ‖q⁻¹ - 1‖ at hphase
    have hdiv : |x.1| / L = (1 / 4) * (4 * |x.1| / L) := by ring
    rw [hdiv]
    exact mul_le_mul_of_nonneg_left hphase (by norm_num)
  have hmoment' (m : ℕ) :
      ‖∑' k : ℤ × ℤ,
          referenceDensityIteratedForwardDifference (1, 0) m
            (referenceDensityShellPropagator L h chirality) k * χ k‖ ≤
        A * B ^ m * (Nat.factorial m : ℝ) ^ 2 := by
    simpa [A, B, χ, f] using hmoment m
  have hdecay := referenceDensityTsum_iteratedForwardDifference_stretchedDecay
    (1, 0) f χ q r s A B hcurrent hshift hcharacter hr hs hphase' hA hB hmoment'
  have hkernel := referenceDensityFiniteTorusShellKernel_eq_full_tsum
    L hLpos N h hN chirality x
  rw [hkernel]
  have hnormfac : ‖((L : ℂ) ^ 2)⁻¹‖ = (L ^ 2)⁻¹ := by
    simp [norm_inv, norm_pow, Complex.norm_real,
      abs_of_pos (lt_of_lt_of_le (by norm_num) hL)]
  have hbase : ‖∑' k : ℤ × ℤ,
      referenceDensityShellPropagator L h chirality k *
        Complex.exp (referenceDensityTorusRawFourierPhase L k x)‖ ≤
      4 * A * Real.exp (-(Real.log 4 / 4) *
        Real.sqrt (r / (s * B))) := by
    simpa [f, χ, r, s, A, B] using hdecay
  have hpow : (2 : ℝ) ^ (-h) * (2 : ℝ) ^ h = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp
  have hratio : r / (s * B) = 4 * (2 : ℝ) ^ h * |x.1| / B₀ := by
    dsimp [r, s, B]
    field_simp [ne_of_gt hLpos', ne_of_gt hB₀]
    calc
      |x.1| = |x.1| * ((2 : ℝ) ^ (-h) * (2 : ℝ) ^ h) := by rw [hpow]; ring
      _ = |x.1| * (2 : ℝ) ^ (-h) * (2 : ℝ) ^ h := by
        rw [mul_assoc, hpow, mul_one]
  have hroot : Real.sqrt (r / (s * B)) =
      Real.sqrt (4 * (2 : ℝ) ^ h * |x.1| / B₀) := by rw [hratio]
  have hroot' : Real.sqrt (4 * (2 : ℝ) ^ h * |x.1| / B₀) =
      (2 / Real.sqrt B₀) * Real.sqrt ((2 : ℝ) ^ h * |x.1|) := by
    rw [Real.sqrt_div (by positivity)]
    have hmul : (4 : ℝ) * (2 : ℝ) ^ h * |x.1| =
        (4 * (2 : ℝ) ^ h) * |x.1| := by ring
    rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_mul
      (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt (4 : ℝ) = 2 by norm_num,
      Real.sqrt_mul (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) h)]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hB₀)]
  have hscale : (L ^ 2)⁻¹ * (4 * A *
      Real.exp (-(Real.log 4 / 4) *
        ((2 / Real.sqrt B₀) * Real.sqrt ((2 : ℝ) ^ h * |x.1|)))) =
      (4 * A₀) * (2 : ℝ) ^ h *
        Real.exp (-(Real.log 4 / 2 / Real.sqrt B₀) *
          Real.sqrt ((2 : ℝ) ^ h * |x.1|)) := by
    dsimp [A]
    calc
      _ = ((L ^ 2)⁻¹ * (4 * (A₀ * L ^ 2 * (2 : ℝ) ^ h))) *
          Real.exp (-(Real.log 4 / 4) *
            ((2 / Real.sqrt B₀) * Real.sqrt ((2 : ℝ) ^ h * |x.1|))) := by ring
      _ = (4 * A₀ * (2 : ℝ) ^ h) *
          Real.exp (-(Real.log 4 / 4) *
            ((2 / Real.sqrt B₀) * Real.sqrt ((2 : ℝ) ^ h * |x.1|))) := by
        congr 1
        field_simp [ne_of_gt (sq_pos_of_pos hLpos')]
        <;> ring
      _ = (4 * A₀) * (2 : ℝ) ^ h *
          Real.exp (-(Real.log 4 / 2 / Real.sqrt B₀) *
            Real.sqrt ((2 : ℝ) ^ h * |x.1|)) := by congr 1 <;> ring_nf
  have hnormShell : ‖((L : ℂ) ^ 2)⁻¹ *
      (∑' k : ℤ × ℤ,
        referenceDensityShellPropagator L h chirality k *
          Complex.exp (referenceDensityTorusRawFourierPhase L k x))‖ =
      (L ^ 2)⁻¹ * ‖∑' k : ℤ × ℤ,
        referenceDensityShellPropagator L h chirality k *
          Complex.exp (referenceDensityTorusRawFourierPhase L k x)‖ := by
    rw [norm_mul, hnormfac]
  calc
    ‖((L : ℂ) ^ 2)⁻¹ *
        (∑' k : ℤ × ℤ,
          referenceDensityShellPropagator L h chirality k *
            Complex.exp (referenceDensityTorusRawFourierPhase L k x))‖ ≤
      (L ^ 2)⁻¹ *
        (4 * A * Real.exp (-(Real.log 4 / 4) *
          (Real.sqrt (r / (s * B))))) := by
            rw [hnormShell]
            exact mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = (4 * A₀) * (2 : ℝ) ^ h *
        Real.exp (-(Real.log 4 / 2 / Real.sqrt B₀) *
          Real.sqrt ((2 : ℝ) ^ h * |x.1|)) := by
            rw [hroot, hroot']
            exact hscale

/-- For a fixed torus and shell, the uniform horizontal bound specializes without changing its
constants. -/
theorem referenceDensityFiniteTorusShellKernel_horizontal_decay
    (L : ℝ) (hL : 1 ≤ L) (hLpos : 0 < L) (N : ℕ) (h : ℤ)
    (hN : h ≤ (N : ℤ)) (chirality : Bool) (x : ℝ × ℝ)
    (hx : |x.1| ≤ L / 2) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ‖referenceDensityFiniteTorusShellKernel L hLpos N h chirality x‖ ≤
        A * (2 : ℝ) ^ h * Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * |x.1|)) := by
  obtain ⟨A, c, hA, hc, hbound⟩ :=
    referenceDensityFiniteTorusShellKernel_horizontal_decay_uniform chirality
  exact ⟨A, c, hA, hc, hbound L hL hLpos N h hN x hx⟩

/-! ### Scale-rescaled coordinate derivative bounds

```lean
theorem referenceDensityShellProfilePropagator_scaled_coordinate_jets
    (chirality : Bool) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ h q n,
      ‖shellMultiPartial (referenceDensityShellProfilePropagator h chirality) (n, 0) q‖ ≤
        A * (2 : ℝ) ^ (-h) * (B * (2 : ℝ) ^ (-h)) ^ n *
          (Nat.factorial n : ℝ) ^ 2 ∧
      ‖shellMultiPartial (referenceDensityShellProfilePropagator h chirality) (0, n) q‖ ≤
        A * (2 : ℝ) ^ (-h) * (B * (2 : ℝ) ^ (-h)) ^ n *
          (Nat.factorial n : ℝ) ^ 2
```

- Chirality: `chirality` selects the unit shell profile and its Gevrey-two coordinate jets.
- Scales and points: `h` and `q` quantify over every dyadic shell and momentum point.
- Derivative orders: `n` covers the one-coordinate cases `(n,0)` and `(0,n)`.
- Conclusion: the shell derivative bound gains the exact factor `2⁻ʰ` per momentum derivative,
  together with the degree-minus-one prefactor `2⁻ʰ`.
 -/

/-! ### Supporting statement — repeated forward differences from derivative bounds

```lean
theorem referenceDensityIteratedRealForwardDifference_norm_le_of_derivative_bounds
    (n : ℕ) (δ : ℝ) (M : ℕ → ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hderiv : ∀ k x, ‖iteratedDeriv k f x‖ ≤ M k) (x : ℝ) :
    ‖referenceDensityIteratedRealForwardDifference δ n f x‖ ≤ |δ| ^ n * M n
```

- Difference order and step: `n` is the iteration count and `δ` is the real step.
- Derivative majorant: `M k` bounds the `k`th iterated derivative at every point.
- Smoothness: `hf` supplies the differentiability needed at every mean-value step.
- Conclusion: the `n`th forward difference is bounded by `|δ|^n` times the `n`th derivative
  majorant.
 -/

end TiltedIsing.Impl.RG
