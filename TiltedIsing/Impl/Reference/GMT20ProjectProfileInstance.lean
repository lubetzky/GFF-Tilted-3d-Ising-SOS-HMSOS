-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20FiniteModelParameters
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TiltedIsing.Impl.RG.InfraredShellInstanceTransition
import Mathlib.Tactic

/-!
# The project radial profile as an admissible GMT20 profile

The radial profile of the project is `r ↦ S((4 - r²)/3)` for `r ≥ 0`, with
`S = Real.smoothTransition` (it equals one for `r ≤ 1` and vanishes for `r ≥ 2`). This file builds
a `GMT20AdmissibleProfile` that agrees with it on `[0, ∞)`, and a `GMT20Parameters` record with that
profile for any velocities with `Δ > 0` and any `Z > 0`.

## Mathematical content

The structure `GMT20AdmissibleProfile` records a profile on all of `ℝ` that is nonincreasing and
equal to one on `(-∞, 1]`. The even function `r ↦ S((4 - r²)/3)` is not of this kind on `r < 0`.
We therefore take `toFun r = S((4 - (max r 0)²)/3)`: this equals `S((4 - r²)/3)` for `r ≥ 0` and is
identically one on `(-∞, 1)`, hence smooth; the profile is only ever evaluated at `|q|`
(GMT20 (4.3): `χ_N(k) = χ(2^{-N}|M^{-1}k|)`), so the values on `r < 0` are immaterial.

The Gevrey-2 bound for `g(r) = S(q(r))`, `q(r) = (4 - r²)/3`, is deduced from the project's bound
`shellTransition_iteratedDeriv_gevrey_bound` for `S` (`|S^{(n)}| ≤ A B^n (n!)²`, `B ≥ 1`) by
a direct induction, not by the Faà di Bruno formula: since `q'(r) = -2r/3` and `q'' = -2/3` is
constant, the Leibniz rule gives for `G_{j,m} := (r ↦ S^{(j)}(q(r)))^{(m)}` the two-term recursion
`G_{j,m+1}(r) = -(2/3) (r G_{j+1,m}(r) + m G_{j+1,m-1}(r))`. For `|r| ≤ 2` one proves by strong
induction on `m`, for all `j`, that
`|G_{j,m}(r)| ≤ A B^j ((j+m)!)² (2B)^m`
(the choice `Θ = 2B` closes the induction: `(4/3)B/Θ + B/(6Θ²) < 1`, and `m/(N+1)² ≤ 1`). For
`|r| > 2` the function `g` vanishes near `r`. The standard statement that Gevrey classes are stable
under composition with analytic maps is classical (Komatsu, *The implicit function theorem for
ultradifferentiable mappings*, Proc. Japan Acad. Ser. A 55 (1979), no arXiv number; cited from memory,
not checked); it is not used here.

## Statement

* Source: GMT20 (4.3) and (6.6); manuscript (profile
 `S((4 - r²)/3)`, even, radially nonincreasing, Gevrey-2); the profile is the one used in
 `RG/SharpTwoEdgeWardReferenceBridge.lean`.
* Lean: `smoothTransition_quadratic_gevrey` (the Gevrey-2 bound for `S((4 - r²)/3)`),
 `gmt20ProjectProfile: GMT20AdmissibleProfile`,
 `gmt20ProjectProfile_apply: ∀ r, 0 ≤ r → gmt20ProjectProfile r = S((4 - r²)/3)`,
 `gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ: GMT20Parameters`,
 `gmt20ProjectParameters_chi_apply: ∀ r, 0 ≤ r → (gmt20ProjectParameters …).chi r = S((4 - r²)/3)`,
 `exists_gmt20Parameters_project_profile`.
* Quantifier order: the Gevrey constant `C` is absolute (it depends only on the constants `A, B` of
 the bound for `S`); it does not depend on the velocities, `Δ` or `Z`.
* Premises: `hΔ : 0 < α₁ β₂ - α₂ β₁`, `hZ: 0 < Z` are exactly the fields of `GMT20Parameters`.
 Closure: Mathlib, `Reference/GMT20FiniteModelParameters`, and (private import)
 `RG/InfraredShellInstanceTransition`.
-/

@[expose] public section

open scoped ContDiff

namespace TiltedIsing.Impl.Reference

private theorem iteratedDeriv_id_mul {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (m : ℕ) (r : ℝ) :
    iteratedDeriv m (fun x => x * φ x) r =
      r * iteratedDeriv m φ r + (m : ℝ) * iteratedDeriv (m - 1) φ r := by
  have hd : ∀ j, Differentiable ℝ (iteratedDeriv j φ) := fun j =>
    hφ.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _)
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    have h1 : iteratedDeriv (m+1) (fun x => x * φ x) =
        deriv (iteratedDeriv m (fun x => x * φ x)) := iteratedDeriv_succ
    have h2 : iteratedDeriv m (fun x => x * φ x) =
        fun x => x * iteratedDeriv m φ x + (m:ℝ) * iteratedDeriv (m-1) φ x := funext ih
    rw [h1, h2]
    cases m with
    | zero =>
      have h3 : HasDerivAt (fun x => x * iteratedDeriv 0 φ x + ((0:ℕ):ℝ) * iteratedDeriv (0-1) φ x)
          (1 * iteratedDeriv 0 φ r + r * iteratedDeriv 1 φ r + 0) r := by
        have := ((hasDerivAt_id' r).mul ((hd 0).differentiableAt (x := r)).hasDerivAt).add_const
          (0:ℝ)
        simpa [iteratedDeriv_succ] using this
      rw [h3.deriv]; simp; ring
    | succ m =>
      have h3 : HasDerivAt (fun x => x * iteratedDeriv (m+1) φ x +
          ((m+1:ℕ):ℝ) * iteratedDeriv (m+1-1) φ x)
          (1 * iteratedDeriv (m+1) φ r + r * iteratedDeriv (m+2) φ r +
            ((m+1:ℕ):ℝ) * iteratedDeriv (m+1) φ r) r := by
        have h5 := ((hasDerivAt_id' r).mul ((hd (m+1)).differentiableAt (x := r)).hasDerivAt).add
          ((((hd m).differentiableAt (x := r)).hasDerivAt).const_mul ((m+1 : ℕ) : ℝ))
        have e : iteratedDeriv (m+1-1) φ = iteratedDeriv m φ := by simp
        rw [e]
        rw [show iteratedDeriv (m+2) φ = deriv (iteratedDeriv (m+1) φ) from iteratedDeriv_succ,
          show iteratedDeriv (m+1) φ = deriv (iteratedDeriv m φ) from iteratedDeriv_succ] at *
        exact h5
      rw [h3.deriv]; simp only [Nat.add_sub_cancel]; push_cast; ring_nf

private noncomputable def Fq (j : ℕ) : ℝ → ℝ := fun r => iteratedDeriv j Real.smoothTransition ((4 - r ^ 2) / 3)

private theorem Fq_contDiff (j : ℕ) : ContDiff ℝ ∞ (Fq j) := by
  have h : ContDiff ℝ ∞ (iteratedDeriv j Real.smoothTransition) := by
    rw [iteratedDeriv_eq_iterate]
    exact Real.smoothTransition.contDiff.iterate_deriv j
  exact h.comp (by fun_prop)

private theorem deriv_Fq (j : ℕ) :
    deriv (Fq j) = fun r => (-2 / 3 : ℝ) * (r * Fq (j + 1) r) := by
  funext r
  have hF : HasDerivAt (iteratedDeriv j Real.smoothTransition)
      (iteratedDeriv (j + 1) Real.smoothTransition ((4 - r ^ 2) / 3)) ((4 - r ^ 2) / 3) := by
    have hd : Differentiable ℝ (iteratedDeriv j Real.smoothTransition) :=
      Real.smoothTransition.contDiff.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _)
    rw [iteratedDeriv_succ]
    exact (hd ((4 - r ^ 2) / 3)).hasDerivAt
  have hq : HasDerivAt (fun r : ℝ => (4 - r ^ 2) / 3) (-2 * r / 3) r := by
    have := ((hasDerivAt_pow 2 r).const_sub 4).div_const 3
    convert this using 1
    simp
  have := hF.comp r hq
  unfold Fq
  rw [show (fun r : ℝ => iteratedDeriv j Real.smoothTransition ((4 - r ^ 2) / 3)) =
    iteratedDeriv j Real.smoothTransition ∘ (fun r : ℝ => (4 - r ^ 2) / 3) from rfl, this.deriv]
  ring

private theorem iteratedDeriv_Fq_succ (j m : ℕ) (r : ℝ) :
    iteratedDeriv (m + 1) (Fq j) r = (-2 / 3 : ℝ) *
      (r * iteratedDeriv m (Fq (j + 1)) r + (m : ℝ) * iteratedDeriv (m - 1) (Fq (j + 1)) r) := by
  rw [iteratedDeriv_succ', deriv_Fq]
  have := iteratedDeriv_const_mul_field (n := m) (x := r) (-2 / 3 : ℝ)
    (fun x => x * Fq (j + 1) x)
  rw [this, iteratedDeriv_id_mul (Fq_contDiff (j + 1))]

private theorem Fq_bound {A B : ℝ} (hA : 0 < A) (hB : 1 ≤ B)
    (hS : ∀ n x, ‖iteratedDeriv n Real.smoothTransition x‖ ≤ A * B ^ n * (n.factorial : ℝ) ^ 2) :
    ∀ m j : ℕ, ∀ r : ℝ, |r| ≤ 2 →
      |iteratedDeriv m (Fq j) r| ≤ A * B ^ j * (((j + m).factorial : ℕ) : ℝ) ^ 2 * (2 * B) ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j r hr
    have hB0 : 0 < B := by linarith
    rcases m with _ | m
    · have := hS j ((4 - r ^ 2) / 3)
      rw [Real.norm_eq_abs] at this
      simpa [Fq] using this
    · rw [iteratedDeriv_Fq_succ, abs_mul]
      have h1 := ih m (by omega) (j + 1) r hr
      have hr' : |r| * |iteratedDeriv m (Fq (j + 1)) r| ≤
          2 * (A * B ^ (j + 1) * (((j + 1 + m).factorial : ℕ) : ℝ) ^ 2 * (2 * B) ^ m) :=
        mul_le_mul hr h1 (abs_nonneg _) (by norm_num)
      have e1 : j + 1 + m = j + (m + 1) := by omega
      rw [e1] at hr'
      have hc : |(-2 / 3 : ℝ)| = 2 / 3 := by norm_num [abs_div]
      rcases m with _ | m
      · simp only [CharP.cast_eq_zero, zero_mul, add_zero]
        rw [abs_mul, hc]
        simp only [pow_zero, mul_one, zero_add] at hr' ⊢
        have hfac : (0 : ℝ) ≤ A * B ^ j * (((j + 1).factorial : ℕ) : ℝ) ^ 2 * B := by positivity
        rw [pow_succ] at hr'
        nlinarith [hr', hfac]
      · have h2 := ih m (by omega) (j + 1) r hr
        rw [hc]
        have e3 : j + (m + 1 + 1) = (j + 1 + m + 1) := by omega
        rw [e3] at hr' ⊢
        set N := j + 1 + m with hN
        have hfN : (((N + 1).factorial : ℕ) : ℝ) = ((N : ℝ) + 1) * ((N.factorial : ℕ) : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hNm : (m : ℝ) + 1 ≤ (N : ℝ) + 1 := by
          have : m ≤ N := by omega
          exact_mod_cast Nat.succ_le_succ this
        have hmn : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        have h3 := abs_add_le (r * iteratedDeriv (m + 1) (Fq (j + 1)) r)
          (((m + 1 : ℕ) : ℝ) * iteratedDeriv (m + 1 - 1) (Fq (j + 1)) r)
        rw [abs_mul, abs_mul, hmn, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m:ℝ) + 1)] at h3
        simp only [Nat.add_sub_cancel] at h3 ⊢
        rw [hfN] at hr' ⊢
        set Q : ℝ := A * B ^ j * ((N.factorial : ℕ) : ℝ) ^ 2 * (2 * B) ^ m with hQ
        have hQ0 : 0 < Q := by positivity
        have e5 : 2 * (A * B ^ (j + 1) * (((N : ℝ) + 1) * ((N.factorial : ℕ) : ℝ)) ^ 2 * (2 * B) ^ (m + 1))
            = Q * (4 * B ^ 2 * ((N : ℝ) + 1) ^ 2) := by rw [hQ]; ring
        have e6 : A * B ^ (j + 1) * ((N.factorial : ℕ) : ℝ) ^ 2 * (2 * B) ^ m = Q * B := by
          rw [hQ]; ring
        have e7 : A * B ^ j * (((N : ℝ) + 1) * ((N.factorial : ℕ) : ℝ)) ^ 2 * (2 * B) ^ (m + 1 + 1)
            = Q * (4 * B ^ 2 * ((N : ℝ) + 1) ^ 2) := by rw [hQ]; ring
        rw [e5] at hr'
        rw [e6] at h2
        rw [e7]
        have h4 : ((m : ℝ) + 1) * |iteratedDeriv m (Fq (j + 1)) r| ≤ ((m : ℝ) + 1) * (Q * B) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have h5 : ((m : ℝ) + 1) * (Q * B) ≤ Q * (4 * B ^ 2 * ((N : ℝ) + 1) ^ 2) * (1 / 2) := by
          have hN1 : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
          have : (m : ℝ) + 1 ≤ 2 * B * ((N : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
          nlinarith [mul_le_mul_of_nonneg_left this (mul_pos hQ0 hB0).le]
        have h6 : |r * iteratedDeriv (m + 1) (Fq (j + 1)) r| = |r| * |iteratedDeriv (m + 1) (Fq (j + 1)) r| := abs_mul _ _
        rw [hmn]
        nlinarith [h3, h4, h5, hr', hQ0]

/-- Gevrey-2 bound `|g^{(m)}(r)| ≤ C^{m+1}(m!)²` for `g(r) = S((4 - r²)/3)`, on all of `ℝ`. -/
theorem smoothTransition_quadratic_gevrey :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (r : ℝ),
      |iteratedDeriv m (fun r : ℝ => Real.smoothTransition ((4 - r ^ 2) / 3)) r| ≤
        C ^ (m + 1) * ((m.factorial : ℝ)) ^ 2 := by
  obtain ⟨A, B, hA, hB, hS⟩ := TiltedIsing.Impl.RG.shellTransition_iteratedDeriv_gevrey_bound
  have hB0 : 0 < B := by linarith
  refine ⟨max A (2 * B), lt_max_of_lt_left hA, fun m r => ?_⟩
  by_cases hr : |r| ≤ 2
  · have h := Fq_bound hA hB hS m 0 r hr
    have e : Fq 0 = fun r : ℝ => Real.smoothTransition ((4 - r ^ 2) / 3) := by
      funext x; simp [Fq]
    rw [e] at h
    refine h.trans ?_
    simp only [pow_zero, zero_add]
    have h1 : A ≤ max A (2 * B) := le_max_left _ _
    have h2 : 2 * B ≤ max A (2 * B) := le_max_right _ _
    have h3 : (2 * B) ^ m ≤ max A (2 * B) ^ m := pow_le_pow_left₀ (by positivity) h2 m
    rw [pow_succ' (max A (2 * B)) m]
    have hf : (0 : ℝ) ≤ ((m.factorial : ℕ) : ℝ) ^ 2 := by positivity
    have := mul_le_mul h1 h3 (by positivity) (by positivity)
    calc A * 1 * ((m.factorial : ℕ) : ℝ) ^ 2 * (2 * B) ^ m = (A * (2 * B) ^ m) * ((m.factorial : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hf
  · have hr := not_le.mp hr
    have hev : (fun r : ℝ => Real.smoothTransition ((4 - r ^ 2) / 3)) =ᶠ[nhds r] fun _ => (0 : ℝ) := by
      have ho : IsOpen {x : ℝ | 2 < |x|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [ho.mem_nhds hr] with x hx
      have hx' : (4 : ℝ) < x ^ 2 := by
        have : 2 < |x| := hx
        nlinarith [sq_abs x, abs_nonneg x]
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hev.iteratedDeriv_eq m, iteratedDeriv_const]
    split_ifs <;> simp only [abs_zero] <;> positivity

/-- The profile function `r ↦ S((4 - (max r 0)²)/3)`. -/
noncomputable def projectProfileFun (r : ℝ) : ℝ :=
  Real.smoothTransition ((4 - (max r 0) ^ 2) / 3)

theorem projectProfileFun_eq_of_pos {r : ℝ} (hr : 0 < r) :
    projectProfileFun r = Real.smoothTransition ((4 - r ^ 2) / 3) := by
  simp [projectProfileFun, max_eq_left hr.le]

theorem projectProfileFun_eq_one {r : ℝ} (hr : r ≤ 1) : projectProfileFun r = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h0 : 0 ≤ max r 0 := le_max_right _ _
  have h1 : max r 0 ≤ 1 := max_le hr zero_le_one
  nlinarith

/-- The admissible profile agreeing with `r ↦ S((4 - r²)/3)` on `[0, ∞)`. -/
noncomputable def gmt20ProjectProfile : GMT20AdmissibleProfile where
  toFun := projectProfileFun
  smooth := by
    rw [contDiff_iff_contDiffAt]
    intro r
    by_cases hr : 0 < r
    · have h : ContDiffAt ℝ ∞ (fun r : ℝ => Real.smoothTransition ((4 - r ^ 2) / 3)) r :=
        (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffAt
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hr] with x hx
      exact projectProfileFun_eq_of_pos hx
    · have h : ContDiffAt ℝ ∞ (fun _ : ℝ => (1 : ℝ)) r := contDiffAt_const
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (show r < 1 by linarith [not_lt.mp hr])] with x hx
      exact projectProfileFun_eq_one hx.le
  nonneg r := Real.smoothTransition.nonneg _
  le_one r := Real.smoothTransition.le_one _
  eq_one r hr := projectProfileFun_eq_one hr
  eq_zero r hr := by
    apply Real.smoothTransition.zero_of_nonpos
    have : 2 ≤ max r 0 := le_max_of_le_left hr
    nlinarith
  antitone := fun a b hab => by
    apply Real.smoothTransition.monotone
    have h0 : 0 ≤ max a 0 := le_max_right _ _
    have h1 : max a 0 ≤ max b 0 := max_le_max hab le_rfl
    nlinarith
  gevrey := by
    obtain ⟨C, hC, hg⟩ := smoothTransition_quadratic_gevrey
    refine ⟨max C 1, lt_max_of_lt_right one_pos, fun m r => ?_⟩
    have hC1 : C ^ (m + 1) ≤ max C 1 ^ (m + 1) :=
      pow_le_pow_left₀ hC.le (le_max_left _ _) _
    have hf : (0 : ℝ) ≤ ((m.factorial : ℕ) : ℝ) ^ 2 := by positivity
    by_cases hr : 0 < r
    · have hev : projectProfileFun =ᶠ[nhds r]
          fun r : ℝ => Real.smoothTransition ((4 - r ^ 2) / 3) := by
        filter_upwards [Ioi_mem_nhds hr] with x hx
        exact projectProfileFun_eq_of_pos hx
      rw [hev.iteratedDeriv_eq m]
      exact (hg m r).trans (mul_le_mul_of_nonneg_right hC1 hf)
    · have hev : projectProfileFun =ᶠ[nhds r] fun _ : ℝ => (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds (show r < 1 by linarith [not_lt.mp hr])] with x hx
        exact projectProfileFun_eq_one hx.le
      rw [hev.iteratedDeriv_eq m, iteratedDeriv_const]
      have h1 : (1 : ℝ) ≤ max C 1 ^ (m + 1) := one_le_pow₀ (le_max_right _ _)
      have h2 : (1 : ℝ) ≤ ((m.factorial : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((m.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
        nlinarith
      split_ifs
      · rw [abs_one]; nlinarith
      · rw [abs_zero]; positivity

/-- On `[0, ∞)` the profile is `r ↦ S((4 - r²)/3)`, the project's radial profile. -/
theorem gmt20ProjectProfile_apply {r : ℝ} (hr : 0 ≤ r) :
    gmt20ProjectProfile r = Real.smoothTransition ((4 - r ^ 2) / 3) := by
  show projectProfileFun r = _
  simp [projectProfileFun, max_eq_left hr]

/-- The GMT20 parameter record with the project profile, for arbitrary velocities with `Δ > 0`
and `Z > 0`. -/
noncomputable def gmt20ProjectParameters (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁)
    (hZ : 0 < Z) : GMT20Parameters where
  alpha1 := α₁
  alpha2 := α₂
  beta1 := β₁
  beta2 := β₂
  discriminant_pos := hΔ
  Z := Z
  Z_pos := hZ
  chi := gmt20ProjectProfile

/-- The radial profile of `gmt20ProjectParameters` is the project's profile on `[0, ∞)`. -/
theorem gmt20ProjectParameters_chi_apply (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁)
    (hZ : 0 < Z) {r : ℝ} (hr : 0 ≤ r) :
    (gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ).chi r =
      Real.smoothTransition ((4 - r ^ 2) / 3) :=
  gmt20ProjectProfile_apply hr

/-- For every admissible choice of velocities and `Z`, there is a `GMT20Parameters` record whose
profile is the project's profile on `[0, ∞)`. -/
theorem exists_gmt20Parameters_project_profile (α₁ α₂ β₁ β₂ Z : ℝ)
    (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z) :
    ∃ P : GMT20Parameters, P.alpha1 = α₁ ∧ P.alpha2 = α₂ ∧ P.beta1 = β₁ ∧ P.beta2 = β₂ ∧
      P.Z = Z ∧ ∀ r : ℝ, 0 ≤ r → P.chi r = Real.smoothTransition ((4 - r ^ 2) / 3) :=
  ⟨gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ, rfl, rfl, rfl, rfl, rfl,
    fun _ hr => gmt20ProjectProfile_apply hr⟩

end TiltedIsing.Impl.Reference
