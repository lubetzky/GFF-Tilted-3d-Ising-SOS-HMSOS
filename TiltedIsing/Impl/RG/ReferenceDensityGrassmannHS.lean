-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusSetup
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic

/-!
# Coefficientwise Grassmann Hubbard–Stratonovich identity

This module gives the finite Gaussian moment interpretation of the auxiliary-field formula, for the finite torus Grassmann algebra of
the proof of Lemma 5.55 [`lem:reference-density-gaussian`].  The expectation of an exponential with nilpotent even
coefficients is **defined coefficientwise**: its Taylor coefficients are the Gaussian moments
`E[X^(2k)]/(2k)! = 1/(2^k k!)`, and odd moments vanish.  Nilpotence makes the resulting series a
finite sum.  This is the coefficientwise meaning of the Hubbard–Stratonovich identity; no integral with values in a
Grassmann algebra is used.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open scoped BigOperators

/-- The centered standard Gaussian moments, encoded as rational numbers. -/
def referenceDensityGaussianMoment (k : ℕ) : ℚ :=
  if Even k then ((k - 1).doubleFactorial : ℚ) else 0

/-- The normalized even Gaussian moment is the Taylor coefficient of `exp(t²/2)`. -/
theorem referenceDensityGaussianMoment_normalized (m : ℕ) :
    referenceDensityGaussianMoment (2 * m) / (Nat.factorial (2 * m) : ℚ) =
      1 / ((2 : ℚ) ^ m * (Nat.factorial m : ℚ)) := by
  by_cases hm : m = 0
  · subst m
    norm_num [referenceDensityGaussianMoment]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hfact : Nat.factorial (2 * m) =
        Nat.doubleFactorial (2 * m) * Nat.doubleFactorial (2 * m - 1) := by
      have h := Nat.factorial_eq_mul_doubleFactorial (2 * m - 1)
      have hidx : 2 * m - 1 + 1 = 2 * m := by omega
      simpa [hidx] using h
    have hdouble : Nat.doubleFactorial (2 * m) = 2 ^ m * Nat.factorial m :=
      Nat.doubleFactorial_two_mul m
    have heven : Even (2 * m) := ⟨m, by omega⟩
    have hfactQ := congrArg (fun x : ℕ => (x : ℚ)) hfact
    have hdoubleQ := congrArg (fun x : ℕ => (x : ℚ)) hdouble
    unfold referenceDensityGaussianMoment
    rw [if_pos heven, hfactQ]
    push_cast
    rw [hdoubleQ]
    push_cast
    field_simp

/-- The Taylor coefficient contributed by a standard real Gaussian coordinate at even degree
`2 * m`. -/
def referenceDensityGaussianMomentWeight (m : ℕ) : ℚ :=
  (Nat.factorial m : ℚ)⁻¹ * (1 / 2 : ℚ) ^ m

/-- The coefficient weight is exactly `E[X^(2m)]/(2m)!`; odd degrees have zero centered moment.
This records the Gaussian moment expansion used in the finite coefficientwise expectation. -/
theorem referenceDensityGaussianMomentWeight_eq_moment_ratio (m : ℕ) :
    referenceDensityGaussianMomentWeight m =
      referenceDensityGaussianMoment (2 * m) / (Nat.factorial (2 * m) : ℚ) := by
  rw [referenceDensityGaussianMoment_normalized]
  unfold referenceDensityGaussianMomentWeight
  field_simp
  rw [← mul_pow]
  norm_num

/-- The finite coefficientwise Gaussian expectation of the exponential of a list of commuting
nilpotent coefficients. Each coordinate contributes the sum of its Gaussian moments; the
`bound` is any common nilpotence cutoff. -/
noncomputable def referenceDensityNilpotentGaussianExpectation {R : Type*} [Ring R]
    [Algebra ℚ R] (bound : ℕ) (z : List R) : R :=
  (z.map fun a => ∑ k ∈ Finset.range bound,
    referenceDensityGaussianMomentWeight k • a ^ (2 * k)).prod

private theorem referenceDensity_list_sum_smul_map {R : Type*} [AddCommMonoid R]
    [Module ℚ R] (z : List R) (f : R → R) (c : ℚ) :
    (z.map fun a => c • f a).sum = c • (z.map f).sum := by
  induction z with
  | nil => simp
  | cons a z ih => simp [List.sum_cons, ih, smul_add]

private theorem referenceDensity_list_sum_nilpotent {R : Type*} [Ring R] [Algebra ℚ R]
    (z : List R) (hnil : ∀ a ∈ z, IsNilpotent a)
    (hcomm : ∀ a ∈ z, ∀ b ∈ z, Commute a b) : IsNilpotent z.sum := by
  induction z with
  | nil => simp
  | cons a z ih =>
      have ha := hnil a (by simp)
      have hz : IsNilpotent z.sum := ih (fun b hb => hnil b (by simp [hb]))
        (fun b hb c hc => hcomm b (by simp [hb]) c (by simp [hc]))
      have hcommSum : Commute a z.sum :=
        Commute.list_sum_right a z fun b hb => hcomm a (by simp) b (by simp [hb])
      simpa [List.sum_cons] using hcommSum.isNilpotent_add ha hz

private theorem referenceDensity_exp_list_sum_eq_prod {R : Type*} [Ring R] [Algebra ℚ R]
    (z : List R) (hnil : ∀ a ∈ z, IsNilpotent a)
    (hcomm : ∀ a ∈ z, ∀ b ∈ z, Commute a b) :
    IsNilpotent.exp z.sum = (z.map IsNilpotent.exp).prod := by
  induction z with
  | nil => simp [IsNilpotent.exp_zero]
  | cons a z ih =>
      have ha := hnil a (by simp)
      have hz : IsNilpotent z.sum := referenceDensity_list_sum_nilpotent z
        (fun b hb => hnil b (by simp [hb]))
        (fun b hb c hc => hcomm b (by simp [hb]) c (by simp [hc]))
      have hcommSum : Commute a z.sum :=
        Commute.list_sum_right a z fun b hb => hcomm a (by simp) b (by simp [hb])
      rw [List.sum_cons, List.map_cons, List.prod_cons,
        IsNilpotent.exp_add_of_commute hcommSum ha hz]
      rw [ih (fun b hb => hnil b (by simp [hb]))
        (fun b hb c hc => hcomm b (by simp [hb]) c (by simp [hc]))]

private theorem referenceDensity_bilinearForm_smul {d : ℕ} (c : ℂ)
    (K : Matrix (Fin d) (Fin d) ℂ) :
    bilinearForm d (c • K) = c • bilinearForm d K := by
  simp [bilinearForm, Matrix.smul_apply, Finset.smul_sum, smul_smul]

private theorem referenceDensity_bilinearForm_neg {d : ℕ}
    (K : Matrix (Fin d) (Fin d) ℂ) :
    bilinearForm d (-K) = -bilinearForm d K := by
  simp [bilinearForm]

private theorem referenceDensity_bilinearForm_sub {d : ℕ}
    (K L : Matrix (Fin d) (Fin d) ℂ) :
    bilinearForm d (K - L) = bilinearForm d K - bilinearForm d L := by
  rw [sub_eq_add_neg, bilinearForm_add, referenceDensity_bilinearForm_neg]
  abel

private theorem referenceDensity_even_square_difference {d : ℕ}
    (a b : Algebra d) (hab : Commute a b) :
    (a + b) ^ 2 - (a - b) ^ 2 = (4 : ℂ) • (a * b) := by
  have hplus : (a + b) ^ 2 = a * a + a * b + b * a + b * b := by noncomm_ring
  have hminus : (a - b) ^ 2 = a * a - a * b - b * a + b * b := by noncomm_ring
  rw [hplus, hminus, hab.eq.symm]
  noncomm_ring
  rfl

/-- The finite coefficientwise Gaussian expectation is the nilpotent exponential of half the
bilinear covariance form. The left side is the moment sum specified in the module docstring. -/
theorem referenceDensityNilpotentGaussianExpectation_eq_exp {R : Type*} [Ring R]
    [Algebra ℚ R] (bound : ℕ) (z : List R)
    (hpow : ∀ a ∈ z, a ^ bound = 0)
    (hcomm : ∀ a ∈ z, ∀ b ∈ z, Commute a b) :
    referenceDensityNilpotentGaussianExpectation bound z =
      IsNilpotent.exp ((1 / 2 : ℚ) • (z.map fun a => a ^ 2).sum) := by
  have hnil (a : R) (ha : a ∈ z) : IsNilpotent a := ⟨bound, hpow a ha⟩
  have hexpEach (a : R) (ha : a ∈ z) :
      ∑ k ∈ Finset.range bound,
        referenceDensityGaussianMomentWeight k • a ^ (2 * k) =
        IsNilpotent.exp ((1 / 2 : ℚ) • a ^ 2) := by
    simp only [referenceDensityGaussianMomentWeight]
    have hpowHalf : ((1 / 2 : ℚ) • a ^ 2) ^ bound = 0 := by
      have hpowSquare : (a ^ 2) ^ bound = 0 := by
        calc
          (a ^ 2) ^ bound = a ^ (2 * bound) := by rw [pow_mul]
          _ = (a ^ bound) ^ 2 := by
            simp [pow_mul, Nat.mul_comm]
          _ = 0 := by rw [hpow a ha]; simp
      rw [smul_pow, hpowSquare]
      simp
    rw [IsNilpotent.exp_eq_sum hpowHalf]
    apply Finset.sum_congr rfl
    intro k hk
    calc
      ((Nat.factorial k : ℚ)⁻¹ * (1 / 2 : ℚ) ^ k) • a ^ (2 * k) =
          (Nat.factorial k : ℚ)⁻¹ • ((1 / 2 : ℚ) ^ k • a ^ (2 * k)) := by
            rw [mul_smul]
      _ = (Nat.factorial k : ℚ)⁻¹ • (((1 / 2 : ℚ) • a ^ 2) ^ k) := by
            congr 2
            rw [smul_pow, pow_mul]
  have hexpProduct :
      (z.map fun a => ∑ k ∈ Finset.range bound,
        referenceDensityGaussianMomentWeight k • a ^ (2 * k)).prod =
      (z.map fun a => IsNilpotent.exp ((1 / 2 : ℚ) • a ^ 2)).prod := by
    exact congrArg List.prod (List.map_congr_left fun a ha => hexpEach a ha)
  have hscaledComm : ∀ a ∈ z, ∀ b ∈ z,
      Commute ((1 / 2 : ℚ) • a ^ 2) ((1 / 2 : ℚ) • b ^ 2) := by
    intro a ha b hb
    have hsq : Commute (a ^ 2) (b ^ 2) := (hcomm a ha b hb).pow_left 2 |>.pow_right 2
    change ((1 / 2 : ℚ) • a ^ 2) * ((1 / 2 : ℚ) • b ^ 2) =
      ((1 / 2 : ℚ) • b ^ 2) * ((1 / 2 : ℚ) • a ^ 2)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hsq.eq]
  have hscaledNil : ∀ a ∈ z, IsNilpotent ((1 / 2 : ℚ) • a ^ 2) := by
    intro a ha
    rcases hnil a ha with ⟨k, hk⟩
    have hsq : IsNilpotent (a ^ 2) := ⟨k, by
      rw [← pow_mul]
      exact pow_eq_zero_of_le (by omega) hk⟩
    exact hsq.smul (1 / 2 : ℚ)
  have hprod := referenceDensity_exp_list_sum_eq_prod
    (z.map fun a => (1 / 2 : ℚ) • a ^ 2)
    (by intro a ha; rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩; exact hscaledNil b hb)
    (by
      intro a ha b hb
      rcases List.mem_map.mp ha with ⟨a', ha', rfl⟩
      rcases List.mem_map.mp hb with ⟨b', hb', rfl⟩
      exact hscaledComm a' ha' b' hb')
  have hsumScalar :
      (z.map fun a => (1 / 2 : ℚ) • a ^ 2).sum =
        (1 / 2 : ℚ) • (z.map fun a => a ^ 2).sum :=
    referenceDensity_list_sum_smul_map z (fun a => a ^ 2) (1 / 2 : ℚ)
  have hprod' :
      IsNilpotent.exp (List.map (fun a => (1 / 2 : ℚ) • a ^ 2) z).sum =
        (z.map fun a => IsNilpotent.exp ((1 / 2 : ℚ) • a ^ 2)).prod := by
    simpa only [List.map_map, Function.comp_def] using hprod
  calc
    referenceDensityNilpotentGaussianExpectation bound z =
        (z.map fun a => IsNilpotent.exp ((1 / 2 : ℚ) • a ^ 2)).prod := by
          unfold referenceDensityNilpotentGaussianExpectation
          exact hexpProduct
    _ = IsNilpotent.exp ((1 / 2 : ℚ) • (z.map fun a => a ^ 2).sum) := by
          rw [← hprod']
          exact congrArg IsNilpotent.exp hsumScalar

/-- The real auxiliary source `α ξ₁(ρ₊+ρ₋)` at one finite coordinate. -/
noncomputable def referenceDensityGrassmannAuxiliaryLinear {d m : ℕ} (α : ℂ)
    (scale : Fin m → ℝ)
    (rhoPlus rhoMinus : Fin m → Matrix (Fin d) (Fin d) ℂ) (i : Fin m) : Algebra d :=
  bilinearForm d ((α * (scale i : ℂ)) • (rhoPlus i + rhoMinus i))

/-- The imaginary auxiliary source `i α ξ₂(ρ₊−ρ₋)` at one finite coordinate. -/
noncomputable def referenceDensityGrassmannAuxiliaryImaginary {d m : ℕ} (α : ℂ)
    (scale : Fin m → ℝ)
    (rhoPlus rhoMinus : Fin m → Matrix (Fin d) (Fin d) ℂ) (i : Fin m) : Algebra d :=
  bilinearForm d ((Complex.I * α * (scale i : ℂ)) • (rhoPlus i - rhoMinus i))

/-- The two independent auxiliary Gaussian coordinates over the finite coefficient carrier. -/
noncomputable def referenceDensityGrassmannAuxiliarySource {d m : ℕ} (α : ℂ)
    (scale : Fin m → ℝ)
    (rhoPlus rhoMinus : Fin m → Matrix (Fin d) (Fin d) ℂ) : List (Algebra d) :=
  List.ofFn (referenceDensityGrassmannAuxiliaryLinear α scale rhoPlus rhoMinus) ++
    List.ofFn (referenceDensityGrassmannAuxiliaryImaginary α scale rhoPlus rhoMinus)

private theorem referenceDensityGrassmannAuxiliarySource_power_zero {d m : ℕ}
    (α : ℂ) (scale : Fin m → ℝ)
    (rhoPlus rhoMinus : Fin m → Matrix (Fin d) (Fin d) ℂ) (a : Algebra d)
    (ha : a ∈ referenceDensityGrassmannAuxiliarySource α scale rhoPlus rhoMinus) :
    a ^ (d + 1) = 0 := by
  simp only [referenceDensityGrassmannAuxiliarySource, List.mem_append,
    List.mem_ofFn] at ha
  rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [referenceDensityGrassmannAuxiliaryLinear,
      referenceDensityGrassmannAuxiliaryImaginary, bilinearForm_pow_eq_zero]

private theorem referenceDensityGrassmannAuxiliarySource_commute {d m : ℕ}
    (α : ℂ) (scale : Fin m → ℝ)
    (rhoPlus rhoMinus : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (a b : Algebra d) (ha : a ∈ referenceDensityGrassmannAuxiliarySource α scale rhoPlus rhoMinus)
    (hb : b ∈ referenceDensityGrassmannAuxiliarySource α scale rhoPlus rhoMinus) : Commute a b := by
  simp only [referenceDensityGrassmannAuxiliarySource, List.mem_append,
    List.mem_ofFn] at ha hb
  rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases hb with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      exact bilinearForm_commute _ _

private theorem referenceDensityGrassmannAuxiliarySource_quadraticForm {d m : ℕ}
    (α : ℂ) (scale : Fin m → ℝ)
    (rhoPlus rhoMinus : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    (1 / 2 : ℚ) •
        ((referenceDensityGrassmannAuxiliarySource α scale rhoPlus rhoMinus).map
          fun a => a ^ 2).sum =
      ∑ i : Fin m, (2 * α ^ 2 * (scale i : ℂ) ^ 2) •
        (bilinearForm d (rhoPlus i) * bilinearForm d (rhoMinus i)) := by
  have hpoint (i : Fin m) :
      referenceDensityGrassmannAuxiliaryLinear α scale rhoPlus rhoMinus i ^ 2 +
        referenceDensityGrassmannAuxiliaryImaginary α scale rhoPlus rhoMinus i ^ 2 =
      (4 * α ^ 2 * (scale i : ℂ) ^ 2) •
        (bilinearForm d (rhoPlus i) * bilinearForm d (rhoMinus i)) := by
    let a := bilinearForm d (rhoPlus i)
    let b := bilinearForm d (rhoMinus i)
    let c := α * (scale i : ℂ)
    have hab : Commute a b := bilinearForm_commute (rhoPlus i) (bilinearForm d (rhoMinus i))
    have hplus : referenceDensityGrassmannAuxiliaryLinear α scale rhoPlus rhoMinus i =
        c • (a + b) := by
      simp [referenceDensityGrassmannAuxiliaryLinear, a, b, c,
        referenceDensity_bilinearForm_smul, bilinearForm_add]
    have hminus : referenceDensityGrassmannAuxiliaryImaginary α scale rhoPlus rhoMinus i =
        (Complex.I * c) • (a - b) := by
      simp [referenceDensityGrassmannAuxiliaryImaginary, a, b, c,
        referenceDensity_bilinearForm_smul, referenceDensity_bilinearForm_sub]
      congr 1
      ring
    have hdiff := referenceDensity_even_square_difference a b hab
    have hI : (Complex.I * c) ^ 2 = -c ^ 2 := by
      rw [mul_pow, Complex.I_sq]
      ring
    rw [hplus, hminus]
    calc
      (c • (a + b)) ^ 2 + ((Complex.I * c) • (a - b)) ^ 2 =
          c ^ 2 • (a + b) ^ 2 + (Complex.I * c) ^ 2 • (a - b) ^ 2 := by
            rw [smul_pow, smul_pow]
      _ = c ^ 2 • ((a + b) ^ 2 - (a - b) ^ 2) := by
            simp [hI, smul_sub]
            abel
      _ = c ^ 2 • ((4 : ℂ) • (a * b)) := by rw [hdiff]
      _ = (4 * c ^ 2) • (a * b) := by
            rw [smul_smul]
            congr 1
            ring
      _ = (4 * α ^ 2 * (scale i : ℂ) ^ 2) • (a * b) := by
            congr 1
            dsimp [c]
            ring
      _ = _ := by rfl
  have hsum :
      ((referenceDensityGrassmannAuxiliarySource α scale rhoPlus rhoMinus).map
        fun a => a ^ 2).sum =
        ∑ i : Fin m, (4 * α ^ 2 * (scale i : ℂ) ^ 2) •
          (bilinearForm d (rhoPlus i) * bilinearForm d (rhoMinus i)) := by
    simp only [referenceDensityGrassmannAuxiliarySource, List.map_append,
      List.sum_append, List.map_ofFn, List.sum_ofFn]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hpoint i
  rw [hsum, ← grassmann_rat_smul]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_smul]
  congr 1
  ring

/-- Grassmann-valued finite Hubbard–Stratonovich identity. The Gaussian
expectation is the coefficientwise finite moment sum from the module docstring, with the two
independent real Gaussian families encoded by the concatenated list. The matrices encode the
even density insertions as finite Grassmann bilinears. -/
theorem referenceDensityGrassmannHubbardStratonovich {d m : ℕ} (α : ℂ)
    (scale : Fin m → ℝ)
    (rhoPlus rhoMinus : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    referenceDensityNilpotentGaussianExpectation (d + 1)
        (referenceDensityGrassmannAuxiliarySource α scale rhoPlus rhoMinus) =
      IsNilpotent.exp (∑ i : Fin m,
        (2 * α ^ 2 * (scale i : ℂ) ^ 2) •
          (bilinearForm d (rhoPlus i) * bilinearForm d (rhoMinus i))) := by
  rw [referenceDensityNilpotentGaussianExpectation_eq_exp]
  · rw [referenceDensityGrassmannAuxiliarySource_quadraticForm]
    rfl
  · exact referenceDensityGrassmannAuxiliarySource_power_zero α scale rhoPlus rhoMinus
  · intro a ha b hb
    exact referenceDensityGrassmannAuxiliarySource_commute α scale rhoPlus rhoMinus a b ha hb

/-! ### Grassmann-valued Hubbard–Stratonovich identity

```lean
theorem referenceDensityGrassmannHubbardStratonovich {d m : ℕ} (α : ℂ)
    (scale : Fin m → ℝ)
    (rhoPlus rhoMinus : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    referenceDensityNilpotentGaussianExpectation (d + 1)
        (referenceDensityGrassmannAuxiliarySource α scale rhoPlus rhoMinus) =
      IsNilpotent.exp (∑ i : Fin m,
        (2 * α ^ 2 * (scale i : ℂ) ^ 2) •
          (bilinearForm d (rhoPlus i) * bilinearForm d (rhoMinus i)))
```

- Quantifiers: the finite Grassmann dimension `d`, number of covariance coordinates `m`, complex
  coupling `α`, real scales, and both density matrix families appear as theorem binders.
- Auxiliary field: concatenating the two `List.ofFn` families supplies two independent real
  Gaussian coordinates for each covariance mode.
- Density coefficients: `rhoPlus` and `rhoMinus` are evaluated as the even Grassmann bilinears
  `bilinearForm d`; their pairwise commutation and nilpotence are proved dependencies.
- Conclusion: the expectation equals the exponential of the chiral cross interaction, with
  coupling `2 α²` and the covariance weights `scale i ^ 2`, as in the Hubbard–Stratonovich identity.
- Definition convention: the module docstring states that the expectation is the finite sum of
  Gaussian moments, not an algebra-valued integral.

The normalized moment identity is `referenceDensityGaussianMoment_normalized`.
-/

end TiltedIsing.Impl.RG
