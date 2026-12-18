-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardEvaluation
public import TiltedIsing.Impl.RG.ReferenceUVFormalShellFlow
import Mathlib.Tactic

/-! # Route X, the partition half of (U): a coordinate majorant for the infrared factor

Route X bounds the partition polynomial `W_{L,N}(g)` at fixed volume `L`,
uniformly in the cutoff `N`, on a coupling disc whose radius does not depend on `L`. The
decomposition integrates the ultraviolet scales first and the finitely many modes
below scale `0` last:
`W_{L,N} = E_IR[exp S_N]`, where `S_N` is the formal effective action at scale `0` (vacuum
part included) restricted to the infrared fields, and `E_IR` is the infrared Gaussian
expectation. Only the effective action depends on `N`; the infrared algebra and `E_IR` do
not.

This file proves the analytic half of that reduction, in an abstract finite-dimensional
algebra:

* `basisCoordNorm`, `basisCoordNorm_mul_le`: the `ℓ¹` norm of the coordinates in a finite basis
 is submultiplicative up to the constant `basisMulConst`.
* `basisCoordNorm_coeff_pow_le'`: coordinate majorants for the powers of a power series.
* `tsum_norm_formalExp_mul_pow_le`: if the coefficients of `S` have coordinates bounded by
 `m r` and `Σ m r tʳ = μ < ∞`, then the formal exponential `Σ_j Sʲ/j!`, read through any
 linear functional `E`, is absolutely convergent at `t` with sum at most
 `(Σᵢ‖E bᵢ‖)(ν(1)+1) exp((C+1) μ)`. The radius is that of the majorant: no loss.
* `coeff_exp_subst_eq_sum`: the coefficient formula for `(exp A).subst S`, the formal
 exponential used by the shell flow (`referenceUV_formalExp`).
* `gmt20WardPartition_norm_le_of_irFactorization`: the partition half of (U) at fixed volume,
 conditional on the factorization at scale `0` and on bounds `K γ₀⁻ʳ` for the coordinates of
 the coefficients of `S_N`, uniform in `N`. The radius `γ₀` passes unchanged to the
 conclusion; the bound depends on `L` only through `K`, the basis and `E_IR`.

Nothing here is specific to the square torus.
-/

@[expose] public section

open PowerSeries Finset

namespace TiltedIsing.Impl.RG

section CoordNorm

variable {ι A : Type*} [Fintype ι] [CommRing A] [Algebra ℂ A]

/-- The `ℓ¹` norm of the coordinates of `a` in the finite basis `b`. -/
noncomputable def basisCoordNorm (b : Module.Basis ι ℂ A) (a : A) : ℝ :=
  ∑ i, ‖b.repr a i‖

theorem basisCoordNorm_nonneg (b : Module.Basis ι ℂ A) (a : A) : 0 ≤ basisCoordNorm b a :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem basisCoordNorm_zero (b : Module.Basis ι ℂ A) : basisCoordNorm b 0 = 0 := by
  simp [basisCoordNorm]

theorem basisCoordNorm_add_le (b : Module.Basis ι ℂ A) (a c : A) :
    basisCoordNorm b (a + c) ≤ basisCoordNorm b a + basisCoordNorm b c := by
  unfold basisCoordNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [map_add, Finsupp.add_apply]; exact norm_add_le _ _

theorem basisCoordNorm_smul (b : Module.Basis ι ℂ A) (c : ℂ) (a : A) :
    basisCoordNorm b (c • a) = ‖c‖ * basisCoordNorm b a := by
  simp [basisCoordNorm, Finset.mul_sum]

theorem basisCoordNorm_sum_le {κ : Type*} (b : Module.Basis ι ℂ A) (s : Finset κ) (f : κ → A) :
    basisCoordNorm b (∑ k ∈ s, f k) ≤ ∑ k ∈ s, basisCoordNorm b (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [basisCoordNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (basisCoordNorm_add_le b _ _).trans (by linarith)

theorem norm_repr_le_basisCoordNorm (b : Module.Basis ι ℂ A) (a : A) (i : ι) :
    ‖b.repr a i‖ ≤ basisCoordNorm b a :=
  Finset.single_le_sum (f := fun i => ‖b.repr a i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)

/-- The multiplication constant of the basis: `Σᵢⱼ ν(bᵢ bⱼ)`. -/
noncomputable def basisMulConst (b : Module.Basis ι ℂ A) : ℝ :=
  ∑ i, ∑ j, basisCoordNorm b (b i * b j)

theorem basisMulConst_nonneg (b : Module.Basis ι ℂ A) : 0 ≤ basisMulConst b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => basisCoordNorm_nonneg _ _

/-- The coordinate norm is submultiplicative up to `basisMulConst`. -/
theorem basisCoordNorm_mul_le (b : Module.Basis ι ℂ A) (a c : A) :
    basisCoordNorm b (a * c) ≤ basisMulConst b * basisCoordNorm b a * basisCoordNorm b c := by
  have hprod : a * c = ∑ i, ∑ j, (b.repr a i * b.repr c j) • (b i * b j) := by
    conv_lhs => rw [← b.sum_repr a, ← b.sum_repr c]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_mul_smul_comm _ _ _ _
  have hν := basisCoordNorm_nonneg b a
  have hν' := basisCoordNorm_nonneg b c
  rw [hprod]
  calc basisCoordNorm b (∑ i, ∑ j, (b.repr a i * b.repr c j) • (b i * b j))
      ≤ ∑ i, basisCoordNorm b (∑ j, (b.repr a i * b.repr c j) • (b i * b j)) :=
        basisCoordNorm_sum_le _ _ _
    _ ≤ ∑ i, ∑ j, basisCoordNorm b ((b.repr a i * b.repr c j) • (b i * b j)) :=
        Finset.sum_le_sum fun i _ => basisCoordNorm_sum_le _ _ _
    _ = ∑ i, ∑ j, ‖b.repr a i‖ * ‖b.repr c j‖ * basisCoordNorm b (b i * b j) := by
        simp only [basisCoordNorm_smul, norm_mul]
    _ ≤ ∑ i, ∑ j, basisCoordNorm b a * basisCoordNorm b c * basisCoordNorm b (b i * b j) := by
        gcongr with i _ j _
        · exact basisCoordNorm_nonneg _ _
        · exact norm_repr_le_basisCoordNorm b a i
        · exact norm_repr_le_basisCoordNorm b c j
    _ = basisMulConst b * basisCoordNorm b a * basisCoordNorm b c := by
        simp only [basisMulConst, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A linear functional is bounded by the coordinate norm. -/
theorem norm_linearMap_le_basisCoordNorm (b : Module.Basis ι ℂ A) (E : A →ₗ[ℂ] ℂ) (a : A) :
    ‖E a‖ ≤ (∑ i, ‖E (b i)‖) * basisCoordNorm b a := by
  conv_lhs => rw [← b.sum_repr a]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  calc ‖∑ i, b.repr a i * E (b i)‖ ≤ ∑ i, ‖b.repr a i * E (b i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖b.repr a i‖ * ‖E (b i)‖ := by simp only [norm_mul]
    _ ≤ ∑ i, basisCoordNorm b a * ‖E (b i)‖ := by
        gcongr with i _
        exact norm_repr_le_basisCoordNorm b a i
    _ = (∑ i, ‖E (b i)‖) * basisCoordNorm b a := by rw [← Finset.mul_sum, mul_comm]

end CoordNorm

/-! ### Majorants for powers -/

theorem coeff_mk_pow_nonneg (m : ℕ → ℝ) (hm : ∀ r, 0 ≤ m r) (j n : ℕ) :
    0 ≤ coeff n ((mk m) ^ j) := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ j ih =>
    rw [pow_succ, coeff_mul]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (ih _) (by rw [coeff_mk]; exact hm _)

section Powers

variable {ι A : Type*} [Fintype ι] [CommRing A] [Algebra ℂ A]

theorem basisCoordNorm_coeff_pow_le (b : Module.Basis ι ℂ A) (S : PowerSeries A)
    (m : ℕ → ℝ) (_hm : ∀ r, 0 ≤ m r) (hS : ∀ r, basisCoordNorm b (coeff r S) ≤ m r)
    (j n : ℕ) :
    basisCoordNorm b (coeff n (S ^ (j + 1))) ≤
      basisMulConst b ^ j * coeff n ((mk m) ^ (j + 1)) := by
  induction j generalizing n with
  | zero => simpa [coeff_mk] using hS n
  | succ j ih =>
    rw [pow_succ S, coeff_mul, pow_succ (mk m), coeff_mul, Finset.mul_sum]
    refine (basisCoordNorm_sum_le _ _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    have hC := basisMulConst_nonneg b
    calc basisCoordNorm b (coeff p.1 (S ^ (j + 1)) * coeff p.2 S)
        ≤ basisMulConst b * basisCoordNorm b (coeff p.1 (S ^ (j + 1))) *
            basisCoordNorm b (coeff p.2 S) := basisCoordNorm_mul_le _ _ _
      _ ≤ basisMulConst b * (basisMulConst b ^ j * coeff p.1 ((mk m) ^ (j + 1))) * m p.2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (ih p.1) hC) (hS p.2)
            (basisCoordNorm_nonneg b _)
            (mul_nonneg hC ((basisCoordNorm_nonneg b _).trans (ih p.1)))
      _ = basisMulConst b ^ (j + 1) * (coeff p.1 ((mk m) ^ (j + 1)) * coeff p.2 (mk m)) := by
          rw [coeff_mk]; ring

/-- The unified majorant, including `j = 0`:
`ν([xⁿ] Sʲ) ≤ (ν(1) + 1) (C + 1)ʲ [xⁿ] Mʲ`. -/
theorem basisCoordNorm_coeff_pow_le' (b : Module.Basis ι ℂ A) (S : PowerSeries A)
    (m : ℕ → ℝ) (hm : ∀ r, 0 ≤ m r) (hS : ∀ r, basisCoordNorm b (coeff r S) ≤ m r)
    (j n : ℕ) :
    basisCoordNorm b (coeff n (S ^ j)) ≤
      (basisCoordNorm b 1 + 1) * (basisMulConst b + 1) ^ j * coeff n ((mk m) ^ j) := by
  have hC := basisMulConst_nonneg b
  have hν1 := basisCoordNorm_nonneg b 1
  have hc := coeff_mk_pow_nonneg m hm j n
  rcases j with _ | j
  · simp only [pow_zero, coeff_one]
    split_ifs
    · simp
    · simp [basisCoordNorm_zero]
  · refine (basisCoordNorm_coeff_pow_le b S m hm hS j n).trans ?_
    have h1 : basisMulConst b ^ j ≤ (basisMulConst b + 1) ^ (j + 1) :=
      (pow_le_pow_left₀ hC (by linarith) j).trans
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ j))
    calc basisMulConst b ^ j * coeff n ((mk m) ^ (j + 1))
        ≤ (basisMulConst b + 1) ^ (j + 1) * coeff n ((mk m) ^ (j + 1)) :=
          mul_le_mul_of_nonneg_right h1 hc
      _ ≤ (basisCoordNorm b 1 + 1) * (basisMulConst b + 1) ^ (j + 1) *
            coeff n ((mk m) ^ (j + 1)) := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (mul_nonneg (by positivity) hc) (by linarith)

end Powers

/-- **Evaluation of the powers of a nonnegative majorant.** If `Σ m r tʳ` converges, then so does
`Σ [xⁿ] Mʲ tⁿ`, with sum `(Σ m r tʳ)ʲ`. -/
theorem tsum_coeff_mk_pow (m : ℕ → ℝ) (hm : ∀ r, 0 ≤ m r) {t : ℝ} (ht : 0 ≤ t)
    (hs : Summable fun r => m r * t ^ r) (j : ℕ) :
    Summable (fun n => coeff n ((mk m) ^ j) * t ^ n) ∧
      ∑' n, coeff n ((mk m) ^ j) * t ^ n = (∑' r, m r * t ^ r) ^ j := by
  induction j with
  | zero =>
    have h : (fun n => coeff n ((mk m) ^ 0) * t ^ n) = fun n => if n = 0 then 1 else 0 := by
      funext n
      rw [pow_zero, coeff_one]
      split_ifs with hn <;> simp [hn]
    rw [h, pow_zero]
    exact ⟨(hasSum_ite_eq 0 (1 : ℝ)).summable, (hasSum_ite_eq 0 (1 : ℝ)).tsum_eq⟩
  | succ j ih =>
    set f : ℕ → ℝ := fun n => coeff n ((mk m) ^ j) * t ^ n
    set g : ℕ → ℝ := fun n => m n * t ^ n
    have hf0 (n : ℕ) : 0 ≤ f n := mul_nonneg (coeff_mk_pow_nonneg m hm j n) (pow_nonneg ht n)
    have hg0 (n : ℕ) : 0 ≤ g n := mul_nonneg (hm n) (pow_nonneg ht n)
    have hfn : Summable fun n => ‖f n‖ := by
      simpa [Real.norm_of_nonneg (hf0 _)] using ih.1
    have hgn : Summable fun n => ‖g n‖ := by
      simpa [Real.norm_of_nonneg (hg0 _)] using hs
    have hrw : (fun n => coeff n ((mk m) ^ (j + 1)) * t ^ n) =
        fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, f kl.1 * g kl.2 := by
      funext n
      rw [pow_succ, coeff_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
      simp only [f, g, coeff_mk]
      rw [← hkl, pow_add]
      ring
    rw [hrw]
    refine ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hfn hgn).of_norm, ?_⟩
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn, ih.2, pow_succ]

/-- `Σ xʲ/j! = exp x` in `ℝ`. -/
theorem tsum_pow_div_factorial_eq_exp (x : ℝ) :
    ∑' j, x ^ j / (j.factorial : ℝ) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

section Main

variable {ι A : Type*} [Fintype ι] [CommRing A] [Algebra ℂ A]

/-- **The coordinate majorant for a formal exponential** (PROVED). Let `b` be a finite basis of
the commutative `ℂ`-algebra `A`, `E : A → ℂ` linear, and `S` a power series over `A` whose
coefficients have coordinate norms `ν([xʳ] S) ≤ m r`, with `Σ m r tʳ = μ < ∞` at `t ≥ 0`.
Then the coefficients `wₙ = E(Σ_{j ≤ n} [xⁿ] Sʲ / j!)` of `E` applied to the formal exponential
satisfy `Σ ‖wₙ‖ tⁿ ≤ (Σᵢ ‖E bᵢ‖)(ν(1) + 1) exp((C + 1) μ)`, `C = basisMulConst b`. -/
theorem tsum_norm_formalExp_mul_pow_le (b : Module.Basis ι ℂ A) (E : A →ₗ[ℂ] ℂ)
    (S : PowerSeries A) (m : ℕ → ℝ) (hm : ∀ r, 0 ≤ m r)
    (hS : ∀ r, basisCoordNorm b (coeff r S) ≤ m r) {t : ℝ} (ht : 0 ≤ t)
    (hs : Summable fun r => m r * t ^ r) :
    Summable (fun n => ‖E (∑ j ∈ Finset.range (n + 1),
        ((j.factorial : ℂ)⁻¹) • coeff n (S ^ j))‖ * t ^ n) ∧
      ∑' n, ‖E (∑ j ∈ Finset.range (n + 1), ((j.factorial : ℂ)⁻¹) • coeff n (S ^ j))‖ * t ^ n ≤
        (∑ i, ‖E (b i)‖) * (basisCoordNorm b 1 + 1) *
          Real.exp ((basisMulConst b + 1) * ∑' r, m r * t ^ r) := by
  set eb := ∑ i, ‖E (b i)‖ with heb
  set ν1 := basisCoordNorm b 1 + 1
  set D := basisMulConst b + 1
  set μ := ∑' r, m r * t ^ r
  set a : ℕ → ℝ := fun n => ‖E (∑ j ∈ Finset.range (n + 1),
      ((j.factorial : ℂ)⁻¹) • coeff n (S ^ j))‖ * t ^ n
  have heb0 : 0 ≤ eb := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hν1 : 0 ≤ ν1 := by have := basisCoordNorm_nonneg b 1; simp only [ν1]; linarith
  have hD : 0 ≤ D := by have := basisMulConst_nonneg b; simp only [D]; linarith
  set c : ℕ → ℕ → ℝ := fun n j => coeff n ((mk m) ^ j) * t ^ n
  have hc0 (n j : ℕ) : 0 ≤ c n j :=
    mul_nonneg (coeff_mk_pow_nonneg m hm j n) (pow_nonneg ht n)
  set T : ℕ → ℕ → ℝ := fun n j => eb * ν1 * (D ^ j / (j.factorial : ℝ)) * c n j
  have hT0 (n j : ℕ) : 0 ≤ T n j := by
    have := hc0 n j
    simp only [T]; positivity
  have ha0 (n : ℕ) : 0 ≤ a n := mul_nonneg (norm_nonneg _) (pow_nonneg ht n)
  -- pointwise: `a n ≤ Σ_{j ≤ n} T n j`
  have hpt (n : ℕ) : a n ≤ ∑ j ∈ Finset.range (n + 1), T n j := by
    have h1 := norm_linearMap_le_basisCoordNorm b E
      (∑ j ∈ Finset.range (n + 1), ((j.factorial : ℂ)⁻¹) • coeff n (S ^ j))
    have h2 := basisCoordNorm_sum_le b (Finset.range (n + 1))
      (fun j => ((j.factorial : ℂ)⁻¹) • coeff n (S ^ j))
    have h3 : ∀ j ∈ Finset.range (n + 1),
        basisCoordNorm b (((j.factorial : ℂ)⁻¹) • coeff n (S ^ j)) ≤
          ν1 * (D ^ j / (j.factorial : ℝ)) * coeff n ((mk m) ^ j) := by
      intro j _
      rw [basisCoordNorm_smul, norm_inv, Complex.norm_natCast]
      have h4 := basisCoordNorm_coeff_pow_le' b S m hm hS j n
      have hf : 0 < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
      calc (j.factorial : ℝ)⁻¹ * basisCoordNorm b (coeff n (S ^ j))
          ≤ (j.factorial : ℝ)⁻¹ * (ν1 * D ^ j * coeff n ((mk m) ^ j)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = ν1 * (D ^ j / (j.factorial : ℝ)) * coeff n ((mk m) ^ j) := by ring
    have h5 := h2.trans (Finset.sum_le_sum h3)
    calc a n ≤ eb * basisCoordNorm b (∑ j ∈ Finset.range (n + 1),
          ((j.factorial : ℂ)⁻¹) • coeff n (S ^ j)) * t ^ n :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg ht n)
      _ ≤ eb * (∑ j ∈ Finset.range (n + 1),
            ν1 * (D ^ j / (j.factorial : ℝ)) * coeff n ((mk m) ^ j)) * t ^ n := by
          gcongr
      _ = ∑ j ∈ Finset.range (n + 1), T n j := by
          simp only [T, c, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
  -- the double series in `ENNReal`
  have hev (j : ℕ) : ∑' n, ENNReal.ofReal (T n j) =
      ENNReal.ofReal (eb * ν1 * ((D * μ) ^ j / (j.factorial : ℝ))) := by
    obtain ⟨hsj, hvj⟩ := tsum_coeff_mk_pow m hm ht hs j
    have hcj : ∑' n, ENNReal.ofReal (c n j) = ENNReal.ofReal (μ ^ j) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => hc0 n j) hsj, hvj]
    have hcoef : 0 ≤ eb * ν1 * (D ^ j / (j.factorial : ℝ)) := by positivity
    simp only [T]
    simp_rw [ENNReal.ofReal_mul hcoef]
    rw [ENNReal.tsum_mul_left, hcj, ← ENNReal.ofReal_mul hcoef]
    congr 1
    rw [mul_pow]; ring
  have hexp : ∑' j, ENNReal.ofReal (eb * ν1 * ((D * μ) ^ j / (j.factorial : ℝ))) =
      ENNReal.ofReal (eb * ν1 * Real.exp (D * μ)) := by
    have hs' := (Real.summable_pow_div_factorial (D * μ)).mul_left (eb * ν1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by
        have : 0 ≤ (D * μ) ^ j / (j.factorial : ℝ) := by
          have hμ : 0 ≤ μ := tsum_nonneg fun r => mul_nonneg (hm r) (pow_nonneg ht r)
          positivity
        positivity) hs', tsum_mul_left, tsum_pow_div_factorial_eq_exp]
  have hbound : ∑' n, ENNReal.ofReal (a n) ≤ ENNReal.ofReal (eb * ν1 * Real.exp (D * μ)) := by
    calc ∑' n, ENNReal.ofReal (a n)
        ≤ ∑' n, ∑' j, ENNReal.ofReal (T n j) := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          calc ENNReal.ofReal (a n) ≤ ENNReal.ofReal (∑ j ∈ Finset.range (n + 1), T n j) :=
                ENNReal.ofReal_le_ofReal (hpt n)
            _ = ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (T n j) :=
                ENNReal.ofReal_sum_of_nonneg fun j _ => hT0 n j
            _ ≤ ∑' j, ENNReal.ofReal (T n j) := ENNReal.sum_le_tsum _
      _ = ∑' j, ∑' n, ENNReal.ofReal (T n j) := ENNReal.tsum_comm
      _ = ENNReal.ofReal (eb * ν1 * Real.exp (D * μ)) := by simp_rw [hev]; exact hexp
  have hne : ∑' n, ENNReal.ofReal (a n) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hsum : Summable a := by
    have h := ENNReal.summable_toReal hne
    simpa [ENNReal.toReal_ofReal (ha0 _)] using h
  refine ⟨hsum, ?_⟩
  have htr : ∑' n, a n = (∑' n, ENNReal.ofReal (a n)).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp [ENNReal.toReal_ofReal (ha0 _)]
  rw [htr]
  have hB : 0 ≤ eb * ν1 * Real.exp (D * μ) := by positivity
  calc (∑' n, ENNReal.ofReal (a n)).toReal
      ≤ (ENNReal.ofReal (eb * ν1 * Real.exp (D * μ))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    _ = eb * ν1 * Real.exp (D * μ) := ENNReal.toReal_ofReal hB

/-- **The evaluated bound** (PROVED). Under the hypotheses of `tsum_norm_formalExp_mul_pow_le`,
for every `‖g‖ ≤ t` the evaluated series `Σ wₙ gⁿ` is bounded by the same constant. -/
theorem norm_tsum_formalExp_le (b : Module.Basis ι ℂ A) (E : A →ₗ[ℂ] ℂ)
    (S : PowerSeries A) (m : ℕ → ℝ) (hm : ∀ r, 0 ≤ m r)
    (hS : ∀ r, basisCoordNorm b (coeff r S) ≤ m r) {t : ℝ} (ht : 0 ≤ t)
    (hs : Summable fun r => m r * t ^ r) (g : ℂ) (hg : ‖g‖ ≤ t) :
    ‖∑' n, E (∑ j ∈ Finset.range (n + 1), ((j.factorial : ℂ)⁻¹) • coeff n (S ^ j)) * g ^ n‖ ≤
      (∑ i, ‖E (b i)‖) * (basisCoordNorm b 1 + 1) *
        Real.exp ((basisMulConst b + 1) * ∑' r, m r * t ^ r) := by
  obtain ⟨hsum, hle⟩ := tsum_norm_formalExp_mul_pow_le b E S m hm hS ht hs
  set w : ℕ → ℂ := fun n =>
    E (∑ j ∈ Finset.range (n + 1), ((j.factorial : ℂ)⁻¹) • coeff n (S ^ j))
  have hdom (n : ℕ) : ‖w n * g ^ n‖ ≤ ‖w n‖ * t ^ n := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg g) hg n) (norm_nonneg _)
  have hsn : Summable fun n => ‖w n * g ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hsum
  exact (norm_tsum_le_tsum_norm hsn).trans
    ((hsn.tsum_le_tsum hdom hsum).trans hle)

end Main

/-- **The formal exponential of the shell flow, coefficientwise** (PROVED). For a power series
`S` over a commutative `ℂ`-algebra (also a `ℚ`-algebra) with zero constant term,
`[xⁿ] (exp A).subst S = Σ_{j ≤ n} [xⁿ] Sʲ / j!`. -/
theorem coeff_exp_subst_eq_sum {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra ℚ A]
    (S : PowerSeries A) (hS : constantCoeff S = 0) (n : ℕ) :
    coeff n ((PowerSeries.exp A).subst S) =
      ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℂ)⁻¹) • coeff n (S ^ j) := by
  have hsub := HasSubst.of_constantCoeff_zero (show MvPowerSeries.constantCoeff S = 0 from hS)
  have hcoe := PowerSeries.coeff_subst hsub (PowerSeries.exp A) (Finsupp.single () n)
  have hX : X ∣ S := (X_dvd_iff).2 hS
  have hzero (d : ℕ) (hd : n < d) : coeff n (S ^ d) = 0 := by
    obtain ⟨q, hq⟩ := pow_dvd_pow_of_dvd hX d
    rw [hq, coeff_X_pow_mul']
    split_ifs with h
    · omega
    · rfl
  have hrat : ∀ q : ℚ, algebraMap ℚ A q = algebraMap ℂ A (q : ℂ) := by
    intro q
    exact congrArg (fun f : ℚ →+* A => f q)
      (RingHom.ext_rat (algebraMap ℚ A) ((algebraMap ℂ A).comp (algebraMap ℚ ℂ)))
  change coeff n ((PowerSeries.exp A).subst S) = _ at hcoe ⊢
  calc coeff n ((PowerSeries.exp A).subst S)
      = ∑ᶠ d, coeff d (PowerSeries.exp A) • coeff n (S ^ d) := hcoe
    _ = ∑ d ∈ Finset.range (n + 1), coeff d (PowerSeries.exp A) • coeff n (S ^ d) := by
        apply finsum_eq_sum_of_support_subset
        intro d hd
        simp only [Function.mem_support] at hd
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra h
        exact hd (by rw [hzero d (by omega), smul_zero])
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [coeff_exp, smul_eq_mul, hrat, Algebra.smul_def]
        congr 2
        push_cast
        ring

/-! ### The partition half of (U) at fixed volume -/

/-- **The partition half of (U), conditional on the scale-zero factorization** (PROVED UNDER
FURTHER ASSUMPTIONS; a conditional helper, not a source result).

Fix the volume `L`. Suppose there are a finite basis `b` of a commutative `ℂ`-algebra `A` (the
infrared algebra), a linear functional `E` on `A` (the infrared expectation) and, for every
cutoff `N`, a power series `S N` over `A` (the effective action at scale `0`, vacuum included,
restricted to the infrared fields) such that

* `hfac`: `[gⁿ] W_{L,N} = E([gⁿ] exp S_N)`, the formal exponential written coefficientwise;
* `hS`: `ν([gʳ] S_N) ≤ K γ₀⁻ʳ` for all `N` and `r` (`ν` the coordinate norm of `b`).

Then for every `0 ≤ γ₁ < γ₀`, uniformly in `N` and `‖g‖ ≤ γ₁`, `|W_{L,N}(g)| ≤ B` with
`B = (Σᵢ‖E bᵢ‖)(ν(1)+1) exp((C+1) K/(1 - γ₁/γ₀))`. The radius `γ₀` is that of the
hypothesis; `A`, `b`, `E`, `K` may depend on `L` but not on `N`. -/
theorem gmt20WardPartition_norm_le_of_irFactorization (P : GMT20WardTorusParameters)
    (L : ℝ) (hL : 0 < L) {ι A : Type*} [Fintype ι] [CommRing A] [Algebra ℂ A]
    (b : Module.Basis ι ℂ A) (E : A →ₗ[ℂ] ℂ) (S : ℕ → PowerSeries A)
    (hfac : ∀ N n, coeff n (gmt20WardPartitionSeries P L hL N) =
      E (∑ j ∈ Finset.range (n + 1), ((j.factorial : ℂ)⁻¹) • coeff n ((S N) ^ j)))
    {K γ₀ : ℝ} (hK : 0 ≤ K) (hγ₀ : 0 < γ₀)
    (hS : ∀ N r, basisCoordNorm b (coeff r (S N)) ≤ K * γ₀⁻¹ ^ r)
    {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₁₀ : γ₁ < γ₀) (N : ℕ) (g : ℂ) (hg : ‖g‖ ≤ γ₁) :
    ‖∑' n, coeff n (gmt20WardPartitionSeries P L hL N) * g ^ n‖ ≤
      (∑ i, ‖E (b i)‖) * (basisCoordNorm b 1 + 1) *
        Real.exp ((basisMulConst b + 1) * (K * (1 - γ₁ / γ₀)⁻¹)) := by
  set q := γ₁ / γ₀ with hq
  have hq0 : 0 ≤ q := div_nonneg hγ₁ hγ₀.le
  have hq1 : q < 1 := (div_lt_one hγ₀).2 hγ₁₀
  have hm : ∀ r, 0 ≤ K * γ₀⁻¹ ^ r := fun r => mul_nonneg hK (by positivity)
  have hgeom (r : ℕ) : K * γ₀⁻¹ ^ r * γ₁ ^ r = K * q ^ r := by
    rw [hq, div_eq_mul_inv, mul_pow, mul_assoc, mul_comm (γ₀⁻¹ ^ r)]
  have hs : Summable fun r => K * γ₀⁻¹ ^ r * γ₁ ^ r := by
    simp_rw [hgeom]
    exact (summable_geometric_of_lt_one hq0 hq1).mul_left K
  have hμ : ∑' r, K * γ₀⁻¹ ^ r * γ₁ ^ r = K * (1 - q)⁻¹ := by
    simp_rw [hgeom]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have h := norm_tsum_formalExp_le b E (S N) (fun r => K * γ₀⁻¹ ^ r) hm (hS N) hγ₁ hs g hg
  rw [hμ] at h
  simp_rw [hfac N]
  exact h

/-- **The partition half of (U) from an infrared partition series** (PROVED UNDER FURTHER
ASSUMPTIONS; a conditional helper, not a source result). The same as
`gmt20WardPartition_norm_le_of_irFactorization`, with the factorization stated linearly: for
every cutoff `N` a power series `Z N` over the infrared algebra `A` with `Z N (0) = 1` and
`[gⁿ] W_{L,N} = E([gⁿ] Z_N)`, and the coordinate bound placed on the formal logarithm
`referenceUV_formalLog (Z N)` (the effective action at scale `0`, vacuum included). The formal
identity `exp ∘ log = id` (`referenceUV_formalExp_formalLog`) supplies the exponential. -/
theorem gmt20WardPartition_norm_le_of_irPartitionSeries (P : GMT20WardTorusParameters)
    (L : ℝ) (hL : 0 < L) {ι A : Type*} [Fintype ι] [CommRing A] [Algebra ℂ A] [Algebra ℚ A]
    (b : Module.Basis ι ℂ A) (E : A →ₗ[ℂ] ℂ) (Z : ℕ → PowerSeries A)
    (hZ0 : ∀ N, constantCoeff (Z N) = 1)
    (hfac : ∀ N n, coeff n (gmt20WardPartitionSeries P L hL N) = E (coeff n (Z N)))
    {K γ₀ : ℝ} (hK : 0 ≤ K) (hγ₀ : 0 < γ₀)
    (hS : ∀ N r, basisCoordNorm b (coeff r (referenceUV_formalLog (Z N))) ≤ K * γ₀⁻¹ ^ r)
    {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₁₀ : γ₁ < γ₀) (N : ℕ) (g : ℂ) (hg : ‖g‖ ≤ γ₁) :
    ‖∑' n, coeff n (gmt20WardPartitionSeries P L hL N) * g ^ n‖ ≤
      (∑ i, ‖E (b i)‖) * (basisCoordNorm b 1 + 1) *
        Real.exp ((basisMulConst b + 1) * (K * (1 - γ₁ / γ₀)⁻¹)) := by
  refine gmt20WardPartition_norm_le_of_irFactorization P L hL b E
    (fun N => referenceUV_formalLog (Z N)) (fun N n => ?_) hK hγ₀ hS hγ₁ hγ₁₀ N g hg
  have h0 : constantCoeff (referenceUV_formalLog (Z N)) = 0 :=
    constantCoeff_logOf (hZ0 N)
  rw [hfac N n, ← coeff_exp_subst_eq_sum _ h0, ← referenceUV_formalExp,
    referenceUV_formalExp_formalLog (hZ0 N)]

end TiltedIsing.Impl.RG

/-!
## Statement

### `gmt20WardPartition_norm_le_of_irPartitionSeries` (PROVED UNDER FURTHER ASSUMPTIONS)

- Role: the partition half of route X's input (U) (`GMT20WardFixedVolumeAnalyticBound`, first
 conjunct `‖W_{L,N}(g)‖ ≤ B`); not a source statement.
- Quantifiers: `L` and the infrared data `(A, b, E)` are fixed first; `K, γ₀` may depend on `L`
 but not on `N`; the conclusion holds for every `N` and every `‖g‖ ≤ γ₁ < γ₀` with the bound
 `B(L) = (Σᵢ‖E bᵢ‖)(ν(1)+1) exp((C_b+1) K (1-γ₁/γ₀)⁻¹)`, independent of `N` and `g`.
- Premises (NOT discharged here): `hfac` (the scale-zero factorization
 `[gⁿ] W_{L,N} = E_IR([gⁿ] Z_N)`), `hZ0` (normalization), `hS` (coordinate bounds on the
 formal logarithm of `Z_N`, uniform in `N`, with radius `γ₀`). For the form of route X,
 `γ₀` must not depend on `L` (the UV disc); `K` may.
- Constant dependence: the radius of the conclusion is the radius `γ₀` of `hS`, unchanged; the
 majorant does not shrink it.
- Shape: nothing square-specific.
-/
