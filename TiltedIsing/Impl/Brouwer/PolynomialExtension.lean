-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Brouwer.SmallTimeVolume
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Polynomial extension of the volume identity

A step in the proof of Brouwer's fixed-point theorem, which follows the volume
argument of J. Milnor (Amer. Math. Monthly 85 (1978), 521--524) as simplified by C. A. Rogers
(Amer. Math. Monthly 87 (1980), 525--527).

For an endomorphism `A` of a finite-dimensional real vector space `V` the function
`t ↦ det (1 + t • A)` is a polynomial of degree at most `finrank ℝ V`
(`TiltedIsing.Impl.Brouwer.exists_polynomial_det_one_add_smul`). Lagrange interpolation at
`finrank ℝ V + 1` nodes in the interval of validity of the small-time volume identity
(`TiltedIsing.Impl.Brouwer.exists_pos_forall_integral_det_one_add_smul_eq`) therefore extends the
identity to `t = 1`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Brouwer

open Metric Set MeasureTheory Polynomial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The function `t ↦ det (1 + t • A)` is a polynomial of degree at most `finrank ℝ V`. -/
theorem exists_polynomial_det_one_add_smul (A : V →L[ℝ] V) :
    ∃ p : ℝ[X], p.natDegree ≤ Module.finrank ℝ V ∧
      ∀ t : ℝ, p.eval t = ((1 : V →L[ℝ] V) + t • A).det := by
  set b := Module.finBasis ℝ V
  set M := LinearMap.toMatrix b b (A : V →ₗ[ℝ] V)
  refine ⟨Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin (Module.finrank ℝ V))
    (Fin (Module.finrank ℝ V)) ℝ).map C), ?_, fun t => ?_⟩
  · simpa using natDegree_det_X_add_C_le M 1
  · have h := RingHom.map_det (evalRingHom t) ((X : ℝ[X]) • M.map C +
      (1 : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ).map C)
    have h2 : (evalRingHom t).mapMatrix ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin (Module.finrank ℝ V))
        (Fin (Module.finrank ℝ V)) ℝ).map C) = t • M + 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
        exact mul_comm _ _
      · simp [hij]; exact mul_comm _ _
    have h3 : ((1 : V →L[ℝ] V) + t • A).det = (t • M + 1).det := by
      rw [add_comm]
      change LinearMap.det ((t • A + 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) = _
      rw [← LinearMap.det_toMatrix b]
      simp [M]
    rw [h3, ← h2, ← h]
    rfl

/-- Lagrange extrapolation: if `p` is a real polynomial of degree at most `n`, then its value at `1`
is the combination, with coefficients `(Lagrange.basis s v i).eval 1`, of its values at the `n + 1`
nodes `v i`, `i ∈ s = range (n + 1)`. -/
theorem eval_one_eq_sum_basis {s : Finset ℕ} {v : ℕ → ℝ} (hv : Set.InjOn v s) {p : ℝ[X]}
    (hp : p.degree < s.card) :
    p.eval 1 = ∑ i ∈ s, (Lagrange.basis s v i).eval 1 * p.eval (v i) := by
  have h := congrArg (eval 1) (Lagrange.eq_interpolate hv hp)
  rw [Lagrange.interpolate_apply, eval_finsetSum] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, mul_comm]

variable [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
  {G : V → V} {G' : V → V →L[ℝ] V}

/-- **Volume identity at `t = 1`** (Milnor, Rogers).  Let `G` be differentiable within the closed
unit ball `B` with continuous derivative `G'` on `B`, vanishing on the unit sphere, and such that
`x + t • G x ∈ B` for `x ∈ B` and `t ∈ [0, 1]`.  Then the integral over `B` of `det (1 + G' x)`
equals the volume of `B`. -/
theorem integral_det_one_add_eq_measure
    (hG : ∀ x ∈ closedBall (0 : V) 1, HasFDerivWithinAt G (G' x) (closedBall (0 : V) 1) x)
    (hG'c : ContinuousOn G' (closedBall (0 : V) 1)) (hG0 : ∀ z : V, ‖z‖ = 1 → G z = 0)
    (hmaps : ∀ x ∈ closedBall (0 : V) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖x + t • G x‖ ≤ 1) :
    ∫ x in closedBall (0 : V) 1, ((1 : V →L[ℝ] V) + G' x).det ∂μ =
      (μ (closedBall (0 : V) 1)).toReal := by
  obtain ⟨t₀, ht₀, hint⟩ := exists_pos_forall_integral_det_one_add_smul_eq μ hG hG'c hG0 hmaps
  set n := Module.finrank ℝ V with hn
  set s : Finset ℕ := Finset.range (n + 1) with hs
  set v : ℕ → ℝ := fun i => t₀ * ((i : ℝ) + 1) / ((n : ℝ) + 2) with hvdef
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hv : Set.InjOn v s := by
    intro i _ j _ hij
    have h : ((i : ℝ) + 1) = (j : ℝ) + 1 := by
      have := hij
      simp only [hvdef] at this
      field_simp at this
      exact this
    exact_mod_cast (add_right_cancel h)
  have hvmem : ∀ i ∈ s, v i ∈ Ico 0 t₀ := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      exact_mod_cast Nat.succ_le_succ this
    refine ⟨by positivity, ?_⟩
    simp only [hvdef]
    rw [div_lt_iff₀ hn2]
    nlinarith
  set w : ℕ → ℝ := fun i => (Lagrange.basis s v i).eval 1 with hw
  have hwsum : ∑ i ∈ s, w i = 1 := by
    simp only [hw]
    rw [← eval_finsetSum, Lagrange.sum_basis hv ⟨0, by simp [hs]⟩, eval_one]
  have hpt : ∀ x : V, ((1 : V →L[ℝ] V) + G' x).det =
      ∑ i ∈ s, w i * ((1 : V →L[ℝ] V) + v i • G' x).det := by
    intro x
    obtain ⟨p, hp, hpe⟩ := exists_polynomial_det_one_add_smul (G' x)
    have hdeg : p.degree < s.card := by
      refine lt_of_le_of_lt degree_le_natDegree ?_
      simp only [hs, Finset.card_range]
      exact_mod_cast Nat.lt_succ_of_le hp
    have h := eval_one_eq_sum_basis hv hdeg
    rw [hpe 1, one_smul] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by rw [hpe]
  have hcont : ∀ t : ℝ, ContinuousOn (fun x => ((1 : V →L[ℝ] V) + t • G' x).det)
      (closedBall (0 : V) 1) := fun t =>
    ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_const.add (hG'c.const_smul t))
  have hintble : ∀ t : ℝ, IntegrableOn (fun x => ((1 : V →L[ℝ] V) + t • G' x).det)
      (closedBall (0 : V) 1) μ := fun t =>
    (hcont t).integrableOn_compact (isCompact_closedBall (0 : V) 1)
  calc ∫ x in closedBall (0 : V) 1, ((1 : V →L[ℝ] V) + G' x).det ∂μ
      = ∫ x in closedBall (0 : V) 1, ∑ i ∈ s, w i * ((1 : V →L[ℝ] V) + v i • G' x).det ∂μ := by
        simp_rw [hpt]
    _ = ∑ i ∈ s, w i * ∫ x in closedBall (0 : V) 1, ((1 : V →L[ℝ] V) + v i • G' x).det ∂μ := by
        rw [integral_finsetSum _ fun i _ => (hintble (v i)).const_mul (w i)]
        exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    _ = ∑ i ∈ s, w i * (μ (closedBall (0 : V) 1)).toReal :=
        Finset.sum_congr rfl fun i hi => by rw [hint (v i) (hvmem i hi)]
    _ = (μ (closedBall (0 : V) 1)).toReal := by rw [← Finset.sum_mul, hwsum, one_mul]

end TiltedIsing.Impl.Brouwer
