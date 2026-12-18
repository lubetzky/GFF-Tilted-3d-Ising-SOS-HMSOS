-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWeightGluing
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeMarkedNorm
import Mathlib.Tactic

/-! # The chart exponential of receiving words factors over the receiving displacements

For two words `x`, `y` of the quotient the diameter of `x` is at most the diameter of `y` plus the sum
of the displacements `dist (x i) (y i)`. Since the square root is subadditive, the chart exponential
`exp (κ √(s diam x))` is at most `exp (κ √(s diam y))` times the product over the slots of
`exp (κ √(s dist (x i) (y i)))`: the same rate `κ` on every receiving slot. Taking for `y` the
sites of a history, the receiving displacements are paid by the weighted rows of the receiving
coefficient and the diameter of the sites by the long reserve of the history. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical TiltedIsing.Impl.RG

/-- The diameter of a word is at most the diameter of a second word plus the total displacement. -/
theorem uvJetDiameter_le_add (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {d : ℕ}
    (x y : Fin d → (ℤ × ℤ) ⧸ Γ) :
    finiteVolumeJetDiameter Γ x ≤ finiteVolumeJetDiameter Γ y +
      ∑ i, finiteVolumeJetDistance Γ (x i - y i) := by
  let _ := finiteVolumeJetPseudoMetric Γ
  rw [finiteVolumeJetDiameter_eq_diam, finiteVolumeJetDiameter_eq_diam]
  have hd (a b : (ℤ × ℤ) ⧸ Γ) : dist a b = finiteVolumeJetDistance Γ (a - b) := rfl
  have hS : 0 ≤ ∑ i, finiteVolumeJetDistance Γ (x i - y i) :=
    Finset.sum_nonneg fun i _ => finiteVolumeJetDistance_nonneg Γ _
  apply Metric.diam_le_of_forall_dist_le (add_nonneg Metric.diam_nonneg hS)
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  by_cases hij : i = j
  · subst hij
    rw [dist_self]
    exact add_nonneg Metric.diam_nonneg hS
  · have h1 : dist (x i) (x j) ≤ dist (x i) (y i) + dist (y i) (y j) + dist (y j) (x j) := by
      have := dist_triangle (x i) (y j) (x j)
      have := dist_triangle (x i) (y i) (y j)
      linarith
    have h2 : dist (y i) (y j) ≤ Metric.diam (Set.range y) :=
      Metric.dist_le_diam_of_mem (Set.finite_range y).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩
    have h3 : dist (x i) (y i) + dist (y j) (x j) ≤ ∑ k, finiteVolumeJetDistance Γ (x k - y k) := by
      rw [dist_comm (y j) (x j), hd, hd]
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => finiteVolumeJetDistance Γ (x k - y k))
        (Finset.subset_univ {i, j}) (fun k _ _ => finiteVolumeJetDistance_nonneg Γ _)
      rwa [Finset.sum_pair hij] at this
    linarith

/-- Subadditivity of the square root. -/
theorem uvSqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Subadditivity of the square root over a finite sum. -/
theorem uvSqrt_sum_le {ι : Type*} (t : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Real.sqrt (∑ i ∈ t, a i) ≤ ∑ i ∈ t, Real.sqrt (a i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hs : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg fun i _ => ha i
    linarith [uvSqrt_add_le (ha j) hs]

/-- The chart exponential of a word is at most that of a reference word times the exponentials of
the displacements of its slots, at the same rate. -/
theorem uvChartExponential_le_prod (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {d : ℕ}
    (x y : Fin d → (ℤ × ℤ) ⧸ Γ) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ x)) ≤
      Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ y)) *
        ∏ i, Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ (x i - y i))) := by
  rw [← Real.exp_sum, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hD : 0 ≤ finiteVolumeJetDiameter Γ y := NNReal.coe_nonneg _
  have hdist (i : Fin d) : 0 ≤ finiteVolumeJetDistance Γ (x i - y i) :=
    finiteVolumeJetDistance_nonneg Γ _
  have h1 : Real.sqrt (s * finiteVolumeJetDiameter Γ x) ≤
      Real.sqrt (s * (finiteVolumeJetDiameter Γ y + ∑ i, finiteVolumeJetDistance Γ (x i - y i))) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (uvJetDiameter_le_add Γ x y) hs)
  have h2 : Real.sqrt (s * (finiteVolumeJetDiameter Γ y +
      ∑ i, finiteVolumeJetDistance Γ (x i - y i))) ≤
      Real.sqrt (s * finiteVolumeJetDiameter Γ y) +
        ∑ i, Real.sqrt (s * finiteVolumeJetDistance Γ (x i - y i)) := by
    rw [mul_add, Finset.mul_sum]
    have hsum := uvSqrt_sum_le Finset.univ (fun i : Fin d => s * finiteVolumeJetDistance Γ (x i - y i))
      fun i => mul_nonneg hs (hdist i)
    have hadd := uvSqrt_add_le (mul_nonneg hs hD)
      (Finset.sum_nonneg (s := (Finset.univ : Finset (Fin d)))
        fun i _ => mul_nonneg hs (hdist i))
    linarith
  have := mul_le_mul_of_nonneg_left (h1.trans h2) hκ
  rw [mul_add, Finset.mul_sum] at this
  exact this

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
