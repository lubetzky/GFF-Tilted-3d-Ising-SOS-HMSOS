-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RunningCurvatureSpatial
public import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import Mathlib.Tactic

/-! # Weighted lattice estimates with the running curvature gain -/

public section
namespace TiltedIsing.Impl.RG

/-- The spatial estimate and weighted lattice estimate with the same
constants, uniform in the shell factors and relative curvature.
This helper transfers the source Gevrey bounds; it is not a node statement.
-/
theorem runningCurvatureDifference_uniform_weighted_bound
    (δ A B K R smax : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hK : 0 < K) (hR : 0 < R) (hsmax : 0 < smax) (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ S : RunningCurvatureShell, RunningCurvatureShellBounds δ A B K R S →
    ∀ s : ℝ, 0 < s → s ≤ smax →
      (∀ x : ℝ × ℝ,
        ‖shellMultiPartial (shellInverseFourierInterpolation (S.difference s)) (a, b) x‖ ≤
          C * S.ratio * s ^ (1 + (a + b)) *
            Real.exp (-c * Real.sqrt (s * momentumNorm x))) ∧
      (let f := fun x : ℤ × ℤ => shellMultiPartial
          (shellInverseFourierInterpolation (S.difference s)) (a, b) (x.1, x.2)
       Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
          (s * momentumNorm (x.1, x.2))) * ‖f x‖) ∧
       infraredWeightedL1 s c f ≤ C * S.ratio * s ^ (a + b) / s) := by
  obtain ⟨P, c, hP, hc, hb⟩ :=
    runningCurvatureDifference_uniform_spatial_bound δ A B K R hδ hA hB hK hR a b
  obtain ⟨Q, hQ, hw⟩ := infraredWeightedL1_le_of_decay c smax hc hsmax
  refine ⟨(Q + 1) * P, c, by positivity, hc, ?_⟩
  have hPQ : P ≤ (Q + 1) * P := by nlinarith
  intro S hS s hs hsmax'
  have hr := hS.ratio_nonneg
  refine ⟨fun x => (hb S hS s hs x).trans (by gcongr), ?_⟩
  obtain ⟨hint, hnorm⟩ := hw s (P * S.ratio * s ^ (1 + (a + b))) hs hsmax'
    (by positivity) _ (fun x => hb S hS s hs (x.1, x.2))
  refine ⟨hint, hnorm.trans ?_⟩
  calc
    _ = Q * P * S.ratio * s ^ (a + b) / s := by rw [pow_add]; field_simp
    _ ≤ _ := by gcongr; nlinarith

/-- A single pair of constants works for every multi-index of a fixed
total order, as in the source's `C_m` convention. -/
theorem runningCurvatureDifference_uniform_spatial_order
    (δ A B K R : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hK : 0 < K) (hR : 0 < R) (m : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ a b : ℕ, a + b = m →
    ∀ S : RunningCurvatureShell, RunningCurvatureShellBounds δ A B K R S →
    ∀ s : ℝ, 0 < s → ∀ x : ℝ × ℝ,
      ‖shellMultiPartial (shellInverseFourierInterpolation (S.difference s)) (a, b) x‖ ≤
        C * S.ratio * s ^ (1 + m) * Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
  classical
  choose P c hP hc hb using fun i : Fin (m + 1) =>
    runningCurvatureDifference_uniform_spatial_bound δ A B K R hδ hA hB hK hR i.val (m - i.val)
  let C := 1 + ∑ i : Fin (m + 1), P i
  let d := Finset.univ.inf' Finset.univ_nonempty c
  have hC : 0 < C := by
    have hh := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hP i).le)
    dsimp [C]
    linarith
  have hd : 0 < d := by dsimp [d]; rw [Finset.lt_inf'_iff]; exact fun i _ => hc i
  refine ⟨C, d, hC, hd, ?_⟩
  intro a b hab S hS s hs x
  have hr := hS.ratio_nonneg
  let i : Fin (m + 1) := ⟨a, by omega⟩
  have hbi : m - i.val = b := by dsimp [i]; omega
  have hp : P i ≤ C := by
    have hh := Finset.single_le_sum (f := P) (fun j _ => (hP j).le) (Finset.mem_univ i)
    dsimp [C]
    linarith
  have hdi : d ≤ c i := Finset.inf'_le c (Finset.mem_univ i)
  have hh := hb i S hS s hs x
  rw [hbi, hab] at hh
  exact hh.trans (by gcongr)

/-- Common constants for the spatial and weighted estimates at order `m`.
All constants precede the shell factors and relative curvature. -/
theorem runningCurvatureDifference_uniform_order_estimates
    (δ A B K R smax : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hK : 0 < K) (hR : 0 < R) (hsmax : 0 < smax) (m : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ a b : ℕ, a + b = m →
    ∀ S : RunningCurvatureShell, RunningCurvatureShellBounds δ A B K R S →
    ∀ s : ℝ, 0 < s → s ≤ smax →
      (∀ x : ℝ × ℝ,
        ‖shellMultiPartial (shellInverseFourierInterpolation (S.difference s)) (a, b) x‖ ≤
          C * S.ratio * s ^ (1 + m) * Real.exp (-c * Real.sqrt (s * momentumNorm x))) ∧
      (let f := fun x : ℤ × ℤ => shellMultiPartial
          (shellInverseFourierInterpolation (S.difference s)) (a, b) (x.1, x.2)
       Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
          (s * momentumNorm (x.1, x.2))) * ‖f x‖) ∧
       infraredWeightedL1 s c f ≤ C * S.ratio * s ^ m / s) := by
  obtain ⟨P, c, hP, hc, hb⟩ :=
    runningCurvatureDifference_uniform_spatial_order δ A B K R hδ hA hB hK hR m
  obtain ⟨Q, hQ, hw⟩ := infraredWeightedL1_le_of_decay c smax hc hsmax
  refine ⟨(Q + 1) * P, c, by positivity, hc, ?_⟩
  have hPQ : P ≤ (Q + 1) * P := by nlinarith
  intro a b hab S hS s hs hsmax'
  have hr := hS.ratio_nonneg
  refine ⟨fun x => (hb a b hab S hS s hs x).trans (by gcongr), ?_⟩
  obtain ⟨hint, hnorm⟩ := hw s (P * S.ratio * s ^ (1 + m)) hs hsmax'
    (by positivity) _ (fun x => hb a b hab S hS s hs (x.1, x.2))
  refine ⟨hint, hnorm.trans ?_⟩
  calc
    _ = Q * P * S.ratio * s ^ m / s := by rw [pow_add]; field_simp
    _ ≤ _ := by gcongr; nlinarith

end TiltedIsing.Impl.RG
