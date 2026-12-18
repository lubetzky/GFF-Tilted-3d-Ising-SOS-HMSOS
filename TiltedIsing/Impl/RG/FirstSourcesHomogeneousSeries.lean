-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesPowerSeries
import Mathlib.Tactic

/-! # Absolutely summing homogeneous source polynomials

An auxiliary analytic interchange for Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Degrees may
vary across the summation carrier, and no dimension factor is introduced.
-/

@[expose] public section
open Classical
open scoped BigOperators Topology NNReal ENNReal
namespace TiltedIsing.Impl.RG

/-- Embed one continuous homogeneous polynomial into its formal series. -/
noncomputable def firstSourceHomogeneousSeries {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ) :
    FormalMultilinearSeries ℂ E ℂ :=
  fun m => if h : n = m then h ▸ p else 0

theorem firstSourceHomogeneousSeries_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ) (m : ℕ) :
    ‖firstSourceHomogeneousSeries p m‖ = if m = n then ‖p‖ else 0 := by
  by_cases h : n = m
  · subst m
    simp [firstSourceHomogeneousSeries]
  · simp [firstSourceHomogeneousSeries,h,Ne.symm h]

/-- A homogeneous polynomial has its literal one-term Taylor series
on every finite positive ball. -/
theorem firstSourceHomogeneous_hasFPowerSeriesOnBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ)
    (r : ℝ≥0) (hr : 0 < r) :
    HasFPowerSeriesOnBall (fun y => p (fun _ => y)) (firstSourceHomogeneousSeries p) 0 r := by
  have hs : Summable (fun m => ‖firstSourceHomogeneousSeries p m‖ * (r : ℝ)^m) := by
    simp only [firstSourceHomogeneousSeries_norm,ite_mul,zero_mul]
    exact summable_of_ne_finset_zero (s := {n}) (fun m hm => by simp_all)
  refine ⟨FormalMultilinearSeries.le_radius_of_summable_norm _ hs,by exact_mod_cast hr,?_⟩
  intro y hy
  have he (m : ℕ) : firstSourceHomogeneousSeries p m (fun _ => y) =
      if m = n then p (fun _ => y) else 0 := by
    by_cases h : n = m
    · subst m
      simp [firstSourceHomogeneousSeries]
    · simp [firstSourceHomogeneousSeries,h,Ne.symm h]
  simpa only [he,zero_add] using hasSum_ite_eq n (p (fun _ => y))

/-- One absolute norm sum controls the full joint Taylor series,
including the interchange of polynomial degree and input tuple. -/
theorem firstSourceHomogeneous_hasFPowerSeriesOnBall_tsum {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (degree : ι → ℕ)
    (p : (i : ι) → ContinuousMultilinearMap ℂ (fun _ : Fin (degree i) => E) ℂ)
    (r : ℝ≥0) (hr : 0 < r)
    (hs : Summable (fun i => ‖p i‖ * (r : ℝ)^(degree i))) :
    HasFPowerSeriesOnBall (fun y => ∑' i, p i (fun _ => y))
      (firstSourceSumPowerSeries (fun i => firstSourceHomogeneousSeries (p i))) 0 r := by
  apply firstSource_hasFPowerSeriesOnBall_tsum _ _ 0 r hr
    (fun i => firstSourceHomogeneous_hasFPowerSeriesOnBall (p i) r hr)
  apply (summable_prod_of_nonneg (fun _ => by positivity)).mpr
  constructor
  · intro i
    simp only [firstSourceHomogeneousSeries_norm,ite_mul,zero_mul]
    exact summable_of_ne_finset_zero (s := {degree i}) (fun m hm => by simp_all)
  · convert hs using 1
    funext i
    simp only [firstSourceHomogeneousSeries_norm,ite_mul,zero_mul]
    rw [tsum_eq_single (degree i)]
    · simp
    · intro m hm
      simp [hm]

end TiltedIsing.Impl.RG
