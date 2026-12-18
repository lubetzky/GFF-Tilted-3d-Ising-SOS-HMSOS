-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceSpatialDecay
import Mathlib.Tactic

/-! # Uniformity over all multi-indices of a fixed order (Lemma 5.18 [`lem:infrared-covariance`]) -/

public section
namespace TiltedIsing.Impl.RG

/-- Uniformity over scales, flavors, and all multi-indices of a fixed
order for both actual continuous covariance interpolations. -/
theorem shellCovariance_uniform_spatial_order (D : InfraredShellData) (m : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ a b : ℕ, a + b = m → ∀ j flavor x,
      ‖shellMultiPartial (shellCovarianceInterpolation D j flavor) (a, b) x‖ ≤
        C * infraredScale D j ^ (1 + m) *
          Real.exp (-c * Real.sqrt (infraredScale D j * momentumNorm x)) ∧
      ‖shellMultiPartial (shellCovarianceRemainderInterpolation D j flavor) (a, b) x‖ ≤
        C * infraredScale D j ^ (2 + m) *
          Real.exp (-c * Real.sqrt (infraredScale D j * momentumNorm x)) := by
  classical
  choose Ag cg hAg hcg hg using fun i : Fin (m + 1) =>
    shellCovarianceInterpolation_uniform_bound_multiPartial D i.val (m - i.val)
  choose Ar cr hAr hcr hr using fun i : Fin (m + 1) =>
    shellCovarianceRemainderInterpolation_uniform_bound_multiPartial D i.val (m - i.val)
  let C := 1 + ∑ i : Fin (m + 1), (Ag i + Ar i)
  let c := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (m + 1) => min (cg i) (cr i))
  have hC : 0 < C := by
    have hsum := Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => add_nonneg (hAg i).le (hAr i).le)
    dsimp [C]
    linarith
  have hc : 0 < c := by
    dsimp [c]
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact lt_min (hcg i) (hcr i)
  have hcgi (i : Fin (m + 1)) : c ≤ cg i :=
    (Finset.inf'_le (fun i : Fin (m + 1) => min (cg i) (cr i)) (Finset.mem_univ i)).trans (min_le_left _ _)
  have hcri (i : Fin (m + 1)) : c ≤ cr i :=
    (Finset.inf'_le (fun i : Fin (m + 1) => min (cg i) (cr i)) (Finset.mem_univ i)).trans (min_le_right _ _)
  have hCi (i : Fin (m + 1)) : Ag i ≤ C ∧ Ar i ≤ C := by
    have h := Finset.single_le_sum (f := fun i : Fin (m + 1) => Ag i + Ar i)
      (fun i _ => add_nonneg (hAg i).le (hAr i).le) (Finset.mem_univ i)
    dsimp [C]
    constructor <;> linarith [hAg i, hAr i]
  refine ⟨C, c, hC, hc, ?_⟩
  intro a b hab j flavor x
  let i : Fin (m + 1) := ⟨a, by omega⟩
  have hd : m - i.val = b := by dsimp [i]; omega
  have ht : i.val + (m - i.val) = m := by dsimp [i]; omega
  have hgb := hg i j flavor x
  have hrb := hr i j flavor x
  rw [ht, hd] at hgb hrb
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  constructor
  · exact hgb.trans (by gcongr; exact (hCi i).1; exact hcgi i)
  · exact hrb.trans (by gcongr; exact (hCi i).2; exact hcri i)

/-- The complete spatial and weighted estimates, with the same pair of
constants for both kernels and every multi-index of total order `m`. -/
@[expose] def InfraredSpatialEstimates (D : InfraredShellData) (m : ℕ) (C c : ℝ) : Prop :=
  ∀ a b : ℕ, a + b = m → ∀ j flavor,
    (∀ x,
      ‖shellMultiPartial (shellCovarianceInterpolation D j flavor) (a, b) x‖ ≤
        C * infraredScale D j ^ (1 + m) *
          Real.exp (-c * Real.sqrt (infraredScale D j * momentumNorm x)) ∧
      ‖shellMultiPartial (shellCovarianceRemainderInterpolation D j flavor) (a, b) x‖ ≤
        C * infraredScale D j ^ (2 + m) *
          Real.exp (-c * Real.sqrt (infraredScale D j * momentumNorm x))) ∧
    (let g := fun x : ℤ × ℤ => shellMultiPartial
        (shellCovarianceInterpolation D j flavor) (a, b) (x.1, x.2)
     let r := fun x : ℤ × ℤ => shellMultiPartial
        (shellCovarianceRemainderInterpolation D j flavor) (a, b) (x.1, x.2)
     Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
        (infraredScale D j * momentumNorm (x.1, x.2))) * ‖g x‖) ∧
     infraredWeightedL1 (infraredScale D j) c g ≤ C * infraredScale D j ^ m / infraredScale D j ∧
     Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
        (infraredScale D j * momentumNorm (x.1, x.2))) * ‖r x‖) ∧
     infraredWeightedL1 (infraredScale D j) c r ≤ C * infraredScale D j ^ m)

/-- Both source spatial estimates and both source weighted ℓ¹ estimates
hold with a common positive pair of constants at each fixed total order. -/
theorem shellCovariance_uniform_spatial_estimates (D : InfraredShellData) (m : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ InfraredSpatialEstimates D m C c := by
  obtain ⟨A, c, hA, hc, hb⟩ := shellCovariance_uniform_spatial_order D m
  obtain ⟨K, hK, hw⟩ := infraredWeightedL1_le_of_decay c D.dStar.1 hc D.dStar.property
  refine ⟨(K + 1) * A, c, by positivity, hc, ?_⟩
  have hAC : A ≤ (K + 1) * A := by nlinarith
  intro a b hab j flavor
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  refine ⟨fun x => ⟨(hb a b hab j flavor x).1.trans (by gcongr),
    (hb a b hab j flavor x).2.trans (by gcongr)⟩, ?_⟩
  obtain ⟨hgs, hgb⟩ := hw (infraredScale D j) (A * infraredScale D j ^ (1 + m)) hs
    (infraredScale_le_dStar D j) (by positivity) _ (fun x => (hb a b hab j flavor (x.1, x.2)).1)
  obtain ⟨hrs, hrb⟩ := hw (infraredScale D j) (A * infraredScale D j ^ (2 + m)) hs
    (infraredScale_le_dStar D j) (by positivity) _ (fun x => (hb a b hab j flavor (x.1, x.2)).2)
  refine ⟨hgs, hgb.trans ?_, hrs, hrb.trans ?_⟩
  · calc
      _ = K * A * infraredScale D j ^ m / infraredScale D j := by rw [pow_add]; field_simp
      _ ≤ _ := by gcongr; nlinarith
  · calc
      _ = K * A * infraredScale D j ^ m := by rw [pow_add]; field_simp
      _ ≤ _ := by gcongr; nlinarith

end TiltedIsing.Impl.RG
