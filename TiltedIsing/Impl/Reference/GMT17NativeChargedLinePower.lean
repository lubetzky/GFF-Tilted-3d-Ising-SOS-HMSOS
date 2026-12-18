-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeLinePower
public import TiltedIsing.Impl.Reference.GMT17NativeSpatialWeight
import all TiltedIsing.Impl.Reference.GMT17NativeChargedRows
import all TiltedIsing.Impl.Reference.GMT17NativeMajoranaDoubling
import Mathlib.Tactic

/-! # Polynomial displacement moments of the charged torus line -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG SiteCluster
open scoped ENNReal

/-- Per-site summability of the fixed-shell covariance with a
prescribed polynomial moment, uniformly in the period. -/
theorem nativeChargedCovariance_powerMoment_bound (j p : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ ρ → ∀ (x : Site n) (a : Fin 4),
      (∑ y : Site n, ∑ b : Fin 4,
        (1 + ‖realPosition (centeredSiteLift (x - y))‖) ^ p *
          ‖nativeChargedCovariance n (finiteCovariance n j z)
            (nativeFastSiteEquiv n (x, a)) (nativeFastSiteEquiv n (y, b))‖) ≤ B := by
  classical
  obtain ⟨M, hM, hM₀, hbound⟩ := covariance_powerMoment_common_majorant j p hρ₀ hρ₁
  refine ⟨4 * (∑' r, M r), mul_nonneg (by norm_num) (tsum_nonneg hM₀), ?_⟩
  intro n z hz x a
  let f (y : Site n) := centeredSiteLift (x - y)
  have hf : Function.Injective f := by
    intro y y' h
    have h' := congrArg (reduceSite n) h
    simp only [f, reduceSite_centeredSiteLift] at h'
    exact sub_right_injective h'
  have hmass : (∑ y : Site n, M (f y)) ≤ ∑' r, M r := by
    calc
      _ = ∑ r ∈ Finset.univ.image f, M r := (Finset.sum_image (f := M) hf.injOn).symm
      _ ≤ _ := hM.sum_le_tsum _ fun r _ => hM₀ r
  calc
    _ ≤ ∑ y : Site n, ∑ _b : Fin 4, M (f y) := by
      refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun b _ => ?_
      rw [nativeChargedCovariance_site, norm_div, norm_covariance_centered]
      have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [htwo]
      refine (mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) (by norm_num))
        (by positivity)).trans ?_
      exact (hbound z hz a b (f y)).2 n (centeredSiteLift_mem_relativePositions n _)
    _ = 4 * ∑ y : Site n, M (f y) := by simp [Finset.mul_sum, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by norm_num)

/-- The symmetrized tree-line row satisfies the same weighted bound
after doubling the exterior generators. -/
theorem nativeChargedCovariance_edgePower_bound (j p : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ ρ →
      ∀ g : Fin (2 * (2 * pairCount n)),
        (∑' g', 2 * genKernel (nativeChargedCovariance n (finiteCovariance n j z)) g g' *
          (nativeEdgeMoment n g g') ^ p) ≤ ENNReal.ofReal G := by
  classical
  obtain ⟨B, hB, hrow⟩ := nativeChargedCovariance_powerMoment_bound j p hρ₀ hρ₁
  refine ⟨8 * B, by positivity, ?_⟩
  intro n z hz g
  let C := nativeChargedCovariance n (finiteCovariance n j z)
  let e := nativeFastSiteEquiv n
  let x := e.symm (genSite g)
  let w (s : Fin (2 * pairCount n)) :=
    (1 + ‖realPosition (centeredSiteLift (x.1 - (e.symm s).1))‖) ^ p
  have hw (s) : 0 ≤ w s := by dsimp only [w]; positivity
  have hskew (s t) : C t s = -C s t := by
    simp only [C, nativeChargedCovariance, Matrix.of_apply, finiteCovariance_skew n j z
      (internalLeg n (fastIndex (pairCount n) s)) (internalLeg n (fastIndex (pairCount n) t)), neg_div]
  let f (s : Fin (2 * pairCount n)) := w s * ‖C (genSite g) s‖
  have hf (s) : 0 ≤ f s := mul_nonneg (hw s) (norm_nonneg _)
  have hmass : (∑ s, f s) ≤ B := by
    calc
      _ = ∑ a : Site n × Fin 4, f (e a) :=
        (Fintype.sum_equiv e (fun a => f (e a)) f (fun _ => rfl)).symm
      _ = ∑ y : Site n, ∑ b : Fin 4,
          (1 + ‖realPosition (centeredSiteLift (x.1 - y))‖) ^ p * ‖C (e x) (e (y, b))‖ := by
        rw [Fintype.sum_prod_type]
        simp only [f, w, Equiv.symm_apply_apply, show e x = genSite g from e.apply_symm_apply _]
      _ ≤ B := hrow n z hz x.1 x.2
  rw [tsum_fintype]
  have hterm (g' : Fin (2 * (2 * pairCount n))) :
      2 * genKernel C g g' * ENNReal.ofReal (w (genSite g')) =
        4 * ENNReal.ofReal (f (genSite g')) := by
    simp only [genKernel, hskew (genSite g) (genSite g'), norm_neg, f]
    rw [← two_mul ‖C (genSite g) (genSite g')‖, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num, mul_assoc,
      mul_comm (ENNReal.ofReal ‖C _ _‖), ← ENNReal.ofReal_mul (hw _)]
  have hweight (i : Fin (2 * (2 * pairCount n))) :
      nativeEdgeMoment n g i ^ p = ENNReal.ofReal (w (genSite i)) := by
    rw [nativeEdgeMoment, dist_nativeGeneratorPosition, ENNReal.ofReal_pow (by positivity)]
  simp only [hweight]
  change (∑ g', 2 * genKernel C g g' * ENNReal.ofReal (w (genSite g'))) ≤ _
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_genSite (fun s => ENNReal.ofReal (f s)), ← mul_assoc,
    ← ENNReal.ofReal_sum_of_nonneg (fun s _ => hf s)]
  have h8 : (4 : ℝ≥0∞) * 2 = 8 := by exact_mod_cast (show (4 : ℕ) * 2 = 8 by decide)
  rw [h8]
  exact (mul_le_mul' (le_refl (8 : ℝ≥0∞)) (ENNReal.ofReal_le_ofReal hmass)).trans_eq (by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)])

end TiltedIsing.Impl.Reference.GMT17Native
