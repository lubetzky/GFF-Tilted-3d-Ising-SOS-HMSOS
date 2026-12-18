-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinear
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceNorm
import Mathlib.Tactic

/-! # Zero-momentum subtraction at the source edge -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Localize a bilinear pair by putting its zero-momentum readout at the
source site. The position tuple is relative to that site (Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] noncomputable def sourceBilinearLocal
    (k : (Fin 2 → ℤ × ℤ) → ℂ) (x : Fin 2 → ℤ × ℤ) : ℂ :=
  if x = 0 then ∑' y, k y else 0

/-- The anchored local term has the same zero-momentum readout. -/
theorem sourceBilinearLocal_tsum (k : (Fin 2 → ℤ × ℤ) → ℂ) :
    ∑' x, sourceBilinearLocal k x = ∑' x, k x := by
  simp [sourceBilinearLocal, tsum_ite_eq]

/-- The zero-jet remainder has zero readout on every absolutely summable
bilinear position kernel. -/
theorem sourceBilinearRemainder_tsum_of_summable
    {k : (Fin 2 → ℤ × ℤ) → ℂ} (hk : Summable k) :
    ∑' x, (k x - sourceBilinearLocal k x) = 0 := by
  have hloc : Summable (sourceBilinearLocal k) :=
    summable_of_ne_finset_zero (s := {0}) (by
      intro x hx
      simp only [Finset.mem_singleton] at hx
      simp [sourceBilinearLocal, hx])
  rw [hk.tsum_sub hloc, sourceBilinearLocal_tsum, sub_self]

/-- A scale-weighted moment about the source. This is in external position
variables even when their pairwise diameter is zero. -/
@[expose] noncomputable def sourceBilinearMomentWeight
    (κ s : ℝ) (x : Fin 2 → ℤ × ℤ) : ℝ :=
  s * (∑ i, ‖rgIntegerDisplacement (x i)‖) * jetPositionWeight κ s x

/-- Localization at the source does not change the weighted first moment
of the remainder since the moment weight vanishes on the local support. -/
theorem sourceBilinearMomentWeight_mul_norm_remainder
    (κ s : ℝ) (k : (Fin 2 → ℤ × ℤ) → ℂ) (x : Fin 2 → ℤ × ℤ) :
    sourceBilinearMomentWeight κ s x * ‖k x - sourceBilinearLocal k x‖ =
      sourceBilinearMomentWeight κ s x * ‖k x‖ := by
  by_cases hx : x = 0
  · subst x
    simp [sourceBilinearMomentWeight, rgIntegerDisplacement]
  · simp [sourceBilinearLocal, hx]

/-- At half scale the bilinear moment gains a factor one half
(Lemma 5.30 [`lem:source-endpoints-localization`]), with the spatial weight at the new scale. -/
theorem sourceBilinearMomentWeight_half_le {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (x : Fin 2 → ℤ × ℤ) :
    sourceBilinearMomentWeight κ (s / 2) x ≤ sourceBilinearMomentWeight κ s x / 2 := by
  have hw := jetPositionWeight_scale_mono x hκ (show s / 2 ≤ s by linarith)
  unfold sourceBilinearMomentWeight
  calc
    _ ≤ s / 2 * (∑ i, ‖rgIntegerDisplacement (x i)‖) * jetPositionWeight κ s x :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

/-- The localized zero-jet bilinear has first-moment gain one half in the
uncontracted, unnormalized step. This compares actual absolutely summable
moment sums at successive scales. -/
theorem sourceBilinearRemainder_moment_half_le_of_summable {κ s : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) (k : (Fin 2 → ℤ × ℤ) → ℂ)
    (hk : Summable fun x => sourceBilinearMomentWeight κ s x * ‖k x‖) :
    (∑' x, sourceBilinearMomentWeight κ (s / 2) x *
      ‖k x - sourceBilinearLocal k x‖) ≤
      (∑' x, sourceBilinearMomentWeight κ s x * ‖k x‖) / 2 := by
  simp only [sourceBilinearMomentWeight_mul_norm_remainder, div_eq_mul_inv, ← tsum_mul_right]
  have hb (x : Fin 2 → ℤ × ℤ) :
      sourceBilinearMomentWeight κ (s / 2) x * ‖k x‖ ≤
        sourceBilinearMomentWeight κ s x * ‖k x‖ * 2⁻¹ := by
    convert mul_le_mul_of_nonneg_right (sourceBilinearMomentWeight_half_le hκ hs x)
      (norm_nonneg (k x)) using 1
    ring
  have hn (x : Fin 2 → ℤ × ℤ) :
      0 ≤ sourceBilinearMomentWeight κ (s / 2) x * ‖k x‖ := by
    unfold sourceBilinearMomentWeight jetPositionWeight
    positivity
  exact (Summable.of_nonneg_of_le hn hb (hk.mul_right _)).tsum_le_tsum hb (hk.mul_right _)

/-- Pairwise diameter alone gives no scale gain on the zero-jet bilinear
subspace. A zero-readout difference can be supported on two distinct
coincident tuples, each of diameter zero. -/
theorem sourceBilinearRemainder_diameterWeight_no_strict_gain
    (κ s r : ℝ) (hr : r < 1) :
    ∃ k : (Fin 2 → ℤ × ℤ) → ℂ,
      Summable k ∧ (∑' x, k x) = 0 ∧
      r * (∑' x, jetPositionWeight κ s x * ‖k x‖) <
        ∑' x, jetPositionWeight κ (s / 2) x * ‖k x‖ := by
  let a : Fin 2 → ℤ × ℤ := fun _ => (1, 0)
  have ha : a ≠ 0 := by
    intro h
    have h₀ := congrArg (fun u : Fin 2 → ℤ × ℤ => (u 0).1) h
    norm_num [a] at h₀
  let k : (Fin 2 → ℤ × ℤ) → ℂ :=
    fun x => (if x = a then 1 else 0) - (if x = 0 then 1 else 0)
  have hs (b : Fin 2 → ℤ × ℤ) {𝕜 : Type} [NormedAddCommGroup 𝕜] (v : 𝕜) :
      Summable (fun x => if x = b then v else 0) :=
    summable_of_ne_finset_zero (s := {b}) (fun _ hx => ite_eq_right (by simpa using hx))
  have hm (t : ℝ) : (∑' x, jetPositionWeight κ t x * ‖k x‖) = 2 := by
    have haW : jetPositionWeight κ t a = 1 := by
      simp [a, jetPositionWeight, jetPositionDiameter, rgIntegerDisplacement]
    have h0W : jetPositionWeight κ t (0 : Fin 2 → ℤ × ℤ) = 1 := by
      simp [jetPositionWeight, jetPositionDiameter, rgIntegerDisplacement]
    have he (x : Fin 2 → ℤ × ℤ) : jetPositionWeight κ t x * ‖k x‖ =
        (if x = a then (1 : ℝ) else 0) + (if x = 0 then 1 else 0) := by
      by_cases hxa : x = a
      · subst x
        simp [k, ha, haW]
      · by_cases hx : x = 0
        · subst x
          simp [k, ha.symm, h0W]
        · simp [k, hxa, hx]
    simp_rw [he]
    rw [(hs (𝕜 := ℝ) a 1).tsum_add (hs (𝕜 := ℝ) 0 1)]
    norm_num [tsum_ite_eq]
  refine ⟨k, ?_, ?_, ?_⟩
  · simpa only [k] using (hs (𝕜 := ℂ) a 1).sub (hs (𝕜 := ℂ) 0 1)
  · unfold k
    rw [(hs (𝕜 := ℂ) a 1).tsum_sub (hs (𝕜 := ℂ) 0 1)]
    simp [tsum_ite_eq]
  · rw [hm s, hm (s / 2)]
    linarith

/-! ## Statement

The single-pair localization and remainder implement Lemma 5.30 [`lem:source-endpoints-localization`] on the absolutely summable position coefficients of a
black–white pair. The local term sits at the source and has the full
zero-momentum coefficient. The remainder has sum zero. Its first moment
can be measured relative to the source at either scale and gains the
ratio of scales under halving. The estimate concerns the uncontracted
step before its scalar field normalization.
-/

end TiltedIsing.Impl.RG
