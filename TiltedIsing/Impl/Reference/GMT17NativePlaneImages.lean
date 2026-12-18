-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneLine
public import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import Mathlib.Tactic

/-! # Antiperiodic images of the native shell

The equal-mesh Fourier sum of (6.43) is the signed image series of its
central lift. The finite square has even side, so centering the grid
does not change the half-period character in either direction. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG
open GMT20Parameters

private def centeredMode (n : ℕ) : Site n ↪ Position where
  toFun k := ((k.1.val : ℤ) - (n + 2 : ℤ), (k.2.val : ℤ) - (n + 2 : ℤ))
  inj' := by
    intro a b h
    apply Prod.ext <;> apply ZMod.val_injective
    · have h' := congrArg Prod.fst h
      dsimp at h'
      omega
    · have h' := congrArg Prod.snd h
      dsimp at h'
      omega

private theorem mem_centeredMode_range (n : ℕ) (k : Position) :
    k ∈ (Finset.univ : Finset (Site n)).map (centeredMode n) ↔
      -(n + 2 : ℤ) ≤ k.1 ∧ k.1 < n + 2 ∧
      -(n + 2 : ℤ) ≤ k.2 ∧ k.2 < n + 2 := by
  have hval (a : ZMod (side n)) :
      -(n + 2 : ℤ) ≤ (a.val : ℤ) - (n + 2 : ℤ) ∧
        (a.val : ℤ) - (n + 2 : ℤ) < n + 2 := by
    have h : a.val < 2 * (n + 2) := ZMod.val_lt a
    omega
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨(hval a.1).1, (hval a.1).2, (hval a.2).1, (hval a.2).2⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    let i := (k.1 + (n + 2 : ℤ)).toNat
    let l := (k.2 + (n + 2 : ℤ)).toNat
    have hi : i < side n := by dsimp [i, side]; omega
    have hl : l < side n := by dsimp [l, side]; omega
    refine ⟨((i : ZMod (side n)), (l : ZMod (side n))), ?_⟩
    apply Prod.ext
    · change ((((i : ZMod (side n)).val : ℕ) : ℤ) - (n + 2 : ℤ)) = k.1
      rw [ZMod.val_natCast_of_lt hi]
      dsimp [i]
      omega
    · change ((((l : ZMod (side n)).val : ℕ) : ℤ) - (n + 2 : ℤ)) = k.2
      rw [ZMod.val_natCast_of_lt hl]
      dsimp [l]
      omega

private theorem side_real_pos (n : ℕ) : (0 : ℝ) < side n := by
  exact_mod_cast NeZero.pos (side n)

private theorem adaptedMode_centered (n : ℕ) (k : Site n) :
    adaptedMode (side n) (centeredMode n k) = finiteModeMomentum k := by
  have hs : (side n : ℝ) = 2 * (n + 2) := by unfold side; push_cast; ring
  have hn := (side_real_pos n).ne'
  have he : 2 * Real.pi / (side n : ℝ) * (n + 2) = Real.pi := by
    rw [div_mul_eq_mul_div, div_eq_iff hn, hs]
    ring
  unfold adaptedMode finiteModeMomentum
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [show (centeredMode n k).1 = (k.1.val : ℤ) - (n + 2 : ℤ) from rfl]
    push_cast
    linear_combination -he
  · dsimp only
    rw [show (centeredMode n k).2 = (k.2.val : ℤ) - (n + 2 : ℤ) from rfl]
    push_cast
    linear_combination -he

private theorem finite_axis_bound (n : ℕ) (a : ZMod (side n)) :
    |2 * Real.pi / side n * (a.val + 1 / 2 : ℝ) - Real.pi| ≤ Real.pi := by
  have hL := side_real_pos n
  have hm : 0 < 2 * Real.pi / (side n : ℝ) := by positivity
  have hv : (a.val : ℝ) + 1 / 2 ≤ side n := by
    have : (a.val : ℝ) + 1 ≤ side n := by exact_mod_cast ZMod.val_lt a
    linarith
  have he := div_mul_cancel₀ (2 * Real.pi) hL.ne'
  apply abs_le.mpr
  exact ⟨by linarith [mul_nonneg hm.le (by positivity : 0 ≤ (a.val : ℝ) + 1 / 2)],
    by linarith [mul_le_mul_of_nonneg_left hv hm.le]⟩

/-- The momentum grid of (2.16) samples the central shell lift on the Brillouin cell. -/
theorem covarianceMultiplier_finiteMode_eq_lift (n j : ℕ) (z : ℂ) (γ : Fin 4) (k : Site n) :
    covarianceMultiplier j z γ (finiteModeMomentum k) =
      covarianceLift j z γ (finiteModeMomentum k) :=
  covarianceMultiplier_eq_lift j z γ (finite_axis_bound n k.1) (finite_axis_bound n k.2)

private theorem adaptedMode_outside_centered (n : ℕ) {k : Position}
    (hk : k ∉ (Finset.univ : Finset (Site n)).map (centeredMode n)) :
    Real.pi ≤ |(adaptedMode (side n) k).1| ∨
      Real.pi ≤ |(adaptedMode (side n) k).2| := by
  have hL := side_real_pos n
  have hm : 0 < 2 * Real.pi / (side n : ℝ) := by positivity
  have hhalf : 2 * Real.pi / (side n : ℝ) * (n + 2) = Real.pi := by
    rw [div_mul_eq_mul_div, div_eq_iff hL.ne', side]
    push_cast
    ring
  have haxis (a : ℤ) (ha : |2 * Real.pi / (side n : ℝ) * (a + 1 / 2 : ℝ)| < Real.pi) :
      -(n + 2 : ℤ) ≤ a ∧ a < n + 2 := by
    have habs := (abs_lt.mp ha)
    have hlo' := (mul_lt_mul_iff_of_pos_left hm).mp
      (show (2 * Real.pi / (side n : ℝ)) * (-(n + 2)) <
          (2 * Real.pi / (side n : ℝ)) * ((a : ℝ) + 1 / 2) from by
        rw [mul_neg, hhalf]; exact habs.1)
    have hhi' := (mul_lt_mul_iff_of_pos_left hm).mp
      (show (2 * Real.pi / (side n : ℝ)) * ((a : ℝ) + 1 / 2) <
          (2 * Real.pi / (side n : ℝ)) * (n + 2) from by
        rw [hhalf]; exact habs.2)
    have hlo : (-(n + 2 : ℤ) : ℝ) < (a + 1 : ℤ) := by push_cast; linarith [hlo']
    have hhi : (a : ℝ) < (n + 2 : ℤ) := by push_cast; linarith [hhi']
    have hl : -(n + 2 : ℤ) < a + 1 := by exact_mod_cast hlo
    exact ⟨by omega, by exact_mod_cast hhi⟩
  by_contra! h
  exact hk ((mem_centeredMode_range n k).mpr
    ⟨(haxis k.1 h.1).1, (haxis k.1 h.1).2, (haxis k.2 h.2).1, (haxis k.2 h.2).2⟩)

private theorem covarianceLift_zero_of_planeNorm (j : ℕ) (z : ℂ) (γ : Fin 4)
    (p : ℝ × ℝ) (hp : 2 * Real.pi ≤ planeNorm p) :
    covarianceLift j z γ p = 0 := by
  apply covarianceLift_zero_of_axis
  by_contra! h
  have h₁ := (sq_lt_sq₀ (abs_nonneg p.1) (by positivity : 0 ≤ 2 * Real.pi / 3)).mpr h.1
  have h₂ := (sq_lt_sq₀ (abs_nonneg p.2) (by positivity : 0 ≤ 2 * Real.pi / 3)).mpr h.2
  rw [sq_abs] at h₁ h₂
  have hh := (sq_le_sq₀ (by positivity : 0 ≤ 2 * Real.pi) (planeNorm_nonneg p)).mpr hp
  unfold planeNorm at hh
  rw [Real.sq_sqrt (by positivity)] at hh
  nlinarith [sq_pos_of_pos Real.pi_pos]

/-- The real coordinates used for the position argument of the Fourier integral. -/
@[expose] def realPosition (x : Position) : ℝ × ℝ := (x.1, x.2)

private theorem character_neg (p : ℝ × ℝ) (x : Position) :
    positionCharacter (-p) x = Complex.exp (Complex.I * (momentumPairing p (-realPosition x) : ℂ)) := by
  unfold positionCharacter momentumPairing realPosition
  congr 1
  simp only [Prod.fst_neg, Prod.snd_neg, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_neg]
  ring

/-- The negative Fourier character of (6.43) is the positive-character
interpolation at the negated separation. -/
theorem planeCovariance_eq_interpolation (j : ℕ) (z : ℂ) (a b : Leg)
    (hab : a.2 = b.2) :
    planeCovariance j z a b =
      shellInverseFourierInterpolation (covarianceLift j z a.2) (-realPosition (a.1 - b.1)) := by
  rw [planeCovariance, ite_eq_left hab, shellInverseFourierInterpolation]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with p
  rw [character_neg, mul_comm]

private theorem finiteCovariance_eq_modeSum (n j : ℕ) (z : ℂ) (a b : Leg)
    (hab : a.2 = b.2) :
    finiteCovariance n j z a b = ((((side n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
      ∑ k ∈ irModes (2 * Real.pi) (side n), covarianceLift j z a.2 (adaptedMode (side n) k) *
        Complex.exp (Complex.I * (momentumPairing (adaptedMode (side n) k)
          (-realPosition (a.1 - b.1)) : ℂ)) := by
  let F (k : Position) := covarianceLift j z a.2 (adaptedMode (side n) k) *
    Complex.exp (Complex.I * (momentumPairing (adaptedMode (side n) k)
      (-realPosition (a.1 - b.1)) : ℂ))
  have ha (k : Position) (hk : k ∉ (Finset.univ : Finset (Site n)).map (centeredMode n)) :
      F k = 0 := by
    have hπ : 2 * Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
    dsimp [F]
    rw [covarianceLift_zero_of_axis j z a.2
      ((adaptedMode_outside_centered n hk).imp (hπ.trans ·) (hπ.trans ·)), zero_mul]
  have hb (k : Position) (hk : k ∉ irModes (2 * Real.pi) (side n)) : F k = 0 := by
    dsimp [F]
    rw [covarianceLift_zero_of_planeNorm j z a.2 _
      (le_planeNorm_of_not_mem_irModes (by positivity) (side_real_pos n) hk), zero_mul]
  have hsum : ∑ k : Site n, F (centeredMode n k) =
      ∑ k ∈ irModes (2 * Real.pi) (side n), F k := by
    rw [← Finset.sum_map]
    calc
      _ = (∑' k : Position, F k) := (tsum_eq_sum ha).symm
      _ = _ := tsum_eq_sum hb
  rw [finiteCovariance, ite_eq_left hab, ← hsum]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  dsimp [F]
  rw [adaptedMode_centered, covarianceMultiplier_finiteMode_eq_lift, character_neg, mul_comm]

/-- Exact antiperiodic periodization of the mass-zero shell (6.43).
The negative Fourier character translates the first argument by the
positive image displacement. -/
theorem finiteCovariance_eq_planeImages (n j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (a b : Leg) :
    finiteCovariance n j z a b =
      ∑' k : Position, imageSign k *
        planeCovariance j z (a.1 + (side n : ℤ) • k, a.2) b := by
  by_cases hab : a.2 = b.2
  · rw [finiteCovariance_eq_modeSum n j z a b hab,
      irModeSum_eq_image (by positivity) _ (covarianceLift_contDiff j hz a.2)
        (covarianceLift_zero_of_planeNorm j z a.2) (side_real_pos n)]
    apply tsum_congr
    intro k
    rw [planeCovariance_eq_interpolation j z (a.1 + (side n : ℤ) • k, a.2) b hab]
    congr 2
    apply Prod.ext <;>
      simp [realPosition] <;> ring
  · simp [finiteCovariance, planeCovariance, hab]

end TiltedIsing.Impl.Reference.GMT17Native
