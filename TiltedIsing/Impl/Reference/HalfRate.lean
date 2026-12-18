-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.Characteristic
public import TiltedIsing.Impl.Reference.Recursion
import Mathlib.Tactic

/-! # Half-rate on families of stabilized signed one-source recursions -/

public section

open Filter Finset Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The analytic, multiplier-normalized one-source recursion on a common disc. -/
@[expose] def ComplexHalfRateOn {ι : Type*} (q : ι → ℂ → ℕ → ℂ)
    (r C : ℝ) (rho : ι → ℂ → ℂ) : Prop :=
  ∀ i, AnalyticOnNhd ℂ (rho i) (ball 0 r) ∧
    (∀ g : ℝ, (g : ℂ) ∈ ball (0 : ℂ) r → (rho i g).im = 0) ∧
    (∀ j, AnalyticOnNhd ℂ (fun g => q i g j / rho i g ^ j) (ball 0 r)) ∧
    ∀ g ∈ ball (0 : ℂ) r,
      rootRadius ≤ ‖rho i g‖ ∧ ‖rho i g - 1‖ < 1 ∧ ‖rho i g - 1‖ ≤ C * ‖g‖ ∧
      ∃ b : ℂ, b ≠ 0 ∧ ‖b - 1‖ ≤ C * ‖g‖ ∧ ∃ e : ℕ → ℂ, ∀ j,
        q i g j = b * rho i g ^ j * (1 + e j) ∧
          ‖e j‖ ≤ C * ‖g‖ * decay (1 / 2) ^ j

/-- The signed lag recursion on the complex disc gives the holomorphic
multiplier and the half-rate, with radii chosen before the family index. -/
theorem complex_halfRate_of_signed_lags {ι : Type*}
    (q : ι → ℂ → ℕ → ℂ) (a : ι → ℕ → ℂ → ℂ) (K : ι → ℕ → ℕ → ℂ → ℂ)
    {d A : ℝ} (hd : 0 < d) (hA : 0 < A)
    (hholCarry : ∀ i j, DifferentiableOn ℂ (a i j) (ball 0 d))
    (hholLag : ∀ i j l, l ≤ j → DifferentiableOn ℂ (K i j l) (ball 0 d))
    (hcarry : ∀ i j g, g ∈ ball (0 : ℂ) d →
      ‖a i j g - 1‖ ≤ A * ‖g‖ ∧
      ‖a i (j + 1) g - a i j g‖ ≤ A * ‖g‖ * decay (1 / 2) ^ j)
    (hlag : ∀ i j l, l ≤ j → ∀ g ∈ ball (0 : ℂ) d,
      ‖K i j l g‖ ≤ A * ‖g‖ * decay (3 / 4) ^ l ∧
      ‖K i (j + 1) l g - K i j l g‖ ≤
        A * ‖g‖ * decay (1 / 8) ^ l * decay (1 / 2) ^ j)
    (hrealCarry : ∀ i j (g : ℝ), |g| < d → (a i j g).im = 0)
    (hrealLag : ∀ i j l, l ≤ j → ∀ g : ℝ, |g| < d → (K i j l g).im = 0)
    (hzero : ∀ i g, g ∈ ball (0 : ℂ) d → q i g 0 = 1)
    (hrec : ∀ i g, g ∈ ball (0 : ℂ) d → ∀ j, q i g (j + 1) = a i j g * q i g j +
      ∑ l ∈ range (j + 1), K i j l g * q i g (j - l)) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ d ∧ 0 < C ∧ ∃ rho : ι → ℂ → ℂ,
      ComplexHalfRateOn q r C rho := by
  classical
  have halim (i : ι) := analytic_limit_of_increments hd hA.le halfRate_pos.le halfRate_lt_one
    (hholCarry i) (fun j g hg => (hcarry i j g hg).2)
  choose alim ha hat using halim
  have hmlim (i : ι) := fixedLag_limits hd hA.le halfRate_pos.le halfRate_lt_one
    (decay_pos (3 / 4)).le (decay_pos (1 / 8)).le (hholLag i)
    (fun j l hj g hg => (hlag i j l hj g hg).1) (fun j l hj g hg => (hlag i j l hj g hg).2)
  choose m hm hmt using hmlim
  have hreal (i : ι) (g : ℝ) (hg : (g : ℂ) ∈ ball (0 : ℂ) d) :
      (alim i g).im = 0 ∧ ∀ l, (m i l g).im = 0 := by
    have hg' : |g| < d := by simpa [mem_ball_zero_iff] using hg
    refine ⟨im_eq_zero_of_tendsto (hat i g hg).1 (Eventually.of_forall fun j =>
      hrealCarry i j g hg'), fun l => im_eq_zero_of_tendsto (hmt i g hg l).1 ?_⟩
    filter_upwards [eventually_ge_atTop l] with j hj
    exact hrealLag i j l hj g hg'
  let rHalf := decay (1 / 2)
  let s := decay (11 / 16)
  let Croot := A * (1 + 1 / (1 - s))
  let L := ∑' l : ℕ, (l : ℝ) * s ^ l
  let dRoot := min d (min ((1 - rootRadius) / Croot) (rootRadius / (2 * A * (L + 1))))
  have hroot (i : ι) : 0 < dRoot ∧ ∃ ρ : ℂ → ℂ, AnalyticOnNhd ℂ ρ (ball 0 dRoot) ∧
      (∀ g ∈ ball (0 : ℂ) dRoot, rootRadius ≤ ‖ρ g‖ ∧
        ρ g = characteristic (alim i) (m i) g (ρ g) ∧ ‖ρ g - 1‖ ≤ Croot * ‖g‖) ∧
      ∀ g : ℝ, (g : ℂ) ∈ ball (0 : ℂ) dRoot → (ρ g).im = 0 := by
    apply characteristic_root hd hA (ha i) (hm i) _ (hreal i)
    intro g hg
    exact ⟨le_of_tendsto (((hat i g hg).1.sub_const (1 : ℂ)).norm)
      (Eventually.of_forall fun j => (hcarry i j g hg).1), fun l => (hmt i g hg l).2.1⟩
  -- The scalar radii depend on the common constants even for an empty family.
  have hdRoot : 0 < dRoot := by
    have ht := characteristic_root (a := fun _ => 1) (m := fun _ _ => 0)
      hd hA analyticOnNhd_const (fun _ => analyticOnNhd_const)
      (fun g _ => by
        simp only [sub_self, norm_zero]
        exact ⟨by positivity, fun l => by positivity [decay_pos (3 / 4)]⟩) (by simp)
    exact ht.1
  choose ρ hρ hρeq hρreal using fun i => (hroot i).2
  let E := A / (1 - rHalf) + A / ((1 - rHalf) * (1 - rootRadius))
  let D := E / rootRadius
  let B := 2 * D / (1 - rHalf)
  let M := D / (1 - rHalf) + (A / rootRadius) /
    ((1 - rHalf) * (1 - (decay (3 / 4) / rootRadius) / rHalf))
  let U := M + B + Croot + 1
  let r := min dRoot (1 / (2 * U))
  have hhalf : 0 < 1 - rHalf := sub_pos.mpr halfRate_lt_one
  have hmem : 0 < 1 - (decay (3 / 4) / rootRadius) / rHalf :=
    sub_pos.mpr ((div_lt_one halfRate_pos).mpr memory_div_rootRadius_lt_halfRate)
  have hR : 0 < rootRadius := rootRadius_pos
  have hE : 0 < E := by dsimp [E]; positivity [sub_pos.mpr rootRadius_lt_one]
  have hD : 0 < D := div_pos hE hR
  have hB : 0 < B := by dsimp [B]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hCroot : 0 < Croot := by
    dsimp [Croot]
    positivity [sub_pos.mpr (decay_lt_one (by norm_num : (0 : ℝ) < 11 / 16))]
  have hU : 0 < U := by dsimp [U]; positivity
  have hr : 0 < r := lt_min hdRoot (by positivity)
  have hrd : r ≤ d := (min_le_left ..).trans (min_le_left ..)
  have hC : 0 < max Croot (2 * B) := hCroot.trans_le (le_max_left ..)
  have hsubRoot : ball (0 : ℂ) r ⊆ ball 0 dRoot := ball_subset_ball (min_le_left ..)
  have hsub : ball (0 : ℂ) r ⊆ ball 0 d := ball_subset_ball hrd
  have hq (i : ι) (j : ℕ) : DifferentiableOn ℂ (fun g => q i g j) (ball 0 d) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero =>
        exact (differentiableOn_const (c := (1 : ℂ))).congr (fun g hg => hzero i g hg)
      | succ j =>
        refine ((hholCarry i j).mul (ih j (Nat.lt_succ_self j)) |>.add ?_).congr
          (fun g hg => hrec i g hg j)
        refine DifferentiableOn.fun_sum (fun l hl => ?_)
        exact (hholLag i j l (Nat.lt_succ_iff.mp (mem_range.mp hl))).mul
          (ih (j - l) ((Nat.sub_le ..).trans_lt (Nat.lt_succ_self j)))
  refine ⟨r, max Croot (2 * B), hr, hrd, hC, ρ, fun i => ⟨(hρ i).mono hsubRoot,
    fun g hg => hρreal i g (hsubRoot hg), ?_, ?_⟩⟩
  · intro j
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    exact ((hq i j).mono hsub).div (((hρ i).mono hsubRoot).differentiableOn.pow j)
      (fun g hg => pow_ne_zero j (norm_pos_iff.mp (hR.trans_le (hρeq i g (hsubRoot hg)).1)))
  · intro g hg
    have hgRoot := hsubRoot hg
    have hgC := hsub hg
    have hUbound : ‖g‖ * U ≤ 1 / 2 := by
      have hgU := (mem_ball_zero_iff.mp hg).le.trans (min_le_right dRoot (1 / (2 * U)))
      have h := (le_div_iff₀ (show 0 < 2 * U by positivity)).mp hgU
      linarith only [show ‖g‖ * (2 * U) = 2 * (‖g‖ * U) by ring, h]
    have hsmall : ‖g‖ * M ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (by dsimp [U]; linarith) (norm_nonneg _)).trans hUbound
    have hbsmall : B * ‖g‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (by dsimp [U]; linarith) (norm_nonneg _)).trans
        (mul_comm U ‖g‖ ▸ hUbound)
    have hrsmall : Croot * ‖g‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (by dsimp [U]; linarith) (norm_nonneg _)).trans
        (mul_comm U ‖g‖ ▸ hUbound)
    have herror (j : ℕ) :
        ‖a i j g + (∑ l ∈ range (j + 1), K i j l g * ((ρ i g)⁻¹) ^ l) - ρ i g‖ ≤
          E * ‖g‖ * rHalf ^ j := by
      nth_rw 2 [(hρeq i g hgRoot).2.1]
      rw [characteristic, add_sub_add_comm]
      have he := characteristic_error_le j hA.le (norm_nonneg g) (hρeq i g hgRoot).1
        (fun l => by simpa using (hmt i g hgC l).2.1)
        (fun l hl => by simpa using (hmt i g hgC l).2.2 j hl)
      have hc : ‖a i j g - alim i g‖ ≤ A * ‖g‖ * rHalf ^ j / (1 - rHalf) := by
        simpa only [rHalf] using (hat i g hgC).2 j
      exact (norm_add_le _ _).trans ((add_le_add hc he).trans_eq (by dsimp [E, rHalf]; ring))
    obtain ⟨b, hb, hbc, e, he⟩ := density_halfRate_of_characteristic_error
      (hρeq i g hgRoot).1 hA.le hE.le (norm_nonneg g) (hzero i g hgC) (hrec i g hgC)
      (fun j l hl => by simpa using (hlag i j l hl g hgC).1) herror hsmall
      (by convert hbsmall using 1 <;> dsimp [B, D, rHalf] <;> ring)
    refine ⟨(hρeq i g hgRoot).1,
      ((hρeq i g hgRoot).2.2.trans hrsmall).trans_lt (by norm_num),
      (hρeq i g hgRoot).2.2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)),
      b, hb, hbc.trans ?_, e, fun j => ⟨(he j).1, ?_⟩⟩
    · calc
        _ = B * ‖g‖ := by dsimp [B, D, rHalf]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right (show B ≤ 2 * B by linarith) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
    · calc
        _ ≤ _ := (he j).2
        _ = (2 * B) * ‖g‖ * rHalf ^ j := by dsimp [B, D, rHalf]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
          (pow_nonneg halfRate_pos.le _)

private noncomputable def densityFromLags {ι : Type*}
    (a : ι → ℕ → ℂ → ℂ) (K : ι → ℕ → ℕ → ℂ → ℂ) (i : ι) (g : ℂ) : ℕ → ℂ
  | 0 => 1
  | j + 1 => a i j g * densityFromLags a K i g j +
    ∑ l ∈ range (j + 1), K i j l g * densityFromLags a K i g (j - l)

/-- The existing real interface follows by restricting the complex recursion.
For the real-only input, build the complex sequence from the given lag rows
and identify it with the supplied real sequence by induction. -/
theorem halfRate_of_signed_lags {ι : Type*}
    (q : ι → ℝ → ℕ → ℂ) (a : ι → ℕ → ℂ → ℂ) (K : ι → ℕ → ℕ → ℂ → ℂ)
    {d A : ℝ} (hd : 0 < d) (hA : 0 < A)
    (hholCarry : ∀ i j, DifferentiableOn ℂ (a i j) (ball 0 d))
    (hholLag : ∀ i j l, l ≤ j → DifferentiableOn ℂ (K i j l) (ball 0 d))
    (hcarry : ∀ i j g, g ∈ ball (0 : ℂ) d →
      ‖a i j g - 1‖ ≤ A * ‖g‖ ∧
      ‖a i (j + 1) g - a i j g‖ ≤ A * ‖g‖ * decay (1 / 2) ^ j)
    (hlag : ∀ i j l, l ≤ j → ∀ g ∈ ball (0 : ℂ) d,
      ‖K i j l g‖ ≤ A * ‖g‖ * decay (3 / 4) ^ l ∧
      ‖K i (j + 1) l g - K i j l g‖ ≤
        A * ‖g‖ * decay (1 / 8) ^ l * decay (1 / 2) ^ j)
    (hrealCarry : ∀ i j (g : ℝ), |g| < d → (a i j g).im = 0)
    (hrealLag : ∀ i j l, l ≤ j → ∀ g : ℝ, |g| < d → (K i j l g).im = 0)
    (hzero : ∀ i g, |g| < d → q i g 0 = 1)
    (hrec : ∀ i g, |g| < d → ∀ j, q i g (j + 1) = a i j g * q i g j +
      ∑ l ∈ range (j + 1), K i j l g * q i g (j - l)) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ d ∧ 0 < C ∧ ∃ rho : ι → ℝ → ℝ,
      ∀ i, AnalyticOnNhd ℝ (rho i) (Ioo (-r) r) ∧
      ∀ g, |g| < r → |rho i g - 1| < 1 ∧ |rho i g - 1| ≤ C * |g| ∧
        ∃ b : ℂ, b ≠ 0 ∧ ‖b - 1‖ ≤ C * |g| ∧ ∃ e : ℕ → ℂ, ∀ j,
          q i g j = b * (rho i g : ℂ) ^ j * (1 + e j) ∧
            ‖e j‖ ≤ C * |g| * decay (1 / 2) ^ j := by
  have hQ (i : ι) (g : ℝ) (hg : |g| < d) (j : ℕ) : densityFromLags a K i g j = q i g j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => simpa only [densityFromLags] using (hzero i g hg).symm
      | succ j =>
        rw [densityFromLags, hrec i g hg j, ih j (Nat.lt_succ_self j)]
        congr 1
        exact sum_congr rfl fun l _ => by
          rw [ih (j - l) ((Nat.sub_le ..).trans_lt (Nat.lt_succ_self j))]
  obtain ⟨r, C, hr, hrd, hC, rho, hρ⟩ :=
    complex_halfRate_of_signed_lags (densityFromLags a K) a K hd hA hholCarry hholLag hcarry hlag hrealCarry
      hrealLag (fun _ _ _ => by rw [densityFromLags]) (fun _ _ _ _ => by rw [densityFromLags])
  refine ⟨r, C, hr, hrd, hC, fun i g => (rho i g).re, fun i => ⟨?_, ?_⟩⟩
  · intro g hg
    exact ((hρ i).1 _ (by simpa [mem_ball_zero_iff] using (abs_lt.mpr hg))).re_ofReal
  · intro g hg
    have hgC : (g : ℂ) ∈ ball (0 : ℂ) r := by simpa [mem_ball_zero_iff] using hg
    have hcast : ((rho i g).re : ℂ) = rho i g :=
      Complex.ext (by simp) (by simp [(hρ i).2.1 g hgC])
    obtain ⟨_, hnear, hclose, b, hb, hbc, e, he⟩ := (hρ i).2.2.2 g hgC
    have hnorm : |(rho i g).re - 1| = ‖rho i g - 1‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_one, hcast]
    refine ⟨hnorm ▸ hnear, hnorm ▸ ?_, b, hb, ?_, e, fun j => ⟨?_, ?_⟩⟩
    · simpa using hclose
    · simpa using hbc
    · rw [hcast, ← hQ i g (hg.trans_le hrd) j]
      exact (he j).1
    · simpa using (he j).2

end TiltedIsing.Impl.Reference.Packet7R1
