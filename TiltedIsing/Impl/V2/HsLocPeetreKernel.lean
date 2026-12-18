/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Modifications copyright (c) 2026 Benoît Laslier and Eyal Lubetzky.
Authors: The Tau Ceti contributors
Released under Apache 2.0 license as described in the file LICENSE of the source repository.
Ported from https://github.com/amelieloher/hoermander-rothschild-stein @ f589d78,
Hormander/B/WeightEstimates.lean (Apache-2.0).
Ported from https://github.com/TauCetiProject/TauCeti @ b31dc62b,
TauCeti/Analysis/Fourier/Decay.lean and TauCeti/Analysis/Distribution/SchwartzSpace/ZLattice.lean
(Apache-2.0).
Adapted to the pinned Mathlib and modified for this formalization.
-/
module

public import TiltedIsing.Frozen.V2.Defs.ModeWeight
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import TiltedIsing.Impl.Height.HeightTestSummable
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

open MeasureTheory FourierTransform
open scoped SchwartzMap BigOperators

namespace TiltedIsing.V2

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

@[expose] public noncomputable section

/-- The Euclidean Fourier frequency of an integer mode in the period box of window `j`. -/
def hsLocWindowFrequency (j : ℕ) (m : ℤ × ℤ) : Plane :=
  WithLp.toLp 2 ![(m.1 : ℝ) / (4 * ((j : ℝ) + 2)), (m.2 : ℝ) / (4 * ((j : ℝ) + 2))]

/-- The common integrable majorant for the sampling and synthesis kernels. -/
def hsLocKernelEnvelope (t : Plane) : ℝ := ((1 + ‖t‖) ^ 4)⁻¹

/-- The bracket ratio estimate from `Hormander.B.peetreWeight`, before taking powers. -/
private theorem bracketSq_le_mul (x y : Plane) :
    1 + ‖x‖ ^ 2 ≤ 2 * (1 + ‖x - y‖) ^ 2 * (1 + ‖y‖ ^ 2) := by
  have hn : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have hsq := pow_le_pow_left₀ (norm_nonneg x) hn 2
  nlinarith [sq_nonneg (‖x - y‖ - ‖y‖), norm_nonneg (x - y),
    mul_nonneg (norm_nonneg (x - y)) (sq_nonneg ‖y‖),
    mul_nonneg (sq_nonneg ‖x - y‖) (sq_nonneg ‖y‖)]

/-- The Schwartz estimate in `TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le`. -/
private theorem windowFourier_decay (θ : 𝓢(Plane, ℂ)) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : Plane, (1 + ‖t‖) ^ k * ‖(𝓕 θ) t‖ ≤ D := by
  let g : 𝓢(Plane, ℂ) := 𝓕 θ
  let D : ℝ := 2 ^ k * (Finset.Iic (k, 0)).sup
    (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) g
  refine ⟨max 1 D, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun t ↦ ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
    (m := (k, 0)) le_rfl le_rfl g t
  exact (show _ ≤ D by simpa only [norm_iteratedFDeriv_zero, g, SchwartzMap.fourier_coe]
    using h).trans (le_max_right ..)

private theorem windowFrequency_apply (j : ℕ) (m : ℤ × ℤ) :
    hsLocWindowFrequency j m 0 = (m.1 : ℝ) / (4 * ((j : ℝ) + 2)) ∧
    hsLocWindowFrequency j m 1 = (m.2 : ℝ) / (4 * ((j : ℝ) + 2)) := by
  simp [hsLocWindowFrequency]

/-- A single envelope controls the Fourier kernels for sampling and synthesis. -/
theorem hsLocWindow_kernels_le :
    ∀ (s : ℝ), 0 < s → ∀ (j : ℕ) (θ : 𝓢(Plane, ℂ)),
      ∃ C : ℝ, 0 < C ∧ ∀ (p : Plane) (m : ℤ × ℤ),
        (modeWeight s m * (1 + ‖p‖ ^ 2) ^ (s / 2) * ‖(𝓕 θ) (hsLocWindowFrequency j m - p)‖ ≤
          C * hsLocKernelEnvelope (p - hsLocWindowFrequency j m)) ∧
        ((1 + ‖p‖ ^ 2) ^ (-s / 2) * (modeWeight s m)⁻¹ * ‖(𝓕 θ) (p - hsLocWindowFrequency j m)‖ ≤
          C * hsLocKernelEnvelope (p - hsLocWindowFrequency j m)) := by
  intro s hs j θ
  obtain ⟨k, hk⟩ := exists_nat_ge (s + 4)
  obtain ⟨D, hD, hd⟩ := windowFourier_decay θ k
  let L : ℝ := 4 * ((j : ℝ) + 2)
  have hL : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) j]
  let A : ℝ := (2 * L ^ 2) ^ (s / 2)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A * D, mul_pos hA hD, fun p m ↦ ?_⟩
  let q := hsLocWindowFrequency j m
  let M : ℝ := 1 + (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2
  let P : ℝ := 1 + ‖p‖ ^ 2
  have hm : 0 < M := by dsimp [M]; positivity
  have hp : 0 < P := by dsimp [P]; positivity
  have hq : ‖q‖ ^ 2 * L ^ 2 = (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      (windowFrequency_apply j m).1, (windowFrequency_apply j m).2]
    change (((m.1 : ℝ) / L) ^ 2 + ((m.2 : ℝ) / L) ^ 2) * L ^ 2 = _
    field_simp [show L ≠ 0 by linarith]
  have hLsq : 1 ≤ L ^ 2 := by nlinarith
  have hlow : 1 + ‖q‖ ^ 2 ≤ M := by
    dsimp [M]
    nlinarith [mul_nonneg (sq_nonneg ‖q‖) (sub_nonneg.mpr hLsq)]
  have hhigh : M ≤ L ^ 2 * (1 + ‖q‖ ^ 2) := by dsimp [M]; linarith
  let R : ℝ := 1 + ‖p - q‖
  have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hr (X Y : ℝ) (hx : 0 < X) (hy : 0 < Y)
      (hXY : X ≤ 2 * L ^ 2 * R ^ 2 * Y) :
      Y ^ (-s / 2) * X ^ (s / 2) ≤ A * R ^ s := by
    have hpow : (R ^ (2 : ℕ)) ^ (s / 2) = R ^ s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]
      congr 1
      push_cast
      ring
    rw [show -s / 2 = -(s / 2) by ring, Real.rpow_neg hy.le, mul_comm, ← div_eq_mul_inv,
      ← Real.div_rpow hx.le hy.le, ← hpow]
    dsimp only [A]
    rw [← Real.mul_rpow (by positivity) (sq_nonneg R)]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hy).2 hXY) (by positivity)
  have hpq : P ≤ 2 * L ^ 2 * R ^ 2 * M := by
    calc
      P ≤ 2 * R ^ 2 * (1 + ‖q‖ ^ 2) := bracketSq_le_mul p q
      _ ≤ 2 * R ^ 2 * (L ^ 2 * M) := by
        gcongr
        exact hlow.trans (le_mul_of_one_le_left hm.le hLsq)
      _ = _ := by ring
  have hqp : M ≤ 2 * L ^ 2 * R ^ 2 * P := by
    have h := bracketSq_le_mul q p
    rw [norm_sub_rev q p] at h
    calc
      M ≤ L ^ 2 * (1 + ‖q‖ ^ 2) := hhigh
      _ ≤ L ^ 2 * (2 * R ^ 2 * P) := mul_le_mul_of_nonneg_left h (sq_nonneg L)
      _ = _ := by ring
  have hdec (t : Plane) (ht : ‖t‖ = ‖p - q‖) :
      (A * R ^ s) * ‖(𝓕 θ) t‖ ≤ A * D * hsLocKernelEnvelope (p - q) := by
    have h := hd t
    rw [ht] at h
    have hk' : R ^ (s + 4) ≤ R ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hR hk
    rw [Real.rpow_add (by positivity : 0 < R), Real.rpow_natCast,
      show R ^ (4 : ℝ) = R ^ (4 : ℕ) by norm_cast] at hk'
    have hh : R ^ (4 : ℕ) * (R ^ s * ‖(𝓕 θ) t‖) ≤ D := by
      calc
        _ = (R ^ s * R ^ (4 : ℕ)) * ‖(𝓕 θ) t‖ := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hk' (norm_nonneg _)).trans h
    change _ ≤ A * D * (R ^ (4 : ℕ))⁻¹
    have hbound : R ^ s * ‖(𝓕 θ) t‖ ≤ D * (R ^ (4 : ℕ))⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ (pow_pos hRpos _)).2 (by rwa [mul_comm])
    calc
      _ = A * (R ^ s * ‖(𝓕 θ) t‖) := mul_assoc ..
      _ ≤ A * (D * (R ^ (4 : ℕ))⁻¹) := mul_le_mul_of_nonneg_left hbound hA.le
      _ = _ := (mul_assoc ..).symm
  change (M ^ (-s / 2) * P ^ (s / 2) * ‖(𝓕 θ) (q - p)‖ ≤ _) ∧
    (P ^ (-s / 2) * (M ^ (-s / 2))⁻¹ * ‖(𝓕 θ) (p - q)‖ ≤ _)
  have hinv : (M ^ (-s / 2))⁻¹ = M ^ (s / 2) := by
    rw [show -s / 2 = -(s / 2) by ring, Real.rpow_neg hm.le, inv_inv]
  rw [hinv]
  exact ⟨(mul_le_mul_of_nonneg_right (hr P M hp hm hpq) (norm_nonneg _)).trans
      (hdec (q - p) (norm_sub_rev q p)),
    (mul_le_mul_of_nonneg_right (hr M P hm hp hqp) (norm_nonneg _)).trans (hdec _ rfl)⟩

/-- The envelope is integrable with the same integral at every translate. -/
theorem hsLocKernelEnvelope_integral_sub :
    ∀ q : Plane, Integrable (fun p ↦ hsLocKernelEnvelope (p - q)) ∧
      (∫ p, hsLocKernelEnvelope (p - q)) = ∫ p, hsLocKernelEnvelope p := by
  intro q
  have hi := integrable_one_add_norm (E := Plane) (μ := volume) (r := 4) (by norm_num)
  have h : Integrable hsLocKernelEnvelope := by
    convert hi using 1
    funext x
    rw [hsLocKernelEnvelope, Real.rpow_neg (by positivity),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact ⟨h.comp_sub_right q, integral_sub_right_eq_self _ q⟩

/-- The lattice translates of the envelope have uniformly bounded finite row sums, by a
bounded-shift comparison as in `ZLattice.exists_summable_forall_norm_poisson_left_le`. -/
theorem hsLocKernelEnvelope_sum_le :
    ∀ j : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ (p : Plane) (T : Finset (ℤ × ℤ)),
      ∑ m ∈ T, hsLocKernelEnvelope (p - hsLocWindowFrequency j m) ≤ B := by
  classical
  intro j
  let L : ℝ := 4 * ((j : ℝ) + 2)
  have hL : 0 < L := by dsimp [L]; positivity
  let b (n : ℤ) : ℝ := ((1 + |(n : ℝ)|) ^ 2)⁻¹
  let g (n : ℤ × ℤ) : ℝ := (L + 2) ^ 4 * (b n.1 * b n.2)
  have hg (n) : 0 ≤ g n := by dsimp [g, b]; positivity
  have hgs : Summable g :=
    (Summable.mul_of_nonneg TiltedIsing.Impl.Height.summable_inv_one_add_abs_sq
      TiltedIsing.Impl.Height.summable_inv_one_add_abs_sq
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left _
  refine ⟨max 1 (∑' n, g n), lt_of_lt_of_le zero_lt_one (le_max_left ..), fun p T ↦ ?_⟩
  let e : (ℤ × ℤ) ↪ (ℤ × ℤ) :=
    ⟨fun m ↦ (m.1 - ⌊L * p 0⌋, m.2 - ⌊L * p 1⌋), fun m n h ↦
      Prod.ext (sub_left_inj.mp (congrArg Prod.fst h)) (sub_left_inj.mp (congrArg Prod.snd h))⟩
  have hcomp (x : ℝ) (m : ℤ) (r : ℝ) (hr : |x - (m : ℝ) / L| ≤ r) :
      1 + |((m - ⌊L * x⌋ : ℤ) : ℝ)| ≤ (L + 2) * (1 + r) := by
    have hr₀ := (abs_nonneg _).trans hr
    have hf : |L * x - (⌊L * x⌋ : ℤ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one (L * x)]
    rw [Int.cast_sub, show (m : ℝ) - (⌊L * x⌋ : ℤ) =
      -(L * (x - (m : ℝ) / L)) + (L * x - (⌊L * x⌋ : ℤ)) by
        field_simp [hL.ne']; ring]
    calc
      _ ≤ 1 + (L * |x - (m : ℝ) / L| + 1) := by
        gcongr
        exact (abs_add_le ..).trans (by rw [abs_neg, abs_mul, abs_of_pos hL]; gcongr)
      _ ≤ (L + 2) * (1 + r) := by nlinarith [mul_le_mul_of_nonneg_left hr hL.le]
  calc
    _ ≤ ∑ m ∈ T, g (e m) := by
      apply Finset.sum_le_sum
      intro m _
      let z := p - hsLocWindowFrequency j m
      have h0 := PiLp.norm_apply_le z (0 : Fin 2)
      have h1 := PiLp.norm_apply_le z (1 : Fin 2)
      change ‖p 0 - hsLocWindowFrequency j m 0‖ ≤ ‖z‖ at h0
      change ‖p 1 - hsLocWindowFrequency j m 1‖ ≤ ‖z‖ at h1
      rw [(windowFrequency_apply j m).1, Real.norm_eq_abs] at h0
      rw [(windowFrequency_apply j m).2, Real.norm_eq_abs] at h1
      have hb0 := hcomp (p 0) m.1 ‖z‖ h0
      have hb1 := hcomp (p 1) m.2 ‖z‖ h1
      change ((1 + ‖z‖) ^ 4)⁻¹ ≤ (L + 2) ^ 4 *
        (((1 + |((e m).1 : ℝ)|) ^ 2)⁻¹ * ((1 + |((e m).2 : ℝ)|) ^ 2)⁻¹)
      rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
        inv_mul_eq_div, div_le_iff₀ (by positivity)]
      calc
        _ ≤ ((L + 2) * (1 + ‖z‖)) ^ 2 * ((L + 2) * (1 + ‖z‖)) ^ 2 := by
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) hb0 2)
            (pow_le_pow_left₀ (by positivity) hb1 2) (by positivity) (by positivity)
        _ = _ := by ring
    _ = ∑ n ∈ T.map e, g n := (Finset.sum_map ..).symm
    _ ≤ ∑' n, g n := hgs.sum_le_tsum _ (fun n _ ↦ hg n)
    _ ≤ _ := le_max_right ..

end

end TiltedIsing.V2
