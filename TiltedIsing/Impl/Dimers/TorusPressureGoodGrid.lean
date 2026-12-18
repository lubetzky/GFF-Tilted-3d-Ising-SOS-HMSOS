-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureUpperBound
import Mathlib.Tactic

/-! # A uniformly separated choice of twist

The two liquid zeros are conjugate. In the first momentum coordinate,
choosing either an integer or half-integer grid keeps both conjugate roots
at least one quarter mesh unit away. Thus no Diophantine assumption on the
liquid weights is needed in the logarithmic pressure lower limit.
-/

public section

open Classical Filter
open scoped Topology

namespace TiltedIsing.Impl.Dimers

open RG

/-- Choose the integer grid if it is quarter-mesh separated from u,
and the half-integer grid otherwise. -/
@[expose] noncomputable def pressureSeparatedOffset (u : ℝ) : ℝ :=
  if ∀ k : ℤ, (1 / 4 : ℝ) ≤ |u - (k : ℝ)| then 0 else 1 / 2

theorem pressureSeparatedOffset_cases (u : ℝ) :
    pressureSeparatedOffset u = 0 ∨ pressureSeparatedOffset u = 1 / 2 := by
  unfold pressureSeparatedOffset
  split_ifs <;> simp

theorem pressureSeparatedOffset_mem (u : ℝ) :
    pressureSeparatedOffset u ∈ Set.Icc (0 : ℝ) 1 := by
  rcases pressureSeparatedOffset_cases u with h | h <;> rw [h] <;> norm_num

/-- Integer versus half-integer grid separation, including every index. -/
theorem pressureSeparatedOffset_distance (u : ℝ) :
    ∀ k : ℤ, (1 / 4 : ℝ) ≤ |u - ((k : ℝ) + pressureSeparatedOffset u)| := by
  unfold pressureSeparatedOffset
  split_ifs with h
  · simpa only [add_zero] using h
  · push_neg at h
    obtain ⟨a, ha⟩ := h
    intro k
    have hgap : (1 / 2 : ℝ) ≤ |(a : ℝ) - ((k : ℝ) + 1 / 2)| := by
      rcases le_or_gt a k with hak | hak
      · have hakR : (a : ℝ) ≤ k := by exact_mod_cast hak
        rw [abs_of_nonpos (by linarith : (a : ℝ) - ((k : ℝ) + 1 / 2) ≤ 0)]
        linarith
      · have hakR : (k : ℝ) + 1 ≤ a := by exact_mod_cast Int.add_one_le_iff.mpr hak
        rw [abs_of_nonneg (by linarith : 0 ≤ (a : ℝ) - ((k : ℝ) + 1 / 2))]
        linarith
    have htri := abs_sub_le (a : ℝ) u ((k : ℝ) + 1 / 2)
    rw [abs_sub_comm (a : ℝ) u] at htri
    linarith

/-- Reflection of either allowed grid preserves its separation from the
conjugate root, since twice the offset is an integer. -/
theorem pressureSeparatedOffset_reflected_distance (u : ℝ) (m k : ℤ) :
    (1 / 4 : ℝ) ≤ |((m : ℝ) - u) - ((k : ℝ) + pressureSeparatedOffset u)| := by
  rcases pressureSeparatedOffset_cases u with h | h
  · have hb := pressureSeparatedOffset_distance u (m - k)
    rw [h] at hb ⊢
    have he : ((m : ℝ) - u) - ((k : ℝ) + 0) = -(u - (((m - k : ℤ) : ℝ) + 0)) := by
      push_cast
      ring
    rw [he, abs_neg]
    exact hb
  · have hb := pressureSeparatedOffset_distance u (m - k - 1)
    rw [h] at hb ⊢
    have he : ((m : ℝ) - u) - ((k : ℝ) + 1 / 2) =
        -(u - (((m - k - 1 : ℤ) : ℝ) + 1 / 2)) := by
      push_cast
      ring
    rw [he, abs_neg]
    exact hb

/-- Quarter-mesh coordinate separation gives the source Euclidean
momentum-distance bound, with the explicit constant π/2. -/
theorem pressureTaggedGrid_distance_lower_of_coordinate
    (m : ℕ) (hm : 0 < m) (τ₁ τ₂ : ℝ) (z : ℝ × ℝ)
    (hcoord : ∀ k : ℤ, (1 / 4 : ℝ) ≤
      |((z.1 + Real.pi) * (m : ℝ) / (2 * Real.pi)) - ((k : ℝ) + τ₁)|)
    (i j : ℕ) :
    (Real.pi / 2) / (m : ℝ) ≤ momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - z) := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hs : 0 < 2 * Real.pi / (m : ℝ) := by positivity
  have hi : (1 / 4 : ℝ) ≤
      |((i : ℝ) + τ₁) - ((z.1 + Real.pi) * (m : ℝ) / (2 * Real.pi))| := by
    simpa only [Int.cast_natCast, abs_sub_comm] using hcoord (i : ℤ)
  have he : (pressureTaggedGrid m τ₁ τ₂ i j - z).1 =
      (2 * Real.pi / (m : ℝ)) *
        (((i : ℝ) + τ₁) - ((z.1 + Real.pi) * (m : ℝ) / (2 * Real.pi))) := by
    dsimp [pressureTaggedGrid]
    field_simp
    <;> ring
  have hnorm : |(pressureTaggedGrid m τ₁ τ₂ i j - z).1| ≤
      momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - z) :=
    (norm_fst_le _).trans (momentumProductNorm_le _)
  apply le_trans _ hnorm
  rw [he, abs_mul, abs_of_pos hs]
  have hscale := mul_le_mul_of_nonneg_left hi hs.le
  have hc : (Real.pi / 2) / (m : ℝ) = (2 * Real.pi / (m : ℝ)) * (1 / 4) := by ring
  rwa [← hc] at hscale

/-- The explicit good first-coordinate twist for the liquid weights. -/
@[expose] noncomputable def pressureGoodOffset (w : LiquidHoneycombWeights) (n : ℕ) : ℝ :=
  pressureSeparatedOffset (((liquidRootPlus w).1 + Real.pi) *
    ((n + 3 : ℕ) : ℝ) / (2 * Real.pi))

theorem pressureGoodOffset_separated (w : LiquidHoneycombWeights) (n : ℕ) (i j : ℕ) :
    (Real.pi / 2) / ((n + 3 : ℕ) : ℝ) ≤
      momentumNorm (pressureTaggedGrid (n + 3) (pressureGoodOffset w n) 0 i j - liquidRootPlus w) ∧
    (Real.pi / 2) / ((n + 3 : ℕ) : ℝ) ≤
      momentumNorm (pressureTaggedGrid (n + 3) (pressureGoodOffset w n) 0 i j - liquidRootMinus w) := by
  let u := ((liquidRootPlus w).1 + Real.pi) * ((n + 3 : ℕ) : ℝ) / (2 * Real.pi)
  constructor
  · apply pressureTaggedGrid_distance_lower_of_coordinate (n + 3) (by omega)
    exact pressureSeparatedOffset_distance u
  · apply pressureTaggedGrid_distance_lower_of_coordinate (n + 3) (by omega)
    intro k
    have h := pressureSeparatedOffset_reflected_distance u (n + 3 : ℤ) k
    have he : ((n + 3 : ℤ) : ℝ) - u =
        ((liquidRootMinus w).1 + Real.pi) * ((n + 3 : ℕ) : ℝ) / (2 * Real.pi) := by
      dsimp [u, liquidRootPlus, liquidRootMinus]
      push_cast
      field_simp
      <;> ring
    rw [he] at h
    exact h

/-- The selected good-grid logarithmic sum converges with no arithmetic
condition on the weights and no separation hypothesis left to discharge. -/
theorem pressureGoodGrid_logSum_tendsto (w : LiquidHoneycombWeights) :
    Tendsto (fun n => pressureTaggedLogSum w (n + 3) (pressureGoodOffset w n) 0)
      atTop (𝓝 (freeDimerPressure w)) := by
  apply pressureTaggedLogSum_tendsto_of_separated w (pressureGoodOffset w) (fun _ => 0)
    (fun n => pressureSeparatedOffset_mem _) (fun _ => by norm_num)
    (Real.pi / 2) (by positivity)
  · intro n i _ j _
    exact (pressureGoodOffset_separated w n i j).1
  · intro n i _ j _
    exact (pressureGoodOffset_separated w n i j).2

/-- The selected actual twisted determinant has the frozen pressure as its
normalized logarithmic limit; both seam monodromies have unit modulus. -/
theorem pressureGoodGrid_determinant_tendsto (w : LiquidHoneycombWeights) :
    Tendsto (fun n => (((n + 3 : ℕ) : ℝ) ^ 2)⁻¹ *
      Real.log ‖Matrix.det (squareTorusTwistedKasteleynMatrix n w
        (pressureTaggedTwist n (pressureGoodOffset w n)) (pressureTaggedTwist n 0))‖)
      atTop (𝓝 (freeDimerPressure w)) := by
  apply squareTorusTwistedDet_normalizedLog_tendsto_of_separated w
    (pressureGoodOffset w) (fun _ => 0)
    (fun n => pressureSeparatedOffset_mem _) (fun _ => by norm_num)
    (Real.pi / 2) (by positivity)
  · intro n i _ j _
    exact (pressureGoodOffset_separated w n i j).1
  · intro n i _ j _
    exact (pressureGoodOffset_separated w n i j).2

private theorem pressureTaggedTwist_exp (n : ℕ) (τ : ℝ) :
    pressureTaggedTwist n τ = Complex.exp
      (((-((n + 3 : ℕ) : ℂ)) * Real.pi + 2 * Real.pi * (τ : ℂ)) * Complex.I) := by
  rw [pressureTaggedTwist, pressureTaggedRoot, ← Complex.exp_nat_mul]
  congr 1
  have hmC : (n : ℂ) + 3 ≠ 0 := by
    exact_mod_cast (show (n : ℝ) + 3 ≠ 0 by positivity)
  push_cast
  field_simp [hmC, add_comm (3 : ℂ) (n : ℂ)]
  <;> ring

private theorem pressureTaggedTwist_zero_half (n : ℕ) :
    pressureTaggedTwist n 0 = (-1 : ℂ) ^ (n + 3) ∧
      pressureTaggedTwist n (1 / 2) = (-1 : ℂ) ^ (n + 3) * (-1) := by
  have hneg : Complex.exp (-(((n + 3 : ℕ) : ℂ) * Real.pi * Complex.I)) =
      (-1 : ℂ) ^ (n + 3) := by
    calc
      _ = Complex.exp (((n + 3 : ℕ) : ℂ) * (-(Real.pi * Complex.I))) := by
        congr 1
        ring
      _ = Complex.exp (-(Real.pi * Complex.I)) ^ (n + 3) := Complex.exp_nat_mul _ _
      _ = _ := by rw [Complex.exp_neg, Complex.exp_pi_mul_I]; simp
  constructor
  · rw [pressureTaggedTwist_exp]
    simp only [Complex.ofReal_zero, mul_zero, add_zero]
    convert hneg using 1 <;> congr 1 <;> ring
  · rw [pressureTaggedTwist_exp]
    have he : ((-((n + 3 : ℕ) : ℂ)) * Real.pi + 2 * Real.pi * ((1 / 2 : ℝ) : ℂ)) * Complex.I =
        -(((n + 3 : ℕ) : ℂ) * Real.pi * Complex.I) + Real.pi * Complex.I := by
      push_cast
      ring
    rw [he, Complex.exp_add, hneg, Complex.exp_pi_mul_I]

/-- Both periodic/antiperiodic seam signs occur among the centered integer
and half-integer offsets, independently of whether the side is odd or even. -/
theorem pressureTaggedTwist_realizes_seam (n : ℕ) (b : Bool) :
    ∃ τ : ℝ, (τ = 0 ∨ τ = 1 / 2) ∧ pressureTaggedTwist n τ = squareTorusSeamSign b := by
  obtain ⟨hzero, hhalf⟩ := pressureTaggedTwist_zero_half n
  rcases neg_one_pow_eq_or ℂ (n + 3) with h | h
  · cases b
    · exact ⟨0, Or.inl rfl, by simpa [squareTorusSeamSign, h] using hzero⟩
    · exact ⟨1 / 2, Or.inr rfl, by simpa [squareTorusSeamSign, h] using hhalf⟩
  · cases b
    · exact ⟨1 / 2, Or.inr rfl, by simpa [squareTorusSeamSign, h] using hhalf⟩
    · exact ⟨0, Or.inl rfl, by simpa [squareTorusSeamSign, h] using hzero⟩

/-- Conversely each allowed half-cell offset is one of the four actual
Kasteleyn seam choices, not merely an arbitrary complex unit twist. -/
theorem pressureTaggedTwist_is_seam_of_halfOffset (n : ℕ) (τ : ℝ)
    (hτ : τ = 0 ∨ τ = 1 / 2) : ∃ b : Bool, pressureTaggedTwist n τ = squareTorusSeamSign b := by
  obtain ⟨hzero, hhalf⟩ := pressureTaggedTwist_zero_half n
  rcases neg_one_pow_eq_or ℂ (n + 3) with h | h <;> rcases hτ with rfl | rfl
  · exact ⟨false, by simpa [squareTorusSeamSign, h] using hzero⟩
  · exact ⟨true, by simpa [squareTorusSeamSign, h] using hhalf⟩
  · exact ⟨true, by simpa [squareTorusSeamSign, h] using hzero⟩
  · exact ⟨false, by simpa [squareTorusSeamSign, h] using hhalf⟩

end TiltedIsing.Impl.Dimers
