-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardZeroTransfer
import Mathlib.Tactic

/-! # Summation of the compact-shape zero-transfer limits -/

public section

open Classical Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- A geometric coefficient estimate gives an absolutely convergent sum and
an explicit bound throughout its open convergence disc. -/
theorem referenceLattice_geometricSeries_norm_tsum_le
    (b : ℕ → ℂ) (C c : ℝ) (_hC : 0 ≤ C) (hc : 0 ≤ c)
    (hb : ∀ r, ‖b r‖ ≤ C * c ^ r) (z : ℂ) (hz : c * ‖z‖ < 1) :
    Summable (fun r => b r * z ^ r) ∧
      ‖∑' r, b r * z ^ r‖ ≤ C / (1 - c * ‖z‖) := by
  have hq : 0 ≤ c * ‖z‖ := mul_nonneg hc (norm_nonneg _)
  have hm : Summable (fun r : ℕ => C * (c * ‖z‖) ^ r) :=
    (summable_geometric_of_lt_one hq hz).mul_left C
  have hle (r : ℕ) : ‖b r * z ^ r‖ ≤ C * (c * ‖z‖) ^ r := by
    rw [norm_mul, norm_pow, mul_pow]
    calc
      ‖b r‖ * ‖z‖ ^ r ≤ (C * c ^ r) * ‖z‖ ^ r :=
        mul_le_mul_of_nonneg_right (hb r) (pow_nonneg (norm_nonneg _) r)
      _ = C * (c ^ r * ‖z‖ ^ r) := by ring
  have hn : Summable (fun r : ℕ => ‖b r * z ^ r‖) :=
    hm.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨hn.of_norm, ?_⟩
  calc
    ‖∑' r, b r * z ^ r‖ ≤ ∑' r, ‖b r * z ^ r‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' r, C * (c * ‖z‖) ^ r := hn.tsum_le_tsum hle hm
    _ = C / (1 - c * ‖z‖) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq hz, div_eq_mul_inv]

/-- The limiting Gaussian Ward series has a common convergence disc and bound
for every shape and area in the compact-shape family. This is a statement about
the coefficient limits; interchanging the finite-cutoff and coupling limits
requires additional finite-cutoff estimates. -/
theorem referenceLatticeWardZeroSeries_gaussian_area_uniform
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ S ∈ K, ∀ (hS : S.det ≠ 0)
      (V : ℝ), 1 ≤ V → ∀ (hB : (Real.sqrt V • S).det ≠ 0),
      ∃ b : Bool → ℕ → ℂ, (∀ ω r, Tendsto (fun N =>
        referenceLatticeWardZeroTransferCoefficient P χ (Real.sqrt V • S) hB N ω r)
          atTop (𝓝 (b ω r))) ∧ ∀ (ω : Bool) (z : ℂ), c * ‖z‖ < 1 →
        Summable (fun r => b ω r * z ^ r) ∧
          ‖∑' r, b ω r * z ^ r‖ ≤ C / (1 - c * ‖z‖) := by
  obtain ⟨C, c, hC, hc, h⟩ :=
    referenceLatticeWardZeroTransferCoefficient_gaussian_area_uniform P hP χ K hK hdet hvol
  refine ⟨C, c, hC, hc, ?_⟩
  intro S hSK hS V hV hB
  obtain ⟨b, hb, hbound⟩ := h S hSK hS V hV hB
  refine ⟨b, hb, ?_⟩
  intro ω z hz
  exact referenceLattice_geometricSeries_norm_tsum_le (b ω) C c hC.le hc.le (hbound ω) z hz

end TiltedIsing.Impl.RG
