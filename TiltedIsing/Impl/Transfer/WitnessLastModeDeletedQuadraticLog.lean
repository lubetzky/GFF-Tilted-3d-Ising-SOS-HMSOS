-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeQuadraticLog
public import TiltedIsing.Impl.Transfer.WitnessLastModeWaveFunction
import Mathlib.Tactic

/-! # Summing the curvature discrepancy at the two deleted modes -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

private theorem witnessLastMode_inverseZ_le
    (H : FiniteTorusPrescribedHistory) (J : ℕ)
    (hratio : ∀ j < J, ‖H.z (j + 1)‖ ≤ 1 / 4) :
    ∀ j ≤ J, ‖(H.Z j)⁻¹‖ ≤ Real.sqrt ((2 : ℝ) ^ j) := by
  intro j
  induction j with
  | zero => simp [H.Z_zero]
  | succ j ih =>
    intro hj
    have htri := norm_sub_le (1 + H.z (j + 1)) (H.z (j + 1))
    rw [add_sub_cancel_right, norm_one] at htri
    have hlo : (3 / 4 : ℝ) ≤ ‖1 + H.z (j + 1)‖ := by
      linarith [hratio j (Nat.lt_of_succ_le hj)]
    have hi : ‖(1 + H.z (j + 1))⁻¹‖ ≤ Real.sqrt 2 := by
      rw [norm_inv]
      refine (inv_anti₀ (by norm_num) hlo).trans ?_
      exact Real.le_sqrt_of_sq_le (by norm_num)
    rw [H.z_recursion, mul_inv, norm_mul, pow_succ, Real.sqrt_mul (by positivity)]
    exact mul_le_mul (ih (Nat.le_of_succ_le hj)) hi (norm_nonneg _) (Real.sqrt_nonneg _)

private theorem witnessLastMode_sum_two_pow_le (J : ℕ) :
    (∑ j ∈ Finset.range J, (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- Statement for the selected-mode discrepancy in the proof of Proposition 5.37 [`prop:last-mode-source-formula`].
The two selected modes have `χ_j = 1`. The curvature input `r` is
`R_ω/(Z_j L_ω)`, with its removable value zero at a zero. Its linear size
bound uses the nearest-mode distance of order `N⁻¹`. The stopping-scale
bound and the actual ratio recursion sum the discrepancy with a constant
independent of the stopping index. -/
theorem witnessLastMode_deletedQuadraticLog_sum_le
    (s₀ cstar A : ℝ) (hs₀ : 0 < s₀) (hcstar : 0 < cstar) (hA : 0 ≤ A) :
    ∃ K > 0, ∃ N₀ : ℕ, ∀ (N : ℕ), 1 ≤ N → N₀ ≤ N →
      ∀ (H : FiniteTorusPrescribedHistory) (J : ℕ) (δ : ℝ),
        cstar ≤ (N : ℝ) * (s₀ / (2 : ℝ) ^ J) →
        (∀ j < J, ‖H.z (j + 1)‖ ≤ 1 / 4) →
        (∀ j < J, ‖H.z (j + 1)‖ ≤ δ ^ 2) →
        ∀ r : ℕ → Fin 2 → ℂ,
          (∀ j < J, ∀ ω, ‖r j ω‖ ≤ A * ‖(H.Z j)⁻¹‖ / N) →
        (∑ j ∈ Finset.range J, ∑ ω : Fin 2,
          ‖Complex.log (1 + H.z (j + 1) / (1 + r j ω)) -
            Complex.log (1 + H.z (j + 1))‖) ≤ K * δ ^ 2 := by
  let B := s₀ / cstar
  have hB : 0 < B := div_pos hs₀ hcstar
  let K := 8 * A * B + 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * A^2 * B)
  refine ⟨K, by dsimp [K]; positivity, N₀, ?_⟩
  intro N hN hlarge H J δ hstop hratio hδ r hr
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp : (2 : ℝ) ^ J ≤ B * N := by
    dsimp [B]
    have hstop' : cstar ≤ ((N : ℝ) * s₀) / (2 : ℝ)^J := by
      simpa only [mul_div_assoc] using hstop
    have h := (le_div_iff₀ (by positivity : 0 < (2 : ℝ)^J)).mp hstop'
    rw [div_mul_eq_mul_div₀, mul_comm s₀ (N : ℝ)]
    exact (le_div_iff₀ hcstar).mpr (by simpa only [mul_comm (2 ^ J : ℝ) cstar] using h)
  have hwave := witnessLastMode_inverseZ_le H J hratio
  have hsmall (j : ℕ) (hj : j < J) (ω : Fin 2) : ‖r j ω‖ ≤ 1 / 2 := by
    have hpj := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj.le).trans hp
    have hNs : 4 * A^2 * B ≤ N := hN₀.le.trans (by exact_mod_cast hlarge)
    have hroot : A * Real.sqrt (B * N) ≤ (1 / 2 : ℝ) * N := by
      have he : Real.sqrt (A^2 * (B * N)) = A * Real.sqrt (B * N) := by
        rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA]
      rw [← he]
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity, ?_⟩
      have hm := mul_le_mul_of_nonneg_right hNs hNp.le
      nlinarith
    exact (hr j hj ω).trans <| (div_le_iff₀ hNp).mpr <|
      (mul_le_mul_of_nonneg_left ((hwave j hj.le).trans (Real.sqrt_le_sqrt hpj)) hA).trans hroot
  have hs (j : ℕ) (hj : j < J) : ‖(H.Z j)⁻¹‖ ≤ (2 : ℝ)^j := by
    have hpow : 1 ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
    refine (hwave j hj.le).trans ((Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩)
    nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (show 0 ≤ (2 : ℝ)^j by positivity)]
  have hterm (j : ℕ) (hj : j ∈ Finset.range J) (ω : Fin 2) :
      ‖Complex.log (1 + H.z (j + 1) / (1 + r j ω)) -
          Complex.log (1 + H.z (j + 1))‖ ≤
        (4 * δ ^ 2 * A / N) * (2 : ℝ)^j := by
    have hj' := Finset.mem_range.mp hj
    calc
      _ ≤ 4 * ‖H.z (j + 1)‖ * ‖r j ω‖ :=
        witnessLastMode_quadraticLogResidual_le _ _ (hratio j hj') (hsmall j hj' ω)
      _ ≤ 4 * δ ^ 2 * (A * (2 : ℝ)^j / N) := by
        have hr' := (hr j hj' ω).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hs j hj') hA) hNp.le)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hδ j hj') (by norm_num)) hr'
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ j ∈ Finset.range J, ∑ _ω : Fin 2, (4 * δ ^ 2 * A / N) * (2 : ℝ)^j :=
      Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun ω _ => hterm j hj ω))
    _ = (8 * δ ^ 2 * A / N) * ∑ j ∈ Finset.range J, (2 : ℝ)^j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    _ ≤ (8 * δ ^ 2 * A / N) * (B * N) :=
      mul_le_mul_of_nonneg_left ((witnessLastMode_sum_two_pow_le J).trans hp) (by positivity)
    _ = 8 * A * B * δ ^ 2 := by field_simp <;> ring
    _ ≤ K * δ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (sq_nonneg δ)

end TiltedIsing.Impl.Transfer
