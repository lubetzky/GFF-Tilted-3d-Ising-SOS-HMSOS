-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusNode
public import TiltedIsing.Impl.RG.ReferenceDensityShellBubble
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import Mathlib.Tactic

/-! # The last dyadic scale in the reference torus flow

Corollary 5.35 [`cor:infrared-torus`]. The stopping index retains
the last scale above the threshold, so the residual ball of radius
twice the stopping scale has bounded dimension.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The last dyadic scale above the threshold exists, and all preceding
scales satisfy the same lower bound. The radius at that scale is at
most twice the threshold divided by the period. -/
theorem referenceTorus_exists_last_dyadic_scale (L s₀ cstar : ℝ)
    (hc : 0 < cstar) (hstart : cstar ≤ L * s₀) :
    ∃ J : ℕ, (∀ h ≤ J, cstar ≤ L * (s₀ / 2 ^ h)) ∧ L * (s₀ / 2 ^ J) < 2 * cstar := by
  have hfail : ∃ j : ℕ, L * (s₀ / 2 ^ j) < cstar := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (L * s₀ / cstar) (by norm_num : (1 : ℝ) < 2)
    refine ⟨j, ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    simpa only [mul_comm cstar] using (div_lt_iff₀ hc).1 hj
  have hj : Nat.find hfail ≠ 0 := by
    intro he
    have hh := Nat.find_spec hfail
    rw [he, pow_zero, div_one] at hh
    exact (not_lt_of_ge hstart) hh
  obtain ⟨J, hJ⟩ := Nat.exists_eq_succ_of_ne_zero hj
  refine ⟨J, ?_, ?_⟩
  · intro h hh
    exact le_of_not_gt (Nat.find_min hfail (by omega : h < Nat.find hfail))
  · have hf := Nat.find_spec hfail
    rw [hJ, pow_succ] at hf
    have he : L * (s₀ / (2 ^ J * 2)) = L * (s₀ / 2 ^ J) / 2 := by ring
    rw [he] at hf
    linarith

/-- At the last dyadic scale the actual shifted lattice spectrum of
`cor:infrared-torus` has a uniform two-flavor cardinality bound. -/
theorem referenceTorus_dyadic_stopping_modes
    (D : InfraredShellData) (B b cstar : ℝ) (hB : 0 ≤ B) (hb : 0 < b) (hc : 0 < cstar)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (P : InfraredTorusPeriodBasis Γ) (L : ℝ) (hL : 0 < L)
    (hstart : cstar ≤ L * D.dStar.1)
    (hupper : ∀ x, momentumNorm (P.linear x) ≤ B * L * momentumNorm x) :
    ∃ J : ℕ, (∀ h ≤ J, cstar ≤ L * infraredScale D h) ∧
      L * infraredScale D J < 2 * cstar ∧
      ∀ (η : Fin 2 → AddChar Γ ℂ) (S : Finset (Fin 2 × AddChar ((ℤ × ℤ) ⧸ Γ) ℂ)),
        (∀ z ∈ S, momentumNorm (infraredCharacterMomentum
          (infraredShiftedCharacter Γ (infraredTorusBoundaryExtension P (η z.1)) z.2)) ≤
            2 * infraredScale D J) →
        (S.card : ℝ) ≤ 2 * (B * (4 * cstar) / Real.pi + 1) ^ 2 ∧
        ∀ μ : Fin S.card → ℂ, Grassmann.berezin S.card
          (Grassmann.bilinearExp S.card (Matrix.diagonal μ)) = ∏ i, μ i := by
  obtain ⟨J, hJ, hrad⟩ :=
    referenceTorus_exists_last_dyadic_scale L D.dStar.1 cstar hc hstart
  change L * infraredScale D J < 2 * cstar at hrad
  refine ⟨J, hJ, hrad, ?_⟩
  apply (infraredTorusNode D B b cstar hB hb hc).2.2 Γ P L (2 * infraredScale D J)
    (4 * cstar) hL.le
  · exact mul_nonneg (by norm_num) (div_nonneg D.dStar.property.le (by positivity))
  · linarith
  · exact hupper

/-- Stopping on the actual continuum reference grid of half-shifted
momenta, with the cardinality bound per flavor. The cutoff support is
contained in the ball of radius `2*s_J`. -/
theorem referenceTorus_dyadic_stopping_reference_modes
    (L s₀ cstar : ℝ) (hL : 1 ≤ L) (hs₀ : 0 < s₀)
    (hc : 0 < cstar) (hstart : cstar ≤ L * s₀) :
    ∃ J : ℕ, (∀ h ≤ J, cstar ≤ L * (s₀ / 2 ^ h)) ∧
      L * (s₀ / 2 ^ J) < 2 * cstar ∧
      (referenceDensityShiftedLatticeBall L (2 * (s₀ / 2 ^ J))).Finite ∧
      ((referenceDensityShiftedLatticeBall L (2 * (s₀ / 2 ^ J))).ncard : ℝ) ≤
        100 * ((4 * cstar) ^ 2 + 1) := by
  obtain ⟨J, hJ, hrad⟩ := referenceTorus_exists_last_dyadic_scale L s₀ cstar hc hstart
  have hs : 0 ≤ 2 * (s₀ / (2 : ℝ) ^ J) :=
    mul_nonneg (by norm_num) (div_nonneg hs₀.le (by positivity))
  obtain ⟨hfin, hcard⟩ := referenceDensityShiftedLatticeBall_ncard_le L _ hL hs
  refine ⟨J, hJ, hrad, hfin, hcard.trans ?_⟩
  have hmul : L * (2 * (s₀ / (2 : ℝ) ^ J)) ≤ 4 * cstar := by linarith
  have hnonneg : 0 ≤ L * (2 * (s₀ / (2 : ℝ) ^ J)) := mul_nonneg (by linarith) hs
  gcongr

/-- The finite-size loss is summable toward the stopping scale.
A bound at each shell by this factor gives a uniform total increment
budget even when the number of shells increases with `L`. -/
theorem referenceTorus_stopping_image_losses_summable (a cstar : ℝ)
    (ha : 0 < a) (hc : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L s₀ : ℝ) (J : ℕ), cstar ≤ L * (s₀ / 2 ^ J) →
      (∑ h ∈ Finset.range (J + 1), Real.exp (-a * Real.sqrt (L * (s₀ / 2 ^ h)))) ≤ C := by
  obtain ⟨B, hB, hsum⟩ := infrared_exp_sqrt_nat_sum a cstar ha hc
  obtain ⟨hs, hmass⟩ := hsum cstar hc le_rfl
  refine ⟨B / cstar, div_pos hB hc, ?_⟩
  intro L s₀ J hJ
  rw [← Finset.sum_range_reflect]
  apply le_trans _ ((hs.sum_le_tsum (Finset.range (J + 1))
    (fun _ _ => Real.exp_nonneg _)).trans hmass)
  apply Finset.sum_le_sum
  intro k hk
  have hkJ : k ≤ J := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hk
  have he : L * (s₀ / (2 : ℝ) ^ (J - k)) = (L * (s₀ / (2 : ℝ) ^ J)) * 2 ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hkJ, pow_add]
    field_simp
  have hpow : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast k.lt_two_pow_self.le
  simp only [Nat.add_sub_cancel]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha.le)
  apply Real.sqrt_le_sqrt
  rw [he]
  exact (mul_le_mul_of_nonneg_left hpow hc.le).trans
    (mul_le_mul_of_nonneg_right hJ (by positivity))

/-- A rescaled antiperiodic reference covariance is uniformly
bounded at the stopping scale, with any cutoff multiplier of norm
at most one. This uses the actual chiral dispersion and the lower
bound on the half-shifted momenta. -/
theorem referenceTorus_rescaled_mode_covariance_bound
    (L s cstar : ℝ) (hL : 0 < L) (hs : 0 ≤ s) (hr : L * s ≤ 2 * cstar)
    (ω : Bool) (k : ℤ × ℤ) (cutoff : ℂ) (hcutoff : ‖cutoff‖ ≤ 1) :
    ‖(s : ℂ) * cutoff / referenceDensityShellDispersion ω (referenceDensityShellMomentum L k)‖ ≤
      2 * cstar := by
  have hmin := referenceDensityShellMomentum_norm_lower L hL k
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
    referenceDensityShellDispersion_norm]
  calc
    _ ≤ s * 1 / (1 / L) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcutoff hs)
        (by positivity) hmin
    _ = L * s := by simp [div_eq_mul_inv, mul_comm]
    _ ≤ 2 * cstar := hr

end TiltedIsing.Impl.RG
