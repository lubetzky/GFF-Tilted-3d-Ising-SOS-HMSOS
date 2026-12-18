-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.FreeWeightGlobalBound
import Mathlib.Tactic

/-! # Compact families of prescribed free weights -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG

private theorem continuous_density_coordinate (i : Fin 3) :
    Continuous (fun ρ : OpenDensitySimplex => ρ.1 i) :=
  (continuous_apply i).comp continuous_subtype_val

theorem continuous_freeWeights (i : Fin 3) :
    Continuous (fun ρ : OpenDensitySimplex => freeWeights ρ i) := by
  have hc (j : Fin 3) : Continuous (fun ρ : OpenDensitySimplex =>
      Real.sin (Real.pi * ρ.1 j)) :=
    Real.continuous_sin.comp (continuous_const.mul (continuous_density_coordinate j))
  fin_cases i
  · exact continuous_const
  · exact (hc 1).div (hc 0) freeWeightDenominator_ne_zero
  · exact (hc 2).div (hc 0) freeWeightDenominator_ne_zero

theorem continuous_freeFermiMomentum : Continuous freeFermiMomentum := by
  exact (continuous_const.mul (continuous_const.sub (continuous_density_coordinate 2))).prodMk
    (continuous_const.mul (continuous_const.sub (continuous_density_coordinate 1)))

theorem continuous_freeFermiPhase (i : Fin 2) :
    Continuous (fun ρ : OpenDensitySimplex => freeFermiPhase ρ i) := by
  unfold freeFermiPhase
  split_ifs
  · exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_freeFermiMomentum.fst).mul continuous_const)
  · exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_freeFermiMomentum.snd).mul continuous_const)

/-- The linear part of the free dispersion at its positive-chirality zero. The
derivative of `exp(i kᵣ)` supplies the factor `i` (§5.5.3 [`sec:fixed-sector-limit`]). -/
noncomputable def freeLinearPart (ρ : OpenDensitySimplex) (q : ℝ × ℝ) : ℂ :=
  ((freeWeights ρ 1 * q.1 : ℝ) : ℂ) * Complex.I * freeFermiPhase ρ 0 +
    ((freeWeights ρ 2 * q.2 : ℝ) : ℂ) * Complex.I * freeFermiPhase ρ 1

theorem freeLinearPart_smul (ρ : OpenDensitySimplex) (t : ℝ) (q : ℝ × ℝ) :
    freeLinearPart ρ (t • q) = t • freeLinearPart ρ q := by
  change freeLinearPart ρ (t * q.1, t * q.2) = t • freeLinearPart ρ q
  simp only [freeLinearPart, Prod.fst, Prod.snd,
    Complex.ofReal_mul, Complex.real_smul]
  ring

theorem freeLinearPart_ne_zero (ρ : OpenDensitySimplex) (q : ℝ × ℝ) (hq : q ≠ 0) :
    freeLinearPart ρ q ≠ 0 := by
  intro hz
  have he : ∑ i : Fin 2,
      (![freeWeights ρ 1 * q.1, freeWeights ρ 2 * q.2] i) • freeFermiPhase ρ i = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.real_smul]
    have h : Complex.I *
        (((freeWeights ρ 1 * q.1 : ℝ) : ℂ) * freeFermiPhase ρ 0 +
          ((freeWeights ρ 2 * q.2 : ℝ) : ℂ) * freeFermiPhase ρ 1) = 0 := by
      convert hz using 1 <;> unfold freeLinearPart <;> ring
    exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  have hcoeff := Fintype.linearIndependent_iff.mp (freeFermiPhase_linearIndependent ρ) _ he
  have h₁ := hcoeff 0
  have h₂ := hcoeff 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂
  apply hq
  exact Prod.ext ((mul_eq_zero.mp h₁).resolve_left (ne_of_gt (freeWeights_positive ρ 1)))
    ((mul_eq_zero.mp h₂).resolve_left (ne_of_gt (freeWeights_positive ρ 2)))

private theorem continuous_freeLinearPart :
    Continuous (fun t : OpenDensitySimplex × (ℝ × ℝ) => freeLinearPart t.1 t.2) := by
  unfold freeLinearPart
  exact (((Complex.continuous_ofReal.comp
    (((continuous_freeWeights 1).comp continuous_fst).mul continuous_snd.fst)).mul
      continuous_const).mul ((continuous_freeFermiPhase 0).comp continuous_fst)).add
    (((Complex.continuous_ofReal.comp
      (((continuous_freeWeights 2).comp continuous_fst).mul continuous_snd.snd)).mul
        continuous_const).mul ((continuous_freeFermiPhase 1).comp continuous_fst))

/-- Uniform coercivity of the linearized symbol on a compact density set. The constant
is chosen before the density and before the displacement (§5.5.3 [`sec:fixed-sector-limit`]). -/
theorem freeLinearPart_uniform_lower (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ ∈ K, ∀ q : ℝ × ℝ, c * ‖q‖ ≤ ‖freeLinearPart ρ q‖ := by
  let S := K ×ˢ Metric.sphere (0 : ℝ × ℝ) 1
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  by_cases hn : S.Nonempty
  · obtain ⟨t, ht, hmin⟩ := hS.exists_isMinOn hn continuous_freeLinearPart.norm.continuousOn
    have htq : t.2 ≠ 0 := by
      have hnorm : ‖t.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using ht.2
      intro heq
      simpa [heq] using hnorm
    refine ⟨‖freeLinearPart t.1 t.2‖, norm_pos_iff.mpr (freeLinearPart_ne_zero _ _ htq), ?_⟩
    intro ρ hρ q
    by_cases hq : q = 0
    · simp [hq, freeLinearPart]
    · have hnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq
      have hu : ‖‖q‖⁻¹ • q‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
      have h := hmin (show (ρ, ‖q‖⁻¹ • q) ∈ S from
        ⟨hρ, by simpa [Metric.mem_sphere, dist_zero_right] using hu⟩)
      change ‖freeLinearPart t.1 t.2‖ ≤ ‖freeLinearPart ρ (‖q‖⁻¹ • q)‖ at h
      rw [freeLinearPart_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm)] at h
      have hm := mul_le_mul_of_nonneg_left h hnorm.le
      simpa [mul_assoc, hnorm.ne', mul_comm] using hm
  · refine ⟨1, zero_lt_one, fun ρ hρ q => False.elim (hn ?_)⟩
    exact ⟨(ρ, (1, 0)), hρ, by simp [Metric.mem_sphere, dist_zero_right, Prod.norm_def]⟩

end TiltedIsing.Impl.Transfer
