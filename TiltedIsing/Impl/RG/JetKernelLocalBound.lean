-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOnsiteNormBound
public import TiltedIsing.Impl.RG.JetKernelNormAlgebra
import Mathlib.Tactic

/-! # The local-endpoint half -/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The quadratic endpoint has exactly the canonical derivative order. -/
theorem jetQuadraticWord_order (w : Fin 2) (m : JetMultiIndex) :
    jetWordOrder (jetQuadraticWord w m) = m.order := by
  simp [jetWordOrder, jetQuadraticWord, JetMultiIndex.zero, JetMultiIndex.order]

/-- The local quartic has zero derivative order. -/
theorem jetQuarticWord_order : jetWordOrder jetQuarticWord = 0 := by
  simp [jetWordOrder, jetQuarticWord, JetMultiIndex.zero, JetMultiIndex.order]

/-- Quadratic monomial bound, with its explicit dimensional power. -/
theorem jetLocalQuadratic_normAt_le (p : Fin 2 → ℝ × ℝ) (w : Fin 2)
    (m : JetMultiIndex) (c : ℂ) (κ ρ s : ℝ) (hs : 0 < s) :
    (jetLocalQuadratic p w m c).normAt κ ρ s ≤
      ENNReal.ofReal (ρ ^ 2 * s⁻¹ * (‖c‖ * s ^ m.order)) := by
  have hh := JetKernel.onsite_normAt_le p 0 (by decide) (jetQuadraticWord w m)
    (jetQuadraticWord_balanced w m) (jetQuadraticWord_momentum p w m) c κ ρ s hs.le
  norm_num only [Nat.zero_add, Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0),
    show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, jetQuadraticWord_order] at hh
  rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg ρ) (inv_nonneg.mpr hs.le))] at hh
  exact hh

/-- Dimensionless mass endpoint bound. -/
theorem jetLocalMass_normAt_le (p : Fin 2 → ℝ × ℝ) (w : Fin 2)
    (ν : ℂ) (κ ρ s : ℝ) (hs : 0 < s) :
    (jetLocalQuadratic p w JetMultiIndex.zero ((s : ℂ) * ν)).normAt κ ρ s ≤
      ENNReal.ofReal (ρ ^ 2 * ‖ν‖) := by
  have hh := jetLocalQuadratic_normAt_le p w JetMultiIndex.zero ((s : ℂ) * ν) κ ρ s hs
  have he : ρ ^ 2 * s⁻¹ * (‖(s : ℂ) * ν‖ * s ^ JetMultiIndex.zero.order) =
      ρ ^ 2 * ‖ν‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      JetMultiIndex.order, JetMultiIndex.zero, Pi.zero_apply, Finset.sum_const_zero, pow_zero, mul_one]
    field_simp
  rwa [he] at hh

/-- Dimensionless slope endpoint bound with the corrected +i v coefficient. -/
theorem jetLocalSlope_normAt_le (p : Fin 2 → ℝ × ℝ) (w : Fin 2)
    (a : Fin 2) (v : ℂ) (κ ρ s : ℝ) (hs : 0 < s) :
    (jetLocalQuadratic p w (JetMultiIndex.unit a) (Complex.I * v)).normAt κ ρ s ≤
      ENNReal.ofReal (ρ ^ 2 * ‖v‖) := by
  have hh := jetLocalQuadratic_normAt_le p w (JetMultiIndex.unit a) (Complex.I * v) κ ρ s hs
  have ho : (JetMultiIndex.unit a).order = 1 := by
    fin_cases a <;> simp [JetMultiIndex.unit, JetMultiIndex.order]
  have he : ρ ^ 2 * s⁻¹ * (‖Complex.I * v‖ * s ^ (JetMultiIndex.unit a).order) =
      ρ ^ 2 * ‖v‖ := by
    rw [ho, pow_one, norm_mul, Complex.norm_I, one_mul]
    field_simp
  rwa [he] at hh

/-- Dimensionless quartic endpoint bound. -/
theorem jetLocalQuartic_normAt_le (p : Fin 2 → ℝ × ℝ) (c : ℂ)
    (κ ρ s : ℝ) (hs : 0 < s) :
    (jetLocalQuartic p c).normAt κ ρ s ≤ ENNReal.ofReal (ρ ^ 4 * ‖c‖) := by
  have hh := JetKernel.onsite_normAt_le p 2 (by decide) jetQuarticWord
    jetQuarticWord_balanced (jetQuarticWord_momentum p) c κ ρ s hs.le
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, show (4 : ℝ) / 2 - 2 = 0 by norm_num,
    Real.rpow_zero, mul_one, jetQuarticWord_order, pow_zero] at hh
  rwa [← ENNReal.ofReal_mul (by positivity)] at hh

/-- The local endpoint estimate, with the coefficient sup bound
spelled out. There are two masses, four slopes and one quartic; the
constant is exactly 6 rho² + rho⁴. -/
theorem JetKernel.localize_normAt_le_of_coefficients_le (p : Fin 2 → ℝ × ℝ)
    (κ ρ s : ℝ) (hs : 0 < s) (l : JetLocalCoefficients) (M : ℝ)
    (hM : 0 ≤ M) (hnu : ∀ w, ‖l.nu w‖ ≤ M)
    (hv : ∀ w a, ‖l.slope w a‖ ≤ M) (hq : ‖l.quartic‖ ≤ M) :
    (JetKernel.localize p s l).normAt κ ρ s ≤
      ENNReal.ofReal ((6 * ρ ^ 2 + ρ ^ 4) * M) := by
  let N := fun w : Fin 2 => jetLocalQuadratic p w JetMultiIndex.zero ((s : ℂ) * l.nu w)
  let V := fun wa : Fin 2 × Fin 2 =>
    jetLocalQuadratic p wa.1 (JetMultiIndex.unit wa.2) (Complex.I * l.slope wa.1 wa.2)
  let Q := jetLocalQuartic p l.quartic
  let A := ENNReal.ofReal (ρ ^ 2 * M)
  let B := ENNReal.ofReal (ρ ^ 4 * M)
  have hN (w : Fin 2) : (N w).normAt κ ρ s ≤ A :=
    (jetLocalMass_normAt_le p w (l.nu w) κ ρ s hs).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hnu w) (sq_nonneg ρ)))
  have hV (wa : Fin 2 × Fin 2) : (V wa).normAt κ ρ s ≤ A :=
    (jetLocalSlope_normAt_le p wa.1 wa.2 (l.slope wa.1 wa.2) κ ρ s hs).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hv wa.1 wa.2) (sq_nonneg ρ)))
  have hQ : Q.normAt κ ρ s ≤ B :=
    (jetLocalQuartic_normAt_le p l.quartic κ ρ s hs).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hq (by positivity)))
  have hloc : (JetKernel.localize p s l).normAt κ ρ s ≤
      ((∑ _ : Fin 2, A) + ∑ _ : Fin 2 × Fin 2, A) + B := by
    change (((JetKernel.finSum N).add (JetKernel.finSum V)).add Q).normAt κ ρ s ≤ _
    calc
      _ ≤ ((JetKernel.finSum N).add (JetKernel.finSum V)).normAt κ ρ s + Q.normAt κ ρ s :=
        JetKernel.add_normAt_le _ _ κ ρ s hs.le
      _ ≤ ((JetKernel.finSum N).normAt κ ρ s + (JetKernel.finSum V).normAt κ ρ s) + B :=
        add_le_add (JetKernel.add_normAt_le _ _ κ ρ s hs.le) hQ
      _ ≤ _ := add_le_add
        (add_le_add ((JetKernel.finSum_normAt_le N κ ρ s hs.le).trans
          (Finset.sum_le_sum (fun w _ => hN w)))
          ((JetKernel.finSum_normAt_le V κ ρ s hs.le).trans
            (Finset.sum_le_sum (fun wa _ => hV wa)))) le_rfl
  have h2 : (2 : ENNReal) * A = ENNReal.ofReal (2 * (ρ ^ 2 * M)) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [A]
  have h4 : (4 : ENNReal) * A = ENNReal.ofReal (4 * (ρ ^ 2 * M)) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num [A]
  have he : ((∑ _ : Fin 2, A) + ∑ _ : Fin 2 × Fin 2, A) + B =
      ENNReal.ofReal ((6 * ρ ^ 2 + ρ ^ 4) * M) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    norm_num only [Nat.reduceMul] at *
    rw [h2, h4]
    dsimp [B]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  exact hloc.trans_eq he

/-- Supremum norm of the seven local coefficients. -/
@[expose] noncomputable def JetLocalCoefficients.magnitude (l : JetLocalCoefficients) : NNReal :=
  max (max (Finset.univ.sup (fun w : Fin 2 => ‖l.nu w‖₊))
    (Finset.univ.sup (fun wa : Fin 2 × Fin 2 => ‖l.slope wa.1 wa.2‖₊))) ‖l.quartic‖₊

/-- The local-embedding inequality with the exact constant
6 rho² + rho⁴ and the supremum norm on the prescribed coefficients. -/
theorem JetKernel.localize_normAt_le (p : Fin 2 → ℝ × ℝ)
    (κ ρ s : ℝ) (hs : 0 < s) (l : JetLocalCoefficients) :
    (JetKernel.localize p s l).normAt κ ρ s ≤
      ENNReal.ofReal ((6 * ρ ^ 2 + ρ ^ 4) * (l.magnitude : ℝ)) := by
  apply JetKernel.localize_normAt_le_of_coefficients_le p κ ρ s hs l
    (l.magnitude : ℝ) (NNReal.coe_nonneg _)
  · intro w
    have hh := Finset.le_sup (s := Finset.univ) (f := fun w : Fin 2 => ‖l.nu w‖₊)
      (Finset.mem_univ w)
    exact_mod_cast hh.trans ((le_max_left _ _).trans (le_max_left _ _))
  · intro w a
    have hh := Finset.le_sup (s := Finset.univ)
      (f := fun wa : Fin 2 × Fin 2 => ‖l.slope wa.1 wa.2‖₊) (Finset.mem_univ (w, a))
    exact_mod_cast hh.trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact_mod_cast le_max_right
      (max (Finset.univ.sup (fun w : Fin 2 => ‖l.nu w‖₊))
        (Finset.univ.sup (fun wa : Fin 2 × Fin 2 => ‖l.slope wa.1 wa.2‖₊))) ‖l.quartic‖₊

end TiltedIsing.Impl.RG
