-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryNorm
public import TiltedIsing.Impl.Reference.GMT17NativeChartSecondHighDegree
import TiltedIsing.Impl.RG.JetKernelTreeLocalZeroTerms
public import TiltedIsing.Impl.Reference.GMT17NativeChartShellMultiplier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # The scalar derivative of a routed unary carry mark -/

public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open GMT17Native GMT17Printed TiltedIsing.Impl.RG MeasureTheory
open scoped ContDiff

/-- The derivative of a routed carry phase pays the shell integral.
Here `a` is the coefficient of the external scalar direction and
`β` is the phase left on the internal momentum. -/
theorem preparedParentCarryUnary_hasDerivAt {G : Momentum → ℂ} (hG : Integrable G)
    (w : ℂ) (a : ℝ) (β : Momentum → ℝ) (hβ : Continuous β) :
    let J := ∫ q, G q * Complex.exp ((β q : ℂ) * Complex.I)
    HasDerivAt (fun t : ℝ => ∫ q, G q * preparedParentCarryTransport w (a * t + β q))
      ((w / 2) * (((a : ℂ) * Complex.I) * J)) 0 := by
  intro J
  let P := fun q => G q * Complex.exp ((β q : ℂ) * Complex.I)
  have hp : Integrable P := by
    apply hG.norm.mono'
    · exact hG.aestronglyMeasurable.mul ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp hβ).mul continuous_const)).aestronglyMeasurable)
    · filter_upwards with q
      simp [P, mul_comm (β q : ℂ) Complex.I, Complex.norm_exp_I_mul_ofReal]
  have he (t : ℝ) :
      (∫ q, G q * preparedParentCarryTransport w (a * t + β q)) =
        (w / 2) * (Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) * J - ∫ q, G q) := by
    have hq (q : Momentum) :
        G q * preparedParentCarryTransport w (a * t + β q) =
          (w / 2) * (Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) * P q - G q) := by
      unfold preparedParentCarryTransport P
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    simp_rw [hq]
    rw [integral_const_mul, integral_sub (hp.const_mul _) hG, integral_const_mul]
  rw [funext he]
  let A := (a : ℂ) * Complex.I
  have hd := (((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const A).cexp.mul_const J).sub_const
    (∫ q, G q)).const_mul (w / 2)
  simpa [A, id_eq, Complex.ofReal_mul, mul_comm (a : ℂ), mul_assoc] using hd

/-- The old-unit kernel entering a folded positive-shell pairing is
integrable in the physical cell variable. -/
private theorem carryUnary_shell_integrable (D : InfraredShellData) (l : ℕ) (hl : 1 ≤ l)
    (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) (flavor : Fin 2) :
    Integrable (chartOldUnitMultiplier l z flavor) := by
  let s := infraredScale D l
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hsm := (chartOldUnitMultiplier_contDiff l (hz.trans_lt (by norm_num)) flavor).continuous
  apply hsm.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (s * chartInnerLineRadius D))
  intro q hq
  have hqq : s • (s⁻¹ • q) = q := by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hp : s⁻¹ • q ∈ Function.support
      (shellRescaledMultiplier (chartOldUnitMultiplier l z flavor) s) := by
    change _ * _ ≠ 0
    rw [hqq]
    exact mul_ne_zero (by exact_mod_cast hs.ne') hq
  have hm := chartOldUnitMultiplier_rescaled_support D hl z flavor hp
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hs)] at hm
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (inv_mul_le_iff₀ hs).mp hm

/-- With the actual folded line, an external derivative on the
four-leg phase still leaves a full power of the receiving shell
in the scalar slope. -/
theorem preparedParentCarryUnary_slope_le (D : InfraredShellData) (l : ℕ) (hl : 1 ≤ l)
    (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) (flavor : Fin 2) (w : ℂ) (a : ℝ)
    (β : Momentum → ℝ) (hβ : Continuous β) :
    let G := chartOldUnitMultiplier l z flavor
    let S := fun t : ℝ => ∫ q, G q * preparedParentCarryTransport w (a * t + β q)
    ∃ b : ℂ, HasDerivAt S b 0 ∧
      ‖b‖ ≤ ‖w / 2‖ * |a| *
        ((3 * D.dStar.val * (volume (Metric.closedBall (0 : Momentum)
          (chartInnerLineRadius D))).toReal) * infraredScale D l) := by
  intro G S
  let J := ∫ q, G q * Complex.exp ((β q : ℂ) * Complex.I)
  refine ⟨(w / 2) * (((a : ℂ) * Complex.I) * J),
    preparedParentCarryUnary_hasDerivAt (carryUnary_shell_integrable D l hl z hz flavor)
      w a β hβ, ?_⟩
  have hJ : ‖J‖ ≤ ∫ q, ‖G q‖ := by
    unfold J
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1
    funext q
    rw [norm_mul, mul_comm (β q : ℂ), Complex.norm_exp_I_mul_ofReal, mul_one]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (hJ.trans (chartOldUnitMultiplier_mass_le D hl hz flavor))
    (abs_nonneg _)

private theorem carryKernel_higherDegree_zero (d : ℝ) (w : ℂ) :
    chartHigherDegree (preparedParentCarryKernel d w) = JetKernel.zero chartCellFermi := by
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : 4 < n
  · have hz (m : ℕ) (hm : m ≠ 3) :
        ∀ a : Fin (m + 1) → JetLeg, ∀ x : RGAnchoredPositionTuple m,
          preparedParentCarryRelative d w m a x = 0 := by
      match m with
      | 0 | 1 | 2 | j + 4 => intros; rfl
      | 3 => exact (hm rfl).elim
    have hh (m : ℕ) (hm : m ≠ 3) :
        (preparedParentCarryKernel d w).value (m + 1) = 0 := by
      funext a x
      unfold preparedParentCarryKernel JetKernel.ofRelative JetKernel.ofOrdered jetAntisymmetrize
      simp [jetRestoreRelative, hz m hm]
    have hvalue : (preparedParentCarryKernel d w).value n = 0 := by
      cases n with
      | zero => omega
      | succ m => exact hh m (by omega)
    simp [chartHigherDegree, hn, hvalue, JetKernel.zero]
  · simp [chartHigherDegree, hn, JetKernel.zero]

/-- A single fast self contraction of the localized four-leg mark
has no quartic output, on the actual canonical self-contraction data. -/
theorem preparedParentCarryUnary_quartic_eq_zero
    (g : ℕ → JetKernelOneStepPairingData chartCellFermi) (l : ℕ) (d : ℝ) (w : ℂ) :
    (((jetKernelCanonicalIntegration g).selfPart l (preparedParentCarryKernel d w)).value 4) = 0 := by
  have h0 : chartHigherDegree (JetKernel.zero chartCellFermi) = JetKernel.zero chartCellFermi := by
    apply JetKernel.ext_value
    funext n a x
    simp [chartHigherDegree, JetKernel.zero]
  rw [chartSelfPart_value_eq_of_high_agree g l (preparedParentCarryKernel d w)
    (JetKernel.zero chartCellFermi) ((carryKernel_higherDegree_zero d w).trans h0.symm) 4 le_rfl]
  funext a x
  change (∑' z : JetKernelOneStepCanonicalSelfIndex,
    (JetKernel.oneStepCanonicalSelf (g l) z (JetKernel.zero chartCellFermi)).value 4 a x) = _
  simp_rw [jetKernelTreeCanonicalSelf_zero]
  simp [JetKernel.zero]

end TiltedIsing.Impl.Reference.GMT17NativeShell
