-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedLineMass
public import TiltedIsing.Impl.Reference.PlaneRatioLineMass
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import TiltedIsing.Impl.Reference.PlaneWickTerm
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleShell
import TiltedIsing.Impl.Reference.PlaneCovarianceEntry
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # The weighted signed line change in the square chart -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory GMT20Parameters
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open scoped ENNReal

/-- A changed incoming ratio on a selected spanning-tree line costs
its linear ratio difference with all derivative powers retained.
The line is evaluated in the same square position units as the Wick rows. -/
theorem selectedPositionPlaneLineAtRatio_weightedMass_sub_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (z z' : ℂ),
        let D := packet7C3SelectedChart P i
        let r := ((2 : ℝ)^j)⁻¹
        ‖z‖ ≤ 1/4 → ‖z'‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
        ∀ {q : ℕ} (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
          (h k : Fin q), (d h).length + (e k).length ≤ 4 →
          let C (a : ℂ) (x : ℝ × ℝ) := nativeSquarePlanarPlacementCovarianceAtRatio D a j χ ψ
            (fun _ => 0) (fun _ => x) d e h k
          (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0) *
            ‖C z x - C z' x‖ₑ) ≤
              ENNReal.ofReal (B * r^((d h).length + (e k).length) / r * ‖z-z'‖) := by
  obtain ⟨B, κ₀, hB, hκ₀, hLine⟩ := selectedOrdinary_planarCoordinate_weightedMass_sub_le P
  let C₀ := s.val / (4 * (1+b*s.val))
  let K := max 1 C₀⁻¹
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity [s.property, P.hb]
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨(s.val/2) * K^4 * B, κ₀, by positivity [s.property], hκ₀, ?_⟩
  intro i j z z' D r hz hz' κ hκ hcap q χ ψ d e h k hn C
  by_cases hColor : χ h = ψ k
  · let Q := packet7C3Parameters D
    let c := packet7InitialRadius D
    let σ := c/2
    let w : ℤˣ := if χ h then 1 else -1
    let u := (d h).count 0 + (e k).count 0
    let v := (d h).count 1 + (e k).count 1
    let n := (d h).length + (e k).length
    have huv : u+v = n := by
      dsimp only [u, v, n]
      have h₁ := list_count_fin_two (d h)
      have h₂ := list_count_fin_two (e k)
      omega
    have hr : 0 < r := by dsimp [r]; positivity
    have hwidth : C₀ ≤ σ ∧ σ ≤ 1/2 :=
      (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
    have hσ : 0 < σ := hC₀.trans_le hwidth.1
    have hσK : σ⁻¹ ≤ K := (inv_le_inv₀ hσ hC₀).mpr hwidth.1 |>.trans (le_max_right _ _)
    have hDstar : D.shell.dStar.val = s.val/2 :=
      congrArg (fun a => a.val/2) (P.chart i.1 i.2).1
    have hσΔ : σ * Q.sqrtDisc = s.val/2 := by
      dsimp only [σ, c, packet7InitialRadius]
      rw [hDstar, ← packet7C3_discriminant_eq]
      change (2*(s.val/2)/Q.sqrtDisc/2) * Q.sqrtDisc = s.val/2
      field_simp [Q.sqrtDisc_pos.ne']
    let P₀ := Q.sqrtDisc / σ * (σ⁻¹)^n
    have hP₀ : 0 ≤ P₀ := by positivity [Q.sqrtDisc_pos]
    let f (a : ℂ) (x : ℝ × ℝ) := shellMultiPartial
      (shellInverseFourierInterpolation (Q.shellMultiplier c j a w)) (u,v) x
    let F (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ ((r*σ) • x) 0) *
      ‖f z x - f z' x‖ₑ
    have hF : Measurable F := by
      have hf {a : ℂ} (ha : ‖a‖ ≤ 1/4) : Continuous (f a) := by
        have hm := Q.contDiff_shellMultiplier c (packet7InitialRadius_pos D) j
          (ha.trans_lt (by norm_num)) w
        have hc := Q.hasCompactSupport_shellMultiplier c (packet7InitialRadius_pos D) j a w
        unfold f
        simp_rw [shellInverseFourierInterpolation_multiPartial hm hc u v]
        exact continuous_shellInverseFourierInterpolation
          ((infraredMomentumPower_contDiff u v).continuous.mul hm.continuous) hc.mul_left
      have hw : Measurable (fun x : ℝ × ℝ => ENNReal.ofReal
          (referenceUV_steinerEdgeWeight κ ((r*σ) • x) 0)) := by
        unfold referenceUV_steinerEdgeWeight
        fun_prop
      exact hw.mul ((hf hz).sub (hf hz')).enorm.measurable
    have hMap : Measure.map ((σ⁻¹ : ℝ) • ·) (volume : Measure (ℝ × ℝ)) =
        ENNReal.ofReal (σ^2) • volume := by
      rw [Measure.map_addHaar_smul _ (inv_ne_zero hσ.ne'), Module.finrank_prod,
        Module.finrank_self, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg σ)]
    have hLineF : (∫⁻ x, F x) ≤ ENNReal.ofReal (B * r^n / r * ‖z-z'‖) := by
      have ht : r*σ ≤ r := mul_le_of_le_one_right hr.le (by linarith [hwidth.2])
      simpa only [F, f, huv] using hLine i j z z' hz hz' w u v (huv.trans_le hn) κ (r*σ)
        hκ hcap (by positivity) ht
    calc
      _ = ENNReal.ofReal P₀ * (∫⁻ x : ℝ × ℝ, F (σ⁻¹ • x)) := by
        have hF' : Measurable (fun x : ℝ × ℝ => F (σ⁻¹ • x)) := hF.comp (by fun_prop)
        rw [← lintegral_const_mul _ hF']
        apply lintegral_congr
        intro x
        have hCoeff (a : ℂ) : C a x = planeLineConst D (d h) (e k) * f a (σ⁻¹ • x) := by
          simp only [C, nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply,
            ite_eq_left hColor, sub_zero]
          rfl
        have hNorm : ‖planeLineConst D (d h) (e k)‖ = P₀ := by
          change ‖(-(Q.sqrtDisc : ℂ) / (σ : ℂ)) *
            (((σ : ℂ)⁻¹)^n * (-1 : ℂ)^(d h).length)‖ = P₀
          simp [P₀, norm_div, norm_pow, abs_of_pos hσ, abs_of_pos Q.sqrtDisc_pos, Complex.norm_of_nonneg Q.sqrtDisc_pos.le,
            Complex.norm_of_nonneg hσ.le]
        have hDisp : (r*σ) • ((σ⁻¹ : ℝ) • x) = r • x := by
          rw [smul_smul, mul_inv_cancel_right₀ hσ.ne']
        rw [hCoeff, hCoeff, ← mul_sub, enorm_mul, ← ofReal_norm, hNorm]
        simp only [F, hDisp]
        ac_rfl
      _ = ENNReal.ofReal (P₀ * σ^2) * ∫⁻ x, F x := by
        rw [← lintegral_map hF (by fun_prop), hMap, lintegral_smul_measure, smul_eq_mul,
          ← mul_assoc, ← ENNReal.ofReal_mul hP₀]
      _ ≤ _ := by
        refine (mul_le_mul' le_rfl hLineF).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hP : P₀ * σ^2 = (s.val/2) * (σ⁻¹)^n := by
          dsimp only [P₀]
          rw [← hσΔ]
          field_simp
        rw [hP]
        have hPow : (σ⁻¹)^n ≤ K^4 :=
          (pow_le_pow_left₀ (by positivity) hσK _).trans (pow_le_pow_right₀ hK hn)
        calc
          _ ≤ ((s.val/2) * K^4) * (B * r^n / r * ‖z-z'‖) := by
            gcongr
            exact (half_pos s.property).le
          _ = _ := by ring
  · simp [C, nativeSquarePlanarPlacementCovarianceAtRatio, hColor]

end TiltedIsing.Impl.Reference.Packet7R1
