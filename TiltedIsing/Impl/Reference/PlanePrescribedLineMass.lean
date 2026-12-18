-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedDilation
import TiltedIsing.Impl.Reference.LabelledTorusDomination
import TiltedIsing.Impl.Reference.PlaneWickTerm
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import Mathlib.Tactic

/-! # Differentiated plane lines at a prescribed incoming ratio -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory GMT20Parameters
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open scoped ENNReal

/-- The placed covariance is measurable in the two endpoint tuples
at every guarded prescribed ratio. -/
theorem measurable_nativeSquarePlanarPlacementCovarianceAtRatio
    (D : AdaptedInfraredCutoffData) (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1)
    {q : ℕ} (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)) :
    Measurable (fun p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ) =>
      nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ p.1 p.2 d e) := by
  apply Measurable.of_eval
  intro h
  apply Measurable.of_eval
  intro k
  by_cases he : χ h = ψ k
  · let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let w : ℤˣ := if χ h then 1 else -1
    let a := (d h).count 0 + (e k).count 0
    let b := (d h).count 1 + (e k).count 1
    have hm := P.contDiff_shellMultiplier c (packet7InitialRadius_pos D) j hz w
    have hc := P.hasCompactSupport_shellMultiplier c (packet7InitialRadius_pos D) j z w
    have hline : Continuous (fun x => shellMultiPartial
        (shellInverseFourierInterpolation (P.shellMultiplier c j z w)) (a,b) x) := by
      simp_rw [shellInverseFourierInterpolation_multiPartial hm hc a b]
      exact continuous_shellInverseFourierInterpolation
        ((infraredMomentumPower_contDiff a b).continuous.mul hm.continuous) hc.mul_left
    simp only [nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply, ite_eq_left he]
    exact measurable_const.mul (hline.measurable.comp (by fun_prop))
  · simp only [nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply, ite_eq_right he]
    exact measurable_const

/-- The selected line budget survives freezing the ratio independently
of the running history, with constants uniform in the chart and depth. -/
theorem selectedPositionPlaneLineAtRatio_weightedMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (z : ℂ),
        let D := packet7C3SelectedChart P i
        let r := ((2 : ℝ)^j)⁻¹
        ‖z‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
        ∀ {q : ℕ} (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
          (h k : Fin q), (d h).length + (e k).length ≤ 4 →
          (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0) *
            ‖nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ
              (fun _ => 0) (fun _ => x) d e h k‖ₑ) ≤
              ENNReal.ofReal (B * r^((d h).length + (e k).length) / r) := by
  obtain ⟨M, δ, hM, hδ, H⟩ := selectedOrdinary_torusCoordinate_domination P
  obtain ⟨I, hI, hmass⟩ := weightedShellMass_of_decay hδ
  let C₀ := s.val / (4 * (1+b*s.val))
  let K := max 1 C₀⁻¹
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity [s.property, P.hb]
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨(s.val/2) * K^6 * M * I, δ/4, by positivity [s.property], by positivity, ?_⟩
  intro i j z D r hz κ hκ hκ₀ q χ ψ d e h k hn
  let Q := packet7C3Parameters D
  let c := packet7InitialRadius D
  let σ := c/2
  let n := (d h).length + (e k).length
  have hr : 0 < r := by dsimp only [r]; positivity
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
  let p : ℝ := Q.sqrtDisc / σ * (σ⁻¹)^n
  have hp : 0 ≤ p := by positivity [Q.sqrtDisc_pos]
  have hpK : p ≤ (s.val/2) * K^6 := by
    have hΔ : Q.sqrtDisc / σ = (s.val/2) * (σ⁻¹)^2 := by
      rw [← hσΔ]; field_simp
    have h1 : (σ⁻¹)^2 ≤ K^2 := pow_le_pow_left₀ (by positivity) hσK _
    have h2 : (σ⁻¹)^n ≤ K^4 :=
      (pow_le_pow_left₀ (by positivity) hσK _).trans (pow_le_pow_right₀ hK hn)
    calc p = (s.val/2) * ((σ⁻¹)^2 * (σ⁻¹)^n) := by dsimp only [p]; rw [hΔ]; ring
      _ ≤ (s.val/2) * (K^2 * K^4) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
          (by positivity [s.property])
      _ = (s.val/2) * K^6 := by ring
  let C (x : ℝ × ℝ) := nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ
    (fun _ => 0) (fun _ => x) d e h k
  change (∫⁻ x, _ * ‖C x‖ₑ) ≤ _
  refine (hmass hr (show 0 ≤ p * (M * r^(1+n)) by positivity)
    hκ hκ₀ hr.le le_rfl (fun x => ‖C x‖ₑ) ?_).trans ?_
  · intro x
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    unfold C nativeSquarePlanarPlacementCovarianceAtRatio
    simp only [Matrix.of_apply, sub_zero]
    split
    · let a := (d h).count 0 + (e k).count 0
      let b := (d h).count 1 + (e k).count 1
      have hab : a + b = n := by
        dsimp only [a, b, n]
        rw [← list_count_fin_two (d h), ← list_count_fin_two (e k)]
        omega
      have hLine := (H i j z hz (if χ h then 1 else -1) a b (hab.trans_le hn)).1 (σ⁻¹ • x)
      rw [hab] at hLine
      have hdisp : ‖x‖ ≤ ‖σ⁻¹ • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hσ).le]
        exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hσ).mpr (by linarith [hwidth.2]))
      have hexp : Real.exp (-δ * √(r * ‖σ⁻¹ • x‖)) ≤ Real.exp (-δ * √(r * ‖x‖)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdisp hr.le)) (neg_nonpos.mpr hδ.le))
      simp only [norm_mul, norm_div, norm_neg, norm_pow, norm_inv, norm_neg, norm_one,
        one_pow, mul_one]
      rw [Complex.norm_of_nonneg Q.sqrtDisc_pos.le, Complex.norm_of_nonneg hσ.le]
      calc
        _ = p * ‖shellMultiPartial (shellInverseFourierInterpolation
            (Q.shellMultiplier c j z (if χ h then 1 else -1))) (a,b) (σ⁻¹ • x)‖ := by
          dsimp only [p, Q, c, σ, n, a, b]
        _ ≤ p * (M * r^(1+n) * Real.exp (-δ * √(r * ‖x‖))) :=
          mul_le_mul_of_nonneg_left (hLine.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) hp
        _ = _ := by ring
    · rw [norm_zero]
      positivity
  · apply ENNReal.ofReal_le_ofReal
    calc
      p * (M * r^(1+n)) * I / r^2 = (p * M * I) * r^n / r := by
        rw [pow_add, pow_one]
        field_simp
      _ ≤ _ :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpK hM.le) hI.le)
            (by positivity)) hr.le

end TiltedIsing.Impl.Reference.Packet7R1
