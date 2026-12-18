-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedMovingRatioWickEntry
public import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import all TiltedIsing.Impl.Reference.LabelledTorusDomination
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import Mathlib.Tactic

/-! # Torus spanning-line domination at a prescribed incoming ratio -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open Filter MeasureTheory Metric
open scoped ENNReal Topology BigOperators

/-- The torus spanning-line envelope is shared by every incoming ratio in
the guarded disc, with the same scale factor and allowed Steiner weights. -/
theorem selectedOrdinaryLabelledPlacement_torusDomination_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let r := ((2 : ℝ)^j)⁻¹
        ∀ n : ℕ, n ≤ 4 →
        ∃ G : ℝ × ℝ → ℝ, Continuous G ∧ (∀ x, 0 ≤ G x) ∧
          (∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
            (∫⁻ x, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0) *
              ENNReal.ofReal (G x)) ≤ ENNReal.ofReal (B * r^n / r)) ∧
          ∀ {L : ℝ}, 1 ≤ r * L → ∀ (z : ℂ), ‖z‖ ≤ 1/2 →
            ∀ {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ)
            (d e : Fin q → List (Fin 2)) (h k : Fin q),
            (d h).length + (e k).length = n →
            v k - u h ∈ Metric.closedBall (0 : ℝ × ℝ) ((c/2)*L/2) →
            let P := packet7C3Parameters D
            let σ := c/2
            let a : ℂ := (Real.sqrt (σ^3 * P.sqrtDisc) : ℂ)⁻¹
            let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
            ‖∑ l, nativeOrdinaryOccurrenceJet c L (σ*L) a (χ h,true) ((d h).map E)
                    (u h) (phiIdx l false) * P.shellCovariance c L j z l *
                  nativeOrdinaryOccurrenceJet c L (σ*L) a (ψ k,false) ((e k).map E)
                    (v k) (phiIdx l true)‖ ≤
              G (v k - u h) := by
  obtain ⟨M, δ, hM, hδ, H⟩ := selectedOrdinary_torusCoordinate_domination P
  obtain ⟨I, hI, hmass⟩ := weightedShellMass_of_decay hδ
  let C₀ := s.val / (4 * (1+b*s.val))
  let K := max 1 C₀⁻¹
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity [s.property, P.hb]
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨(s.val/2) * K^6 * M * I, δ/4, by positivity [s.property], by positivity, ?_⟩
  intro i j D c r n hn
  let Q := packet7C3Parameters D
  let σ := c/2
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
  let G : ℝ × ℝ → ℝ := fun x =>
    p * (M * r^(1+n)) * Real.exp (-(3 * δ / 4) * √(r * ‖σ⁻¹ • x‖))
  have hG0 (x : ℝ × ℝ) : 0 ≤ G x := by dsimp only [G]; positivity
  refine ⟨G, by dsimp only [G]; fun_prop, hG0, ?_, ?_⟩
  · intro κ hκ hκ₀
    -- the cell coordinate is at least twice the physical one
    have hdec (x : ℝ × ℝ) : ENNReal.ofReal (G x) ≤
        ENNReal.ofReal (p * (M * r^(1+n)) * Real.exp (-δ * √((9/8 * r) * ‖x‖))) := by
      apply ENNReal.ofReal_le_ofReal
      dsimp only [G]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have h2 : 2 * ‖x‖ ≤ ‖σ⁻¹ • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hσ).le]
        have : 2 ≤ σ⁻¹ := by
          rw [le_inv_comm₀ (by norm_num) hσ]; linarith [hwidth.2]
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      have hs1 : √((9/8 * r) * ‖x‖) = 3/4 * √(2 * r * ‖x‖) := by
        rw [show (9/8 * r) * ‖x‖ = (3/4)^2 * (2 * r * ‖x‖) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have hs2 : √(2 * r * ‖x‖) ≤ √(r * ‖σ⁻¹ • x‖) := by
        apply Real.sqrt_le_sqrt
        nlinarith
      rw [hs1]
      nlinarith
    have hm := hmass (s := 9/8 * r) (A := p * (M * r^(1+n))) (κ := κ) (t := r)
      (by positivity) (by positivity) hκ hκ₀ hr.le (by linarith)
      (fun x => ENNReal.ofReal (G x)) hdec
    refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
    -- constants
    have hpK : p ≤ (s.val/2) * K^6 := by
      have hΔ : Q.sqrtDisc / σ = (s.val/2) * (σ⁻¹)^2 := by
        rw [← hσΔ]; field_simp
      have h1 : (σ⁻¹)^2 ≤ K^2 := pow_le_pow_left₀ (by positivity) hσK _
      have h2 : (σ⁻¹)^n ≤ K^4 :=
        (pow_le_pow_left₀ (by positivity) hσK _).trans (pow_le_pow_right₀ hK hn)
      calc p = (s.val/2) * ((σ⁻¹)^2 * (σ⁻¹)^n) := by dsimp only [p]; rw [hΔ]; ring
        _ ≤ (s.val/2) * (K^2 * K^4) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity [s.property])
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (s.val/2) * K^6 := by ring
    have hr2 : p * (M * r^(1+n)) * I / (9/8 * r)^2 ≤ p * M * I * r^n / r := by
      rw [div_le_div_iff₀ (by positivity) hr]
      have hpos : 0 ≤ p * M * I * r^n * r^2 := by positivity
      have e1 : p * (M * r^(1+n)) * I * r = p * M * I * r^n * r^2 := by ring
      have e2 : p * M * I * r^n * (9/8 * r)^2 = 81/64 * (p * M * I * r^n * r^2) := by ring
      rw [e1, e2]
      linarith
    refine hr2.trans ?_
    apply div_le_div_of_nonneg_right _ hr.le
    have : 0 ≤ M * I * r^n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hpK this]
  · intro L hrL z hz q χ ψ u v d e h k hlen hball P' s' a E
    have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hr.le
    have he := nativeOrdinaryOccurrenceJet_contract_units_atRatio D z hL j
      (χ h) (ψ k) (u h) (v k) (d h) (e k)
    dsimp only at he
    rw [he]
    split
    · rename_i hχ
      let A := (d h).count 0 + (e k).count 0
      let B' := (d h).count 1 + (e k).count 1
      have hOrder : A + B' = n := by
        dsimp only [A, B']
        have h1 := count_coordinates_eq (d h)
        have h2 := count_coordinates_eq (e k)
        omega
      set y := σ⁻¹ • (v k - u h) with hy
      have hxn : ‖v k - u h‖ ≤ σ * L / 2 := by
        have := mem_closedBall_zero_iff.mp hball
        simpa only [σ, mul_div_assoc] using this
      have hcoord (t : ℝ) (ht : |t| ≤ ‖v k - u h‖) : |σ⁻¹ * t| ≤ L / 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hσ), inv_mul_le_iff₀ hσ]
        linarith
      have hy1 : |y.1| ≤ L / 2 := hcoord _ (by
        simpa only [Real.norm_eq_abs] using norm_fst_le (v k - u h))
      have hy2 : |y.2| ≤ L / 2 := hcoord _ (by
        simpa only [Real.norm_eq_abs] using norm_snd_le (v k - u h))
      have hT : ‖absorbedTorusShellCoordinate Q c L j z
          (if χ h then 1 else -1) A B' y‖ ≤
            M * r^(1+n) * Real.exp (-(3 * δ / 4) * √(r * ‖y‖)) := by
        have := (H i j z hz (if χ h then 1 else -1) A B'
          (by omega)).2 hrL y hy1 hy2
        rw [hOrder] at this
        exact this
      rw [norm_mul, norm_mul, norm_mul]
      have hn1 : ‖(-(Q.sqrtDisc : ℂ) / (σ : ℂ))‖ = Q.sqrtDisc / σ := by
        rw [norm_div, norm_neg, Complex.norm_of_nonneg Q.sqrtDisc_pos.le,
          Complex.norm_of_nonneg hσ.le]
      have hn2 : ‖((σ : ℂ)⁻¹)^((d h).length + (e k).length)‖ = (σ⁻¹)^n := by
        rw [norm_pow, norm_inv, Complex.norm_of_nonneg hσ.le, hlen]
      have hn3 : ‖(-1 : ℂ)^(d h).length‖ = 1 := by simp
      rw [hn1, hn2, hn3, mul_one]
      change Q.sqrtDisc / σ * (σ⁻¹)^n * ‖absorbedTorusShellCoordinate Q c L j
          z (if χ h then 1 else -1) A B' y‖ ≤
        p * (M * r^(1+n)) * Real.exp (-(3 * δ / 4) * √(r * ‖y‖))
      calc _ = p * ‖absorbedTorusShellCoordinate Q c L j
            z (if χ h then 1 else -1) A B' y‖ := by
            dsimp only [p]
        _ ≤ p * (M * r^(1+n) * Real.exp (-(3 * δ / 4) * √(r * ‖y‖))) :=
            mul_le_mul_of_nonneg_left hT hp
        _ = _ := by ring
    · rw [norm_zero]
      exact hG0 _

end TiltedIsing.Impl.Reference.Packet7R1
