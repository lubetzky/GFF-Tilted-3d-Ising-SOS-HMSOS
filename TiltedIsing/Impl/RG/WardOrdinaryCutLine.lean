-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledTorusDomination
import all TiltedIsing.Impl.Reference.LabelledTorusDomination
import TiltedIsing.Impl.RG.ShortMemorySpatialMoments
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 Packet7R1 GMT20Parameters

/-- The weighted differentiated line at a prescribed displacement has
the pointwise shell price. The two missing powers of the inverse
radius distinguish this price from the integrated spanning line. -/
theorem selectedWardOrdinaryCutLine_weighted_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ {L : ℝ}, 1 ≤ R*L → ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ)
          (d e : Fin q → List (Fin 2)) (h k : Fin q),
          (d h).length + (e k).length ≤ 4 →
          v k - u h ∈ Metric.closedBall (0 : ℝ × ℝ) ((c/2)*L/2) →
          referenceUV_steinerEdgeWeight κ (R • (v k - u h)) 0 *
            ‖nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e h k‖ ≤
              B * R^(1 + ((d h).length + (e k).length)) := by
  obtain ⟨M, δ, hM, hδ, hDom⟩ := selectedOrdinary_torusCoordinate_domination P
  obtain ⟨K, hK, hPoly⟩ := shortMemory_polynomial_le_stretched_exp (δ/4) (by positivity)
  let C₀ := s.val / (4*(1+b*s.val))
  let J := max 1 C₀⁻¹
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity [s.property, P.hb]
  have hJ : 1 ≤ J := le_max_left _ _
  have hJpos : 0 < J := zero_lt_one.trans_le hJ
  refine ⟨(s.val/2)*J^6*M*K, δ/4, by positivity [s.property], by positivity, ?_⟩
  intro i g j D c R hz L hrL κ hκ hκ₀ q χ ψ u v d e h k hOrder hball
  let Q := packet7C3Parameters D
  let σ := c/2
  let S := v k - u h
  let n := (d h).length + (e k).length
  have hn : n ≤ 4 := hOrder
  have hR : 0 < R := by dsimp only [R]; positivity
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  have hwidth : C₀ ≤ σ ∧ σ ≤ 1/2 :=
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hσ : 0 < σ := hC₀.trans_le hwidth.1
  have hσJ : σ⁻¹ ≤ J := (inv_le_inv₀ hσ hC₀).mpr hwidth.1 |>.trans (le_max_right _ _)
  have hDstar : D.shell.dStar.val = s.val/2 :=
    congrArg (fun a => a.val/2) (P.chart i.1 i.2).1
  have hσΔ : σ * Q.sqrtDisc = s.val/2 := by
    dsimp only [σ, c, packet7InitialRadius]
    rw [hDstar, ← packet7C3_discriminant_eq]
    change (2*(s.val/2)/Q.sqrtDisc/2) * Q.sqrtDisc = s.val/2
    field_simp [Q.sqrtDisc_pos.ne']
  have hConst : Q.sqrtDisc / σ * (σ⁻¹)^n ≤ (s.val/2)*J^6 := by
    have hΔ : Q.sqrtDisc / σ = (s.val/2) * (σ⁻¹)^2 := by
      rw [← hσΔ]; field_simp
    rw [hΔ, mul_assoc, show J^6 = J^2 * J^4 by ring]
    have h₁ : (σ⁻¹)^2 ≤ J^2 := pow_le_pow_left₀ (by positivity) hσJ _
    have h₂ : (σ⁻¹)^n ≤ J^4 :=
      (pow_le_pow_left₀ (by positivity) hσJ _).trans (pow_le_pow_right₀ hJ hn)
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) (by positivity))
      (by positivity [s.property])
  have he := nativeOrdinaryOccurrenceJet_contract_units D g hL j
    (χ h) (ψ k) (u h) (v k) (d h) (e k)
  change nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e h k = _ at he
  rw [he]
  split
  · let a := (d h).count 0 + (e k).count 0
    let b' := (d h).count 1 + (e k).count 1
    have hab : a+b' = n := by
      dsimp only [a, b', n]
      have h₁ := count_coordinates_eq (d h)
      have h₂ := count_coordinates_eq (e k)
      omega
    let y := σ⁻¹ • S
    have hS : ‖S‖ ≤ σ*L/2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hball
    have hcoord (t : ℝ) (ht : |t| ≤ ‖S‖) : |σ⁻¹*t| ≤ L/2 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hσ), inv_mul_le_iff₀ hσ]
      linarith
    have hy₁ : |y.1| ≤ L/2 := hcoord _ (by simpa only [Real.norm_eq_abs] using norm_fst_le S)
    have hy₂ : |y.2| ≤ L/2 := hcoord _ (by simpa only [Real.norm_eq_abs] using norm_snd_le S)
    have hyS : ‖S‖ ≤ ‖y‖ := by
      rw [show ‖y‖ = σ⁻¹ * ‖S‖ from
        norm_smul σ⁻¹ S |>.trans (by rw [Real.norm_of_nonneg (inv_pos.mpr hσ).le])]
      exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hσ).mpr (by linarith [hwidth.2]))
    let t := R*‖S‖
    have ht : 0 ≤ t := by dsimp only [t]; positivity
    have hT := (hDom i j (nativeStepRatio D g j) hz (if χ h then 1 else -1)
      a b' (hab ▸ hn)).2 hrL y hy₁ hy₂
    rw [hab] at hT
    have hT' := hT.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hyS hR.le)) (by linarith)))
      (by positivity : 0 ≤ M*R^(1+n)))
    have hn₁ : ‖(-(Q.sqrtDisc : ℂ) / (σ : ℂ))‖ = Q.sqrtDisc / σ := by
      rw [norm_div, norm_neg, Complex.norm_of_nonneg Q.sqrtDisc_pos.le,
        Complex.norm_of_nonneg hσ.le]
    have hn₂ : ‖((σ : ℂ)⁻¹)^n‖ = (σ⁻¹)^n := by
      rw [norm_pow, norm_inv, Complex.norm_of_nonneg hσ.le]
    have hn₃ : ‖(-1 : ℂ)^(d h).length‖ = 1 := by simp
    rw [norm_mul, norm_mul, norm_mul, hn₁, hn₂, hn₃, mul_one]
    change referenceUV_steinerEdgeWeight κ (R • S) 0 *
      (Q.sqrtDisc / σ * (σ⁻¹)^n * ‖absorbedTorusShellCoordinate Q c L j
        (nativeStepRatio D g j) (if χ h then 1 else -1) a b' y‖) ≤ _
    have hW : referenceUV_steinerEdgeWeight κ (R • S) 0 =
        (1+t)^2 * Real.exp (2*κ*Real.sqrt t) := by
      rw [referenceUV_steinerEdgeWeight, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le]
    have hExp : Real.exp (δ/4 * Real.sqrt t) * Real.exp (2*κ*Real.sqrt t) *
        Real.exp (-(3*δ/4) * Real.sqrt t) ≤ 1 := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
      linarith [mul_le_mul_of_nonneg_right hκ₀ (Real.sqrt_nonneg t)]
    rw [hW]
    calc
      _ ≤ ((K * Real.exp (δ/4 * Real.sqrt t)) * Real.exp (2*κ*Real.sqrt t)) *
          (((s.val/2)*J^6) * (M*R^(1+n) * Real.exp (-(3*δ/4)*Real.sqrt t))) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_right (hPoly t ht) (Real.exp_pos _).le)
          (mul_le_mul hConst hT' (norm_nonneg _) (by positivity [s.property]))
          (by positivity [Q.sqrtDisc_pos]) (by positivity)
      _ = ((s.val/2)*J^6*M*K*R^(1+n)) *
          (Real.exp (δ/4 * Real.sqrt t) * Real.exp (2*κ*Real.sqrt t) *
            Real.exp (-(3*δ/4) * Real.sqrt t)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hExp (by positivity [s.property])).trans_eq (mul_one _)
  · rw [norm_zero, mul_zero]
    exact mul_nonneg (by positivity [s.property]) (pow_nonneg hR.le _)

end TiltedIsing.Impl.RG.Weak51.WardMerger
