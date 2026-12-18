-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardDifferentiatedWinding
public import TiltedIsing.Impl.Reference.SquareChartPlacementLimit
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import Mathlib.Tactic

/-! # Winding of the signed native square-chart covariance -/

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- On the short part of a square-chart placement the actual signed
covariance has a uniform torus-to-plane error. The derivative scaling
includes the physical probe normalization on both endpoints. -/
theorem selectedWardSquarePlacement_winding_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ (L : ℝ), 1 ≤ R*L →
        ∀ {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ)
          (d e : Fin q → List (Fin 2)) (h k : Fin q),
          (d h).length + (e k).length ≤ 4 →
          ‖(packet7InitialRadius D / 2)⁻¹ • (v k-u h)‖ ≤ L/4 →
          ‖nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e h k -
            nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e h k‖ ≤
            C * R^(1+((d h).length + (e k).length)) * Real.exp (-a * Real.sqrt (R*L)) := by
  obtain ⟨M, a, hM, ha, hLine⟩ := selectedWardDifferentiatedLine_winding_le P
  let C₀ := s.val / (4 * (1 + b*s.val))
  let K := max 1 C₀⁻¹
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity [s.property, P.hb]
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨((s.val/2)*K^6)*M, a, by positivity [s.property], ha, ?_⟩
  intro i g j D R hz L hrL q χ ψ u v d e h k hDeg hx
  let Q := packet7C3Parameters D
  let c := packet7InitialRadius D
  let σ := c/2
  let n := (d h).length + (e k).length
  let p := (-(Q.sqrtDisc : ℂ) / (σ : ℂ)) * (((σ : ℂ)⁻¹)^n * (-1 : ℂ)^(d h).length)
  have hwidth : C₀ ≤ σ := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.1
  have hσ : 0 < σ := hC₀.trans_le hwidth
  have hσK : σ⁻¹ ≤ K :=
    ((inv_le_inv₀ hσ hC₀).mpr hwidth).trans (le_max_right _ _)
  have hDstar : D.shell.dStar.val = s.val/2 :=
    congrArg (fun a => a.val/2) (P.chart i.1 i.2).1
  have hσΔ : σ * Q.sqrtDisc = s.val/2 := by
    dsimp only [σ, c, packet7InitialRadius]
    rw [hDstar, ← packet7C3_discriminant_eq]
    change (2*(s.val/2)/Q.sqrtDisc/2) * Q.sqrtDisc = s.val/2
    field_simp [Q.sqrtDisc_pos.ne']
  have hp : ‖p‖ ≤ (s.val/2)*K^6 := by
    dsimp only [p]
    rw [norm_mul, norm_div, norm_neg, Complex.norm_real, Complex.norm_real, norm_mul, norm_pow,
      norm_pow, norm_neg, norm_one, one_pow, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg Q.sqrtDisc_pos.le, Real.norm_of_nonneg hσ.le]
    have hΔ : Q.sqrtDisc / σ = (s.val/2) * (σ⁻¹)^2 := by
      rw [← hσΔ]
      field_simp
    rw [hΔ, mul_assoc, ← pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity [s.property])
    exact (pow_le_pow_left₀ (by positivity) hσK _).trans
      (pow_le_pow_right₀ hK (by dsimp only [n]; omega))
  have hR : 0 < R := by dsimp only [R]; positivity
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  let A := (d h).count 0 + (e k).count 0
  let B := (d h).count 1 + (e k).count 1
  have hCount (l : List (Fin 2)) : l.count 0 + l.count 1 = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => fin_cases a <;> simp [List.count_cons] <;> omega
  have hAB : A+B = n := by
    dsimp only [A, B, n]
    have hd := hCount (d h)
    have he := hCount (e k)
    omega
  have hT := nativeOrdinaryOccurrenceJet_contract_units D g hL j (χ h) (ψ k) (u h) (v k) (d h) (e k)
  change nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e h k = _ at hT
  rw [hT]
  by_cases hχ : χ h = ψ k
  · simp only [nativeSquarePlanarPlacementCovariance, Matrix.of_apply, hχ, ite_true]
    rw [← hχ]
    change ‖p * absorbedTorusShellCoordinate Q c L j (nativeStepRatio D g j) (if χ h then 1 else -1)
        A B (σ⁻¹ • (v k-u h)) -
      p * shellMultiPartial (shellInverseFourierInterpolation
       (Q.shellMultiplier c j (nativeStepRatio D g j) (if χ h then 1 else -1)))
       (A,B) (σ⁻¹ • (v k-u h))‖ ≤ _
    rw [← mul_sub, norm_mul]
    have hb := hLine i g j hz L hrL A B (by simpa only [hAB] using hDeg) (if χ h then 1 else -1) _ hx
    rw [hAB] at hb
    exact (mul_le_mul hp hb (norm_nonneg _) (by positivity [s.property])).trans_eq (by ring)
  · simp only [nativeSquarePlanarPlacementCovariance, Matrix.of_apply, hχ, ite_false, sub_self, norm_zero]
    positivity [s.property]

end TiltedIsing.Impl.RG.Weak51.WardMerger
