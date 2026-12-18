-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLineJets
public import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import TiltedIsing.Impl.Reference.NativeUVInputC3Statement
import TiltedIsing.Impl.Reference.ContinuumParameterScaling
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import all TiltedIsing.Impl.Reference.ContinuumTorusLine
import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling
import Mathlib.Tactic

/-! # Common line budgets for the selected ordinary flow -/

public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters

private theorem coordinate_change_parameters (P Q : GMT20Parameters)
    (hχ : P.chi = Q.chi) {c : ℝ} (hc : 0 < c)
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2) (w : ℤˣ) (a b : ℕ) (x : ℝ × ℝ) :
    shellMultiPartial (shellInverseFourierInterpolation (P.shellMultiplier c j z w)) (a,b) x =
      ((c^(1+(a+b)) * Q.sqrtDisc / P.sqrtDisc : ℝ) : ℂ) *
        shellMultiPartial (shellInverseFourierInterpolation (Q.shellMultiplier 1 j z w))
          (a,b) (c • x) := by
  have hz' : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  let d : ℂ := (Q.sqrtDisc / P.sqrtDisc : ℝ)
  have hh (q : ℝ × ℝ) : P.shellMultiplier c j z w (c • q) =
      (c : ℂ)⁻¹ * d * Q.shellMultiplier 1 j z w q := by
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have h := congrArg ((c : ℂ)⁻¹ * ·) (absorbedShellMultiplier_change_parameters P Q hχ hc j z w q)
    simpa only [← mul_assoc, inv_mul_cancel₀ hc', one_mul, d] using h
  rw [shellInverseFourierInterpolation_multiPartial (P.contDiff_shellMultiplier c hc j hz' w)
      (P.hasCompactSupport_shellMultiplier c hc j z w),
    shellInverseFourierInterpolation_multiPartial (Q.contDiff_shellMultiplier 1 zero_lt_one j hz' w)
      (Q.hasCompactSupport_shellMultiplier 1 zero_lt_one j z w),
    shellInverseFourierInterpolation_momentum_rescale _ c hc]
  simp_rw [hh, show ∀ q : ℝ × ℝ, infraredMomentumPower a b q *
      ((c : ℂ)⁻¹ * d * Q.shellMultiplier 1 j z w q) =
        ((c : ℂ)⁻¹ * d) *
          (infraredMomentumPower a b q * Q.shellMultiplier 1 j z w q) from fun q => by ring,
    shellInverseFourierInterpolation_const_mul]
  push_cast
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  simp only [d, Complex.ofReal_div, pow_add, pow_one]
  field_simp

/-- Over the selected C.3 member, all charts use one mass and spatial
weight bound for a fixed derivative order on a signed spanning line.
The physical finite periods and the selected absorbing ratios enter
after these constants, as required in the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem selectedOrdinary_coordinateWeightedMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) (u v : ℕ) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (w : ℤˣ) (κ t : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        0 ≤ t → let r := ((2 : ℝ)^j)⁻¹
        t ≤ r →
        (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
          ‖shellMultiPartial (shellInverseFourierInterpolation (Q.shellMultiplier c j z w))
            (u,v) x‖ₑ) ≤ ENNReal.ofReal (B * r^(u+v) / r) ∧
        ∀ L [Fact (0 < L)],
        (∫⁻ x, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
            (t • referenceUV_squareCellLift L x) 0) *
          ‖absorbedTorusShellCoordinate Q c L j z w u v (referenceUV_squareCellLift L x)‖ₑ) ≤
          ENNReal.ofReal (B * r^(u+v) / r) := by
  obtain ⟨A, d, hA, hd, H⟩ :=
    absorbedPlanarShell_coordinateDecay nativeUVC3Parameters (c := 1) zero_lt_one u v
  let c₀ := s.val / (4 * (1+b*s.val))
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity [P.hb, s.property]
  let a := d * Real.sqrt c₀
  have ha : 0 < a := mul_pos hd (Real.sqrt_pos.mpr hc₀)
  let M := nativeUVC3Parameters.sqrtDisc / s.val * A
  have hM : 0 < M := mul_pos (div_pos nativeUVC3Parameters.sqrtDisc_pos s.property) hA
  obtain ⟨I, hI, hmass⟩ := weightedShellMass_of_decay ha
  refine ⟨M * I, a/4, mul_pos hM hI, by positivity, ?_⟩
  intro i D Q c j z hz w κ t hκ hκcap ht r htr
  have hr : 0 < r := by dsimp only [r]; positivity
  have hcI : c/2 ∈ Set.Icc c₀ (1/2) :=
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hc₁ : c ≤ 1 := by linarith only [hcI.2]
  have hcc : c₀ ≤ c := by linarith only [hcI.1, hc₀]
  have hc : 0 < c := hc₀.trans_le hcc
  have hΔ := packet7C3SelectedChart_sqrtDisc_ge P i
  have hf (x : ℝ × ℝ) : ‖shellMultiPartial
      (shellInverseFourierInterpolation (Q.shellMultiplier c j z w)) (u,v) x‖ ≤
      M * r^(1+(u+v)) * Real.exp (-a * √(r * ‖x‖)) := by
    rw [coordinate_change_parameters Q nativeUVC3Parameters rfl hc j z hz w u v,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity [Q.sqrtDisc_pos,
        nativeUVC3Parameters.sqrtDisc_pos])]
    have hscale : √(c₀) * √(r * ‖x‖) ≤ √(r * ‖c • x‖) := by
      rw [← Real.sqrt_mul hc₀.le, norm_smul, Real.norm_of_nonneg hc.le]
      apply Real.sqrt_le_sqrt
      calc
        c₀ * (r * ‖x‖) ≤ c * (r * ‖x‖) := mul_le_mul_of_nonneg_right hcc (by positivity)
        _ = r * (c * ‖x‖) := by ring
    have he := Real.exp_le_exp.mpr
      (show -d * √(r * ‖c • x‖) ≤ -a * √(r * ‖x‖) by
        dsimp only [a]
        linarith only [mul_le_mul_of_nonneg_left hscale hd.le])
    have hcoeff : c^(1+(u+v)) * nativeUVC3Parameters.sqrtDisc / Q.sqrtDisc ≤
        nativeUVC3Parameters.sqrtDisc / s.val := by
      refine (div_le_div_of_nonneg_right
        (mul_le_of_le_one_left nativeUVC3Parameters.sqrtDisc_pos.le (pow_le_one₀ hc.le hc₁))
        Q.sqrtDisc_pos.le).trans ?_
      exact div_le_div_of_nonneg_left nativeUVC3Parameters.sqrtDisc_pos.le s.property hΔ
    calc
      _ ≤ (nativeUVC3Parameters.sqrtDisc / s.val) *
          (A * r^(1+(u+v)) * Real.exp (-a * √(r * ‖x‖))) :=
        mul_le_mul hcoeff ((H j z hz w (c • x)).trans
          (mul_le_mul_of_nonneg_left he (mul_nonneg hA.le (pow_nonneg hr.le _))))
          (norm_nonneg _) (by positivity [nativeUVC3Parameters.sqrtDisc_pos, s.property])
      _ = _ := by dsimp only [M]; ring
  have hPlane := hmass hr (mul_nonneg hM.le (pow_nonneg hr.le (1+(u+v)))) hκ hκcap ht htr
    (fun x => ‖shellMultiPartial (shellInverseFourierInterpolation (Q.shellMultiplier c j z w))
      (u,v) x‖ₑ) (fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hf x))
  have hP : _ ≤ ENNReal.ofReal (M * I * r^(u+v) / r) := hPlane.trans_eq (by
    congr 1
    rw [pow_add, pow_one]
    field_simp [hr.ne'])
  exact ⟨hP, fun L _ => (absorbedTorusShell_coordinateWeightedMass_le_planar
    Q hc u v j z hz w L κ t hκ).trans hP⟩

/-- Any prescribed finite range of endpoint derivatives shares one
spatial exponent and one spanning-line constant over the member.
Order four covers a line differentiated twice at each endpoint. -/
theorem selectedOrdinary_coordinateWeightedMass_upTo
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) (N : ℕ) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (w : ℤˣ) (κ t : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        0 ≤ t → let r := ((2 : ℝ)^j)⁻¹
        t ≤ r → ∀ u v : ℕ, u+v ≤ N →
        (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
          ‖shellMultiPartial (shellInverseFourierInterpolation (Q.shellMultiplier c j z w))
            (u,v) x‖ₑ) ≤ ENNReal.ofReal (B * r^(u+v) / r) ∧
        ∀ L [Fact (0 < L)],
        (∫⁻ x, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
            (t • referenceUV_squareCellLift L x) 0) *
          ‖absorbedTorusShellCoordinate Q c L j z w u v (referenceUV_squareCellLift L x)‖ₑ) ≤
          ENNReal.ofReal (B * r^(u+v) / r) := by
  classical
  let I := Fin (N+1) × Fin (N+1)
  choose B κ hB hκ H using
    (fun k : I => selectedOrdinary_coordinateWeightedMass P k.1.val k.2.val)
  let S : Finset I := Finset.univ
  let hS : S.Nonempty := Finset.univ_nonempty
  let C := S.sup' hS B
  let θ := S.inf' hS κ
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' hS κ
  have hC (k : I) : B k ≤ C := Finset.le_sup' (f := B) (Finset.mem_univ k)
  have hθ (k : I) : θ ≤ κ k := Finset.inf'_le _ (Finset.mem_univ k)
  refine ⟨C, θ, (hB k₀).trans_le (hC k₀), ?_, ?_⟩
  · change 0 < S.inf' hS κ
    rw [hk₀]
    exact hκ k₀
  intro i D Q c j z hz w a t ha hat ht r htr u v huv
  let k : I := (⟨u, by omega⟩, ⟨v, by omega⟩)
  obtain ⟨hPlanar, hTorus⟩ := H k i j z hz w a t ha (hat.trans (hθ k)) ht htr
  have hM : ENNReal.ofReal (B k * r^(u+v) / r) ≤ ENNReal.ofReal (C * r^(u+v) / r) := by
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hC k) (by positivity))
      (by dsimp only [r]; positivity)
  exact ⟨hPlanar.trans hM, fun L _ => (hTorus L).trans hM⟩

end TiltedIsing.Impl.Reference.Packet7R1
