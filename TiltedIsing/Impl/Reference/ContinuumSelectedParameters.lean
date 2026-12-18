-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SelectedFamily
public import TiltedIsing.Impl.Reference.ContinuumParameterScaling
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import TiltedIsing.Impl.Reference.NativeUVInputC3Statement
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformWitness
import Mathlib.Tactic

/-! # Planar line envelopes on the selected charts -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open scoped ENNReal

private theorem localRadius_le_half (B : ShellDispersionData) (w : Fin 2) :
    shellLocalRadius B w ≤ 1 / 2 := by
  have hpos := shellLocalRadius_pos B w
  unfold shellLocalRadius at *
  have hnonempty : (shellLocalRadiusSet B w).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty, zero_div] at hpos
    exact (lt_irrefl 0) hpos
  exact div_le_div_of_nonneg_right (csSup_le hnonempty fun _ hr => hr.2) (by norm_num)

private theorem oriented_det_eq_abs (D : AdaptedInfraredCutoffData) :
    (referenceLatticeOrientedMatrix D).det = |(referenceLatticeAdaptedMatrix D).det| := by
  unfold referenceLatticeOrientedMatrix referenceLatticeOriented
  split_ifs with h
  · exact (abs_of_pos h).symm
  · rw [referenceLatticeAdaptedMatrix_flavorExchange_det, abs_of_nonpos (le_of_not_gt h)]

/-- The outer chart margin supplies a positive lower bound for the
discriminant factor in the oriented reference coordinates. In particular
the bound uses the prescribed common outer radius before choosing a weight
or a dressed parameter (the proof of Proposition 5.50 [`thm:sharp-source-flow`]). -/
theorem dStar_le_packet7C3_sqrtDisc (D : AdaptedInfraredCutoffData) :
    D.shell.dStar.val ≤ (packet7C3Parameters D).sqrtDisc := by
  let s := D.shell.dStar.val
  let A := referenceLatticeAdaptedMatrix D
  let L := D.A.symm.toContinuousLinearMap
  let N := referenceLatticeMatrixOfLinear L
  let M := ‖L‖
  have hs : 0 < s := D.shell.dStar.property
  have hnorm : s * M ≤ 1 / 4 := by
    have h := D.adapted_chart_margin.trans_le
      ((min_le_left _ _).trans (localRadius_le_half D.shell.toShellDispersionData 0))
    change 2 * s * M < 1 / 2 at h
    nlinarith
  have hN : |N.det| ≤ 2 * M ^ 2 := by
    have h₀ : ‖L (1, 0)‖ ≤ M := by
      simpa [M, Prod.norm_def] using L.le_opNorm (1, 0)
    have h₁ : ‖L (0, 1)‖ ≤ M := by
      simpa [M, Prod.norm_def] using L.le_opNorm (0, 1)
    have hentry (i j : Fin 2) : |N i j| ≤ M := by
      fin_cases i <;> fin_cases j
      · exact (norm_fst_le _).trans h₀
      · exact (norm_fst_le _).trans h₁
      · exact (norm_snd_le _).trans h₀
      · exact (norm_snd_le _).trans h₁
    rw [Matrix.det_fin_two]
    calc
      _ ≤ |N 0 0| * |N 1 1| + |N 0 1| * |N 1 0| := by
        simpa only [abs_mul] using abs_sub (N 0 0 * N 1 1) (N 0 1 * N 1 0)
      _ ≤ M * M + M * M :=
        add_le_add (mul_le_mul (hentry 0 0) (hentry 1 1) (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul (hentry 0 1) (hentry 1 0) (abs_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hdet : A.det * N.det = 1 := by
    rw [← Matrix.det_mul, show A * N = 1 from ?_, Matrix.det_one]
    apply referenceLatticeMatrix_ext
    intro x
    rw [referenceLatticeMatrixApply_one, ← referenceLatticeMatrixApply_mul,
      referenceLatticeMatrixOfLinear_apply, referenceLatticeAdaptedMatrix_apply]
    exact D.A.apply_symm_apply x
  have hprod : |A.det| * |N.det| = 1 := by rw [← abs_mul, hdet, abs_one]
  have hsq : s ^ 2 ≤ |A.det| := by
    calc
      s ^ 2 = |A.det| * (|N.det| * s ^ 2) := by rw [← mul_assoc, hprod, one_mul]
      _ ≤ |A.det| := by
        apply mul_le_of_le_one_right (abs_nonneg _)
        calc
          _ ≤ 2 * M ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right hN (by positivity)
          _ = 2 * (s * M) ^ 2 := by ring
          _ ≤ 2 * (1 / 4 : ℝ) ^ 2 := by
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm 2) (by norm_num)
          _ ≤ 1 := by norm_num
  change s ≤ Real.sqrt (packet7C3Parameters D).discriminant
  rw [packet7C3_discriminant_eq, oriented_det_eq_abs]
  simpa only [Real.sqrt_sq hs.le] using Real.sqrt_le_sqrt hsq

/-- The inner native chart changes the profile and the scale, so the
outer chart's determinant reserve serves all selected charts at that
outer scale (the proof of Proposition 5.50 [`thm:sharp-source-flow`]). -/
theorem packet7C3SelectedChart_sqrtDisc_ge
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) :
    s.val ≤ (packet7C3Parameters (packet7C3SelectedChart P i)).sqrtDisc := by
  let O := P.O i.1 i.2
  have h := dStar_le_packet7C3_sqrtDisc O
  rw [show O.shell.dStar = s from (P.chart i.1 i.2).1] at h
  have hA : referenceLatticeAdaptedMatrix (packet7C3SelectedChart P i) =
      referenceLatticeAdaptedMatrix O := rfl
  change s.val ≤ Real.sqrt (packet7C3Parameters O).discriminant at h
  change s.val ≤ Real.sqrt (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant
  rwa [packet7C3_discriminant_eq, oriented_det_eq_abs, hA, ← oriented_det_eq_abs, ← packet7C3_discriminant_eq]

/-- The Gaussian width after taking the native receiving radius to
two lies in an explicit positive interval over the selected member.
The upper bound on the discriminant uses the Kasteleyn gradient and
the prescribed dressed-parameter ball (Lemma 5.49 [`lem:gaussian-uv-input`]). -/
theorem packet7C3SelectedChart_gaussianWidth_mem_compact
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) :
    0 < s.val / (4 * (1 + b * s.val)) ∧
      packet7InitialRadius (packet7C3SelectedChart P i) / 2 ∈
        Set.Icc (s.val / (4 * (1 + b * s.val))) (1 / 2) := by
  let D := packet7C3SelectedChart P i
  let O := P.O i.1 i.2
  let A := referenceLatticeAdaptedMatrix D
  let Y := sourceFastSetup (P.fast i.1) i.2
  let E := physicalDispersionLinearCoefficient Y
  let M : ℝ := 1 + b * s.val
  have hs := s.property
  have hM : 0 < M := by dsimp only [M]; positivity [P.hb]
  have hnorm : ‖i.2.val.2‖ ≤ physicalChartParameterNorm i.2.val := by
    rw [Prod.norm_def, physicalChartParameterNorm]
    apply max_le
    · calc
        ‖i.2.val.2.1‖ = √(‖i.2.val.2.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖i.2.val.1‖, sq_nonneg ‖i.2.val.2.2‖])
    · calc
        ‖i.2.val.2.2‖ = √(‖i.2.val.2.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖i.2.val.1‖, sq_nonneg ‖i.2.val.2.1‖])
  have hE : ‖E‖ ≤ M := by
    change ‖bareGradientCoordinates (kasteleynBareDispersion i.1.val)
      (physicalDispersionPlusPoint Y) - i.2.val.2‖ ≤ M
    exact (norm_sub_le _ _).trans (add_le_add
      (kasteleynBareGradientCoordinates_norm_le i.1.val _) (hnorm.trans i.2.property))
  have hcoord (q : ℝ × ℝ) : O.A q = physicalDispersionCoordinateMap Y q :=
    (P.chart i.1 i.2).2.2.2.2.1 q
  have hmatrix : A = !![E.1.re, E.2.re; E.1.im, E.2.im] := by
    change referenceLatticeAdaptedMatrix O = _
    unfold referenceLatticeAdaptedMatrix
    rw [hcoord, hcoord]
    simp [physicalDispersionCoordinateMap, physicalDispersionLinearPlus, E]
  have hentry (k l : Fin 2) : |A k l| ≤ M := by
    rw [hmatrix]
    fin_cases k <;> fin_cases l
    · exact (Complex.abs_re_le_norm E.1).trans ((norm_fst_le E).trans hE)
    · exact (Complex.abs_re_le_norm E.2).trans ((norm_snd_le E).trans hE)
    · exact (Complex.abs_im_le_norm E.1).trans ((norm_fst_le E).trans hE)
    · exact (Complex.abs_im_le_norm E.2).trans ((norm_snd_le E).trans hE)
  have hdet : |A.det| ≤ (2 * M) ^ 2 := by
    rw [Matrix.det_fin_two]
    calc
      _ ≤ |A 0 0| * |A 1 1| + |A 0 1| * |A 1 0| := by
        simpa only [abs_mul] using abs_sub (A 0 0 * A 1 1) (A 0 1 * A 1 0)
      _ ≤ M * M + M * M :=
        add_le_add (mul_le_mul (hentry 0 0) (hentry 1 1) (abs_nonneg _) hM.le)
          (mul_le_mul (hentry 0 1) (hentry 1 0) (abs_nonneg _) hM.le)
      _ ≤ _ := by nlinarith [sq_nonneg M]
  let Q := packet7C3Parameters D
  have hΔ : Q.sqrtDisc ≤ 2 * M := by
    change Real.sqrt Q.discriminant ≤ 2 * M
    rw [show Q.discriminant = _ from packet7C3_discriminant_eq D, oriented_det_eq_abs]
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ 2 * M)] using Real.sqrt_le_sqrt hdet
  have hc : packet7InitialRadius D / 2 = s.val / (2 * Q.sqrtDisc) := by
    have hO : O.shell.dStar = s := (P.chart i.1 i.2).1
    have hD : D.shell.dStar.val = s.val / 2 := congrArg (fun a => a.val / 2) hO
    unfold packet7InitialRadius
    rw [hD, ← packet7C3_discriminant_eq]
    change 2 * (s.val / 2) / Q.sqrtDisc / 2 = _
    ring
  refine ⟨by positivity, ?_, ?_⟩
  · rw [hc, show 4 * (1 + b * s.val) = 2 * (2 * M) by dsimp only [M]; ring]
    exact div_le_div_of_nonneg_left hs.le (by positivity [Q.sqrtDisc_pos]) (by gcongr)
  · rw [hc, div_le_iff₀ (by positivity [Q.sqrtDisc_pos])]
    have h := packet7C3SelectedChart_sqrtDisc_ge P i
    change s.val ≤ Q.sqrtDisc at h
    linarith

/-- The absorbed planar covariance and its position derivative have common
decay envelopes on the selected charts. Both use the actual receiving shell
radius in determinant-one adapted momenta (the proof of Proposition 5.50 [`thm:sharp-source-flow`]). -/
theorem packet7C3SelectedChart_absorbedPlanarShell_decay
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}} :
    ∃ A a B d : ℝ, 0 < A ∧ 0 < a ∧ 0 < B ∧ 0 < d ∧
      ∀ (P : VacuumPacketOneMember W support s b)
        (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (z : ℂ),
        ‖z‖ ≤ 1 / 2 → ∀ (w : ℤˣ) (x : ℝ × ℝ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c * ((2 : ℝ) ^ j)⁻¹
        let G := shellInverseFourierInterpolation ((packet7C3Parameters D).shellMultiplier c j z w)
        ‖G x‖ ≤ A * t * Real.exp (-a * √(t * ‖x‖)) ∧
          ‖fderiv ℝ G x‖ ≤ B * t ^ 2 * Real.exp (-d * √(t * ‖x‖)) := by
  obtain ⟨A, a, hA, ha, hline⟩ :=
    absorbedPlanarShell_decay_uniform_of_common_profile nativeUVC3Parameters s.property
  obtain ⟨B, d, hB, hd, hderiv⟩ :=
    absorbedPlanarShell_fderiv_decay_uniform_of_common_profile nativeUVC3Parameters s.property
  refine ⟨A, a, B, d, hA, ha, hB, hd, fun P i j z hz w x => ?_⟩
  let D := packet7C3SelectedChart P i
  have hc : 0 < packet7InitialRadius D := by
    unfold packet7InitialRadius
    exact div_pos (by positivity [D.shell.dStar.property])
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hΔ := packet7C3SelectedChart_sqrtDisc_ge P i
  exact ⟨hline (packet7C3Parameters D) rfl hΔ hc j z hz w x,
    hderiv (packet7C3Parameters D) rfl hΔ hc j z hz w x⟩

/-- Choose uniform Steiner-weighted line masses before the weight,
dressed parameter and receiving shell. A spatial derivative removes
one inverse power of the actual receiving radius (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem packet7C3SelectedChart_absorbedPlanarShell_weightedMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}} :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (P : VacuumPacketOneMember W support s b)
        (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (z : ℂ),
        ‖z‖ ≤ 1 / 2 → ∀ (w : ℤˣ) (κ t : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 ≤ t →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let r := c * ((2 : ℝ) ^ j)⁻¹
        let G := shellInverseFourierInterpolation ((packet7C3Parameters D).shellMultiplier c j z w)
        t ≤ r →
        (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) * ‖G x‖ₑ) ≤
          ENNReal.ofReal (B / r) ∧
        (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
            ‖fderiv ℝ G x‖ₑ) ≤ ENNReal.ofReal B := by
  obtain ⟨A, a, C, d, hA, ha, hC, hd, hdec⟩ :=
    packet7C3SelectedChart_absorbedPlanarShell_decay (W := W) (support := support) (b := b) (s := s)
  obtain ⟨I, hI, hmass⟩ := weightedShellMass_of_decay ha
  obtain ⟨J, hJ, hderiv⟩ := weightedShellMass_of_decay hd
  let B := max (A * I) (C * J)
  refine ⟨B, min (a / 4) (d / 4), (mul_pos hA hI).trans_le (le_max_left _ _), by positivity, ?_⟩
  intro P i j z hz w κ t hκ hκ₀ ht D c r G htr
  have hr : 0 < r := by
    dsimp [r, c, packet7InitialRadius]
    exact mul_pos (div_pos (by positivity [D.shell.dStar.property])
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))) (by positivity)
  constructor
  · refine (hmass hr (show 0 ≤ A * r by positivity) hκ (hκ₀.trans (min_le_left _ _))
      ht htr _ (fun x => ?_)).trans ?_
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hdec P i j z hz w x).1
    · apply ENNReal.ofReal_le_ofReal
      rw [show A * r * I / r ^ 2 = A * I / r by field_simp]
      exact div_le_div_of_nonneg_right (le_max_left _ _) hr.le
  · refine (hderiv hr (show 0 ≤ C * r ^ 2 by positivity) hκ (hκ₀.trans (min_le_right _ _))
      ht htr _ (fun x => ?_)).trans ?_
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hdec P i j z hz w x).2
    · apply ENNReal.ofReal_le_ofReal
      rw [mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]
      exact le_max_right _ _

end TiltedIsing.Impl.Reference.Packet7R1
