-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryReflection
public import TiltedIsing.Impl.Reference.C3QuarticPreparedSelectedShell
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadout
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPreparedSlope
import all TiltedIsing.Impl.Reference.SelectedOrdinaryDepthTwoKinetic
import Mathlib.Tactic

/-! # Quadratic affine readout after kinetic subtraction on the selected run -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

private theorem finiteNu_eq_zero_of_quarterTurn {c L : ℝ}
    (V : Alg (irDim c L)) (w : ℤˣ)
    (h : ∀ n, twoPointKernel c L V (nativeQuarterTurn n) w =
      (Complex.I * ((w : ℤ) : ℂ)) * twoPointKernel c L V n w) :
    (finiteLocalValues c L V).nu w = 0 := by
  have hcycle (n : ℤ × ℤ) :
      twoPointKernel c L V (nativeQuarterTurn (nativeQuarterTurn n)) w =
        -twoPointKernel c L V n w := by
    rw [h (nativeQuarterTurn n), h n, ← mul_assoc]
    have hphase : (Complex.I * ((w : ℤ) : ℂ)) * (Complex.I * ((w : ℤ) : ℂ)) = -1 := by
      rcases Int.units_eq_one_or w with rfl | rfl <;> norm_num [Complex.I_mul_I]
    rw [hphase, neg_one_mul]
  have hfirst := hcycle (0, 0)
  have hsecond := hcycle (-1, 0)
  norm_num [nativeQuarterTurn] at hfirst hsecond
  simp only [finiteLocalValues]
  linear_combination (hfirst + hsecond) / 4

private theorem nativeShellInput_finiteNu_eq_zero_of_quarterTurn
    (Q : GMT20Parameters) {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (hsize : 2 * Real.pi / c ≤ L) (z : ℂ) (V : Alg (irDim c L)) (w : ℤˣ)
    (hrot : ∀ n, twoPointKernel c L V (nativeQuarterTurn n) w =
      (Complex.I * ((w : ℤ) : ℂ)) * twoPointKernel c L V n w) :
    (finiteLocalValues c L (gmt20NativeShellInput Q c L z V)).nu w = 0 := by
  have hcorner := minimalModes_mem_lowShellModes_of_dyadic_size c hc hL 0
    (by simpa using hsize)
  have h00 := (hcorner (0,0) (by simp)).choose
  have h10 := (hcorner (-1,0) (by simp)).choose
  have h01 := (hcorner (0,-1) (by simp)).choose
  have h11 := (hcorner (-1,-1) (by simp)).choose
  have hraw := finiteNu_eq_zero_of_quarterTurn V w hrot
  simp only [finiteLocalValues] at hraw ⊢
  rw [prepared_twoPointKernel Q hL z V h00 w, prepared_twoPointKernel Q hL z V h10 w,
    prepared_twoPointKernel Q hL z V h01 w, prepared_twoPointKernel Q hL z V h11 w]
  simp only [adaptedMode, Int.cast_zero, Int.cast_neg, Int.cast_one]
  push_cast
  linear_combination ((1 + z)⁻¹ : ℂ) * hraw

/-- The actual prepared native quadratic mass is zero at every receiving
depth and every sufficiently large finite period on a common complex disc.
The signed half-turn cancels the original constant term, and the kinetic
subtraction is linear in momentum. -/
theorem selectedNativePreparedNu_eq_zero
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      ∀ (L : ℝ), 0 < L → 1 ≤ (c/2)*L → 2 * Real.pi / c ≤ L →
        ∀ (j : ℕ) (w : ℤˣ), let z := nativeStepRatio D g j
          let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j L
          (finiteLocalValues c L (gmt20NativeShellInput Q c L z V)).nu w = 0 := by
  obtain ⟨d, hd, H⟩ := nativeSelectedPotential_quarterTurn P
  refine ⟨d, hd, ?_⟩
  intro i g hg D Q c L hL hside hsize j w z V
  have hc := packet7Radius_pos D
  have hrot := H i g hg L hL hside j
  exact nativeShellInput_finiteNu_eq_zero_of_quarterTurn Q hc hL hsize z V w
    (fun n => twoPointKernel_eq_phase_of_momentumAction nativeQuarterTurnPerm
      (nativeQuarterTurn_mem_irModes hc hL) (Equiv.refl ℤˣ)
      (fun w => Complex.I * ((w : ℤ) : ℂ)) V hrot n w)

/-- At any depth admitting the signed raw kinetic limit, the whole
prepared quadratic affine readout tends to zero. The ratio is the
actual selected ratio and absorbs the single independent slope. -/
theorem selectedNativePreparedJet_tendsto_zero_of_rawLimit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      ∀ (j : ℕ) {v : ℂ},
        let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j
        Tendsto (fun L => nativeKineticTestTwo c L (V L)) atTop (𝓝 v) →
        ∀ w : ℤˣ,
          let X L := gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V L)
          Tendsto (fun L => ((finiteLocalValues c L (X L)).nu w,
            (finiteLocalValues c L (X L)).grad w)) atTop (𝓝 (0, (0, 0))) := by
  obtain ⟨dN, hdN, HN⟩ := selectedNativePreparedNu_eq_zero P
  obtain ⟨dG, hdG, HG⟩ := selectedNativePreparedGrad_eq P
  refine ⟨min dN dG, lt_min hdN hdG, ?_⟩
  intro i g hg D Q c j v V hV w X
  let G (L : ℝ) := (finiteLocalValues c L (X L)).grad
  have hplus : Tendsto (fun L => (G L 1).2) atTop (𝓝 0) :=
    nativeShellInput_preparedGradTwo_tendsto_zero_of_rawLimit D g j
      (by simpa only [nativeKineticTestTwo_eq_grad] using hV)
  have hhalf : 0 < c/2 := half_pos (packet7Radius_pos D)
  have hjet : ∀ᶠ L in atTop, ((finiteLocalValues c L (X L)).nu w, G L w) =
      (0, (-Complex.I * (G L 1).2, ((w : ℤ) : ℂ) * (G L 1).2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (c/2)⁻¹,
      eventually_ge_atTop (2 * Real.pi / c)] with L hL hside hsize
    have hT : 1 ≤ (c/2)*L := by rwa [← div_le_iff₀' hhalf, one_div]
    exact Prod.ext (HN i g (hg.trans_le (min_le_left _ _)) L hL hT hsize j w)
      (HG i g (hg.trans_le (min_le_right _ _)) L hL hT hsize j w)
  have hlim := (tendsto_const_nhds (x := (0 : ℂ))).prodMk_nhds
    ((hplus.const_mul (-Complex.I)).prodMk_nhds (hplus.const_mul (((w : ℤ) : ℂ))))
  simpa only [mul_zero] using hlim.congr' (hjet.mono fun _ h => h.symm)

/-- The full quadratic affine readout of the actual depth-two input
vanishes in the plane, using the kinetic limit of the signed depth-one
ordinary family. -/
theorem selectedNativeSecondInput_preparedJet_tendsto_zero
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      ∀ w : ℤˣ,
        let X L := gmt20NativeShellInput Q c L (nativeStepRatio D g 2)
          (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 2 L)
        Tendsto (fun L => ((finiteLocalValues c L (X L)).nu w,
          (finiteLocalValues c L (X L)).grad w)) atTop (𝓝 (0, (0, 0))) := by
  obtain ⟨dJ, hdJ, HJ⟩ := selectedNativePreparedJet_tendsto_zero_of_rawLimit P
  obtain ⟨dK, _, hdK, _, HK⟩ := selectedNativeSecondSuccessor_kinetic_limit P
  refine ⟨min dJ dK, lt_min hdJ hdK, ?_⟩
  intro i g hg
  obtain ⟨_, _, _, v, hv⟩ := HK i g (hg.trans_le (min_le_right _ _))
  exact HJ i g (hg.trans_le (min_le_left _ _)) 2 hv

/-- On the actual selected run with convergent raw local values and a
nonzero field divisor, the limiting local quadratic part is exactly the
kinetic polynomial. At every period the prepared input is the normalized
local quartic plus the field-rescaled signed Taylor remainder. -/
theorem selectedNativePrepared_eq_quartic_add_trimmed_of_localValuesConverge
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      ∀ j : ℕ,
        let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j
        let a := limitLocalValues c V
        let z := nativeStepRatio D g j
        LocalValuesConverge c V → 1 + z ≠ 0 →
        ∀ L : ℝ, gmt20NativeShellInput Q c L z (V L) =
          (a.quartic / (1+z)^2) • localQuartic c L +
            rescaleEven (1+z)⁻¹ (V L - localValuesPolynomial c L a) := by
  obtain ⟨d, hd, H⟩ := selectedNativePreparedJet_tendsto_zero_of_rawLimit P
  refine ⟨d, hd, ?_⟩
  intro i g hg D Q c j V a z hV hz L
  have hzEq : Q.scalarRatio a = z := rfl
  let X (L : ℝ) := gmt20NativeShellInput Q c L z (V L)
  let b := limitLocalValues c X
  obtain ⟨v, hv⟩ := hV.2.2.1 (1 : ℤˣ)
  have hv' : Tendsto (fun L => nativeKineticTestTwo c L (V L)) atTop (𝓝 v) := by
    simpa only [nativeKineticTestTwo_eq_grad] using hv
  obtain ⟨_, hν, h₁, h₂, _, _⟩ :=
    packet7C3Prepared_limitLocalValues_of_converge Q c (packet7Radius_pos D) V hV
  have hzero (w : ℤˣ) :
      b.nu w = 0 ∧ (b.grad w).1 = 0 ∧ (b.grad w).2 = 0 := by
    have hw := H i g hg j hv' w
    have hgrad := continuous_snd.continuousAt.tendsto.comp hw
    exact ⟨(continuous_fst.continuousAt.tendsto.comp hw).limUnder_eq,
      (continuous_fst.continuousAt.tendsto.comp hgrad).limUnder_eq,
      (continuous_snd.continuousAt.tendsto.comp hgrad).limUnder_eq⟩
  have hmass : a.nu = 0 := by
    funext w
    exact (div_eq_zero_iff.mp ((hν w).symm.trans (hzero w).1)).resolve_right hz
  have hgrad : a.grad = fun w : ℤˣ => (z * Complex.I * Q.sqrtDisc,
      -z * ((w : ℤ) : ℂ) * Q.sqrtDisc) := by
    funext w
    apply Prod.ext
    · exact sub_eq_zero.mp ((div_eq_zero_iff.mp ((h₁ w).symm.trans (hzero w).2.1)).resolve_right hz)
    · have he := (div_eq_zero_iff.mp ((h₂ w).symm.trans (hzero w).2.2)).resolve_right hz
      change (a.grad w).2 + z * ((w : ℤ) : ℂ) * Q.sqrtDisc = 0 at he
      linear_combination he
  have hsub : a.grad - (fun w : ℤˣ => (z * Complex.I * Q.sqrtDisc,
      -z * ((w : ℤ) : ℂ) * Q.sqrtDisc)) = 0 := by
    rw [← hgrad, sub_self]
  have hs := packet7C3Prepared_eq_localAndRemainder Q c L (V L) a
  dsimp only at hs
  rw [hzEq, hmass, hsub] at hs
  have hk : localQuadratic c L 0 0 = 0 := by
    unfold localQuadratic
    simp
  simpa only [hk, smul_zero, add_zero] using hs

end TiltedIsing.Impl.Reference.Packet7R1
