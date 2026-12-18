-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredConnected
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse
import all TiltedIsing.Impl.Reference.SelectedCenteredReadout
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Cauchy limit of the connected centered readout -/

public section

open Filter MeasureTheory Complex Set
open scoped ENNReal Topology Real

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

private theorem tendsto_deriv_of_bounded_circle {R B : ℝ} (hR : 0 < R)
    {F : ℝ → ℂ → ℂ} {f : ℂ → ℂ}
    (hDiff : ∀ᶠ L in atTop, DiffContOnCl ℂ (F L) (Metric.ball 0 R))
    (hbound : ∀ᶠ L in atTop, ∀ z ∈ Metric.sphere 0 R, ‖F L z‖ ≤ B)
    (hlim : ∀ z ∈ Metric.sphere 0 R, Tendsto (fun L => F L z) atTop (𝓝 (f z))) :
    ∃ v, Tendsto (fun L => deriv (F L) 0) atTop (𝓝 v) ∧ ‖v‖ ≤ B / R := by
  let J (F : ℂ → ℂ) (z : ℂ) := (1 / z ^ 2) • F z
  let K : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let μ := volume.restrict (Icc (0 : ℝ) (2 * Real.pi))
  let G (F : ℂ → ℂ) (θ : ℝ) := deriv (circleMap 0 R) θ • J F (circleMap 0 R θ)
  have hs (θ : ℝ) : circleMap 0 R θ ∈ Metric.sphere 0 R :=
    circleMap_mem_sphere _ hR.le θ
  have hC : ∀ᶠ L in atTop, circleIntegral (J (F L)) 0 R = K * deriv (F L) 0 :=
    hDiff.mono fun L hL => by
      simpa only [J, K, sub_zero, smul_eq_mul] using hL.deriv_eq_smul_circleIntegral hR
  have hGmeas : ∀ᶠ L in atTop, AEStronglyMeasurable (G (F L)) μ := by
    filter_upwards [hDiff] with L hL
    have hf : Continuous (fun θ => F L (circleMap 0 R θ)) :=
      hL.continuousOn_ball.comp_continuous (continuous_circleMap 0 R)
        (fun θ => Metric.sphere_subset_closedBall (hs θ))
    have hn (θ : ℝ) : circleMap 0 R θ ≠ 0 := by
      intro h
      have hm := Metric.mem_sphere.mp (hs θ)
      rw [h, dist_self] at hm
      exact hR.ne' hm.symm
    have hJ : Continuous (fun θ => (1 : ℂ) / (circleMap 0 R θ) ^ 2) :=
      continuous_const.div ((continuous_circleMap _ _).pow _) (fun θ => pow_ne_zero _ (hn θ))
    have hderiv : Continuous (fun θ => deriv (circleMap 0 R) θ) := by
      simp only [deriv_circleMap]
      exact (continuous_circleMap _ _).mul continuous_const
    exact (hderiv.smul (hJ.smul hf)).aestronglyMeasurable
  have hGbound : ∀ᶠ L in atTop, ∀ᵐ θ ∂μ, ‖G (F L) θ‖ ≤ B / R := by
    filter_upwards [hbound] with L hL
    apply ae_of_all
    intro θ
    simp only [G, J, deriv_circleMap, norm_smul, norm_mul, norm_div, norm_one, norm_pow,
      norm_circleMap_zero, abs_of_pos hR, Complex.norm_I, mul_one]
    calc
      _ ≤ R * (1 / R ^ 2 * B) := by gcongr; exact hL _ (hs θ)
      _ = _ := by field_simp
  have hGlim : Tendsto (fun L => circleIntegral (J (F L)) 0 R) atTop
      (𝓝 (circleIntegral (J f) 0 R)) := by
    simp only [circleIntegral_def_Icc]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B / R) hGmeas hGbound
    · letI circleMeasureFinite : IsFiniteMeasure μ :=
        ⟨by simpa only [μ, Measure.restrict_apply_univ] using
          (measure_Icc_lt_top (μ := (volume : Measure ℝ)) (a := 0) (b := 2 * Real.pi))⟩
      exact integrable_const _
    · exact ae_of_all _ fun θ =>
        ((hlim _ (hs θ)).const_smul (1 / (circleMap 0 R θ) ^ 2 : ℂ)).const_smul
          (deriv (circleMap 0 R) θ)
  have hK : K ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hv : Tendsto (fun L => deriv (F L) 0) atTop
      (𝓝 (K⁻¹ * circleIntegral (J f) 0 R)) := by
    refine (hGlim.const_mul K⁻¹).congr' ?_
    filter_upwards [hC] with L hL
    rw [hL, ← mul_assoc, inv_mul_cancel₀ hK, one_mul]
  refine ⟨_, hv, le_of_tendsto hv.norm ?_⟩
  filter_upwards [hDiff, hbound] with L hD hB
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hD hB

/-- The selected centered density readout, on specified depths of a common complex disc and
with the finite subtraction on the same native run (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] def SelectedCenteredReadoutOn
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (depths : Set ℕ) : Prop :=
  ∃ d A κ : ℝ, 0 < d ∧ 0 < A ∧ 0 < κ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) (j : ℕ) (g : ℂ),
      j ∈ depths → ‖g‖ < d → ∀ x : (ℝ × ℝ) × (ℝ × ℝ),
      let D := packet7C3SelectedChart P i
      let r := ((2 : ℝ)^j)⁻¹
      let X L := nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1)
      let V L := X L - (nativeOutgoingProbe D g w L j (X L)) • nativeSourceUnit D g w L j
      ∃ v : ℂ, Tendsto (fun L : ℝ => nativeOutgoingProbe D g w L (j+1)
          (nativeInteractionInsertion D g L j (V L))) atTop (𝓝 v) ∧
        ‖v‖ₑ ≤ ENNReal.ofReal (A * ‖g‖ * r * (‖x.1‖ + ‖x.2‖)) *
          continuumSourceJetWeight κ r x

/-- A bound on the connected difference coefficients and their signed
limits on a circle suffice for the centered readout at each selected
chart. No uniform convergence of the finite readouts in the pencil
parameter is needed. The vacuum series is used only to normalize the
finite readout, so it requires summability at each finite period. -/
theorem selectedCenteredReadoutOn_of_connected_limits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (depths : Set ℕ) {d A κ : ℝ}
    (hd : 0 < d) (hA : 0 < A) (hκ : 0 < κ)
    (hdiv : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (g : ℂ),
      j ∈ depths → ‖g‖ < d →
        nativeDivisor (packet7C3SelectedChart P i) g j ≠ 0 ∧
          nativeDivisor (packet7C3SelectedChart P i) g (j+1) ≠ 0)
    (hseries : ∀ (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) (j : ℕ)
      (g : ℂ), j ∈ depths → ‖g‖ < d → ∀ (x : (ℝ × ℝ) × (ℝ × ℝ)), x ≠ 0 →
      let D := packet7C3SelectedChart P i
      let r := ((2 : ℝ)^j)⁻¹
      let R := ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ r x).toReal)⁻¹
      let U L τ := nativeCenteredLogCoefficient D g w L j x τ
      let q L τ n := nativeOutgoingProbe D g w L (j+1) (U L τ n)
      let a L τ n := q L τ n - q L 0 n
      ∃ B : ℕ → ℝ, Summable B ∧ (∑' n, B n) ≤ A * ‖g‖ * r ∧
        (∀ᶠ L : ℝ in atTop,
          (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
            packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0) ∧
          (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
          (∀ τ ∈ Metric.closedBall 0 R, Summable (fun n => ‖scalarPart (U L τ n)‖) ∧
            Summable (fun n => ‖q L τ n‖)) ∧
          ∀ τ ∈ Metric.sphere 0 R, ∀ n, ‖a L τ n‖ ≤ B n) ∧
        ∀ τ ∈ Metric.sphere 0 R, ∀ n, ∃ c,
          Tendsto (fun L : ℝ => a L τ n) atTop (𝓝 c)) :
    SelectedCenteredReadoutOn P depths := by
  refine ⟨d, A, κ, hd, hA, hκ, ?_⟩
  intro i w j g hj hg x D r X V
  obtain ⟨hdiv', hdivNext⟩ := hdiv i j g hj hg
  by_cases hx : x = 0
  · subst x
    refine ⟨0, tendsto_const_nhds.congr' ?_, by simp⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D] with L hL hn
    rw [show nativeInteractionInsertion D g L j (V L) = 0 from
      nativeInteractionInsertion_centeredDiagonal_eq_zero D g w hL j hn hdiv' 0, map_zero]
  let K := continuumSourceJetWeight κ r x
  let F L := nativeCenteredOrdinaryReadout D g w L j x
  let Z (L : ℝ) (τ : ℂ) := F L τ - F L 0
  let M := (‖x.1‖ + ‖x.2‖) * K.toReal
  let R := M⁻¹
  have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hM : 0 < M := by
    refine mul_pos ?_ (ENNReal.toReal_pos ?_ hK)
    · apply lt_of_le_of_ne (by positivity)
      intro h
      exact hx (Prod.ext
        (norm_eq_zero.mp (by linarith [norm_nonneg x.1, norm_nonneg x.2]))
        (norm_eq_zero.mp (by linarith [norm_nonneg x.1, norm_nonneg x.2])))
    · exact (zero_lt_one.trans_le (one_le_continuumSourceJetWeight hκ.le r x)).ne'
  have hR : 0 < R := inv_pos.mpr hM
  let U L τ := nativeCenteredLogCoefficient D g w L j x τ
  let q L τ n := nativeOutgoingProbe D g w L (j+1) (U L τ n)
  let a L τ n := q L τ n - q L 0 n
  obtain ⟨B, hB, hmass, hfinite, hlimit⟩ := hseries i w j g hj hg x hx
  have hfinite' : ∀ᶠ L in atTop,
      (∀ τ ∈ Metric.closedBall 0 R,
        scalarPart (nativeCenteredOrdinaryWeight D g w L j x τ) ≠ 0 ∧
          F L τ = ∑' n, q L τ n ∧ Summable (fun n => q L τ n)) ∧
      ∀ τ ∈ Metric.sphere 0 R, ∀ n, ‖a L τ n‖ ≤ B n := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D, hfinite] with L hL hn H
    refine ⟨?_, H.2.2.2⟩
    intro τ hτ
    obtain ⟨hv, hq⟩ := H.2.2.1 τ hτ
    exact (nativeCenteredOrdinaryReadout_of_connected_summable D g w hL j hn
      hdivNext H.1 H.2.1 x τ hv hq).imp_right fun he => ⟨he, hq.of_norm⟩
  have hDiff : ∀ᶠ L in atTop, DiffContOnCl ℂ (Z L) (Metric.ball 0 R) := by
    filter_upwards [hfinite'] with L hL
    have h := differentiableOn_nativeCenteredOrdinaryReadout_of_vacuum D g w L j x
      (fun τ hτ => (hL.1 τ hτ).1)
    exact (h.diffContOnCl_ball (fun _ ht => ht)).sub diffContOnCl_const
  have hrow : ∀ᶠ L in atTop, ∀ τ ∈ Metric.sphere 0 R,
      Z L τ = ∑' n, a L τ n := by
    filter_upwards [hfinite'] with L hL τ hτ
    obtain ⟨_, h₁, hs₁⟩ := hL.1 τ (Metric.sphere_subset_closedBall hτ)
    obtain ⟨_, h₀, hs₀⟩ := hL.1 0 (Metric.mem_closedBall_self hR.le)
    exact (congrArg₂ (· - ·) h₁ h₀).trans (hs₁.tsum_sub hs₀).symm
  have hbound : ∀ᶠ L in atTop, ∀ τ ∈ Metric.sphere 0 R, ‖Z L τ‖ ≤ A * ‖g‖ * r := by
    filter_upwards [hfinite', hrow] with L hL hEq τ hτ
    have hdom (n : ℕ) : ‖a L τ n‖ ≤ B n := hL.2 τ hτ n
    have hs := hB.of_nonneg_of_le (fun n => norm_nonneg (a L τ n)) hdom
    rw [hEq τ hτ]
    exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hdom hB).trans hmass)
  have hlim : ∃ f : ℂ → ℂ, ∀ τ ∈ Metric.sphere 0 R,
      Tendsto (fun L => Z L τ) atTop (𝓝 (f τ)) := by
    have hlim' (τ : ℂ) (hτ : τ ∈ Metric.sphere 0 R) :
        ∃ v, Tendsto (fun L => Z L τ) atTop (𝓝 v) := by
      choose b hb using hlimit τ hτ
      refine ⟨∑' n, b n, (tendsto_tsum_of_dominated_convergence hB hb ?_).congr' ?_⟩
      · exact hfinite'.mono fun L hL n => hL.2 τ hτ n
      · exact hrow.mono fun L hL => (hL τ hτ).symm
    classical
    exact ⟨fun τ => if hτ : τ ∈ Metric.sphere 0 R then Classical.choose (hlim' τ hτ) else 0,
      fun τ hτ => by simpa only [dite_eq_left hτ] using Classical.choose_spec (hlim' τ hτ)⟩
  obtain ⟨f, hf⟩ := hlim
  obtain ⟨v, hv, hnorm⟩ := tendsto_deriv_of_bounded_circle hR hDiff hbound hf
  have hactual : ∀ᶠ L : ℝ in atTop,
      deriv (Z L) 0 = nativeOutgoingProbe D g w L (j+1) (nativeInteractionInsertion D g L j (V L)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D, hfinite']
      with L hL hn h
    have hvac := (h.1 0 (Metric.mem_closedBall_self hR.le)).1
    rw [nativeCenteredOrdinaryWeight_zero] at hvac
    exact ((hasDerivAt_nativeCenteredOrdinaryReadout D g w hL j hn hdiv' hvac x).sub_const _).deriv
  refine ⟨v, hv.congr' hactual, ?_⟩
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hnorm).trans_eq ?_
  rw [show A * ‖g‖ * r / R = (A * ‖g‖ * r * (‖x.1‖ + ‖x.2‖)) * K.toReal by
    dsimp [R, M]; rw [div_inv_eq_mul]; ring, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hK]

/-- The connected limit criterion at every receiving depth. -/
theorem selectedCenteredReadout_of_connected_limits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) {d A κ : ℝ}
    (hd : 0 < d) (hA : 0 < A) (hκ : 0 < κ)
    (hdiv : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (g : ℂ),
      ‖g‖ < d → nativeDivisor (packet7C3SelectedChart P i) g j ≠ 0)
    (hseries : ∀ (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) (j : ℕ)
      (g : ℂ), ‖g‖ < d → ∀ (x : (ℝ × ℝ) × (ℝ × ℝ)), x ≠ 0 →
      let D := packet7C3SelectedChart P i
      let r := ((2 : ℝ)^j)⁻¹
      let R := ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ r x).toReal)⁻¹
      let U L τ := nativeCenteredLogCoefficient D g w L j x τ
      let q L τ n := nativeOutgoingProbe D g w L (j+1) (U L τ n)
      let a L τ n := q L τ n - q L 0 n
      ∃ B : ℕ → ℝ, Summable B ∧ (∑' n, B n) ≤ A * ‖g‖ * r ∧
        (∀ᶠ L : ℝ in atTop,
          (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
            packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0) ∧
          (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
          (∀ τ ∈ Metric.closedBall 0 R, Summable (fun n => ‖scalarPart (U L τ n)‖) ∧
            Summable (fun n => ‖q L τ n‖)) ∧
          ∀ τ ∈ Metric.sphere 0 R, ∀ n, ‖a L τ n‖ ≤ B n) ∧
        ∀ τ ∈ Metric.sphere 0 R, ∀ n, ∃ c,
          Tendsto (fun L : ℝ => a L τ n) atTop (𝓝 c)) :
    SelectedCenteredReadoutTarget P := by
  obtain ⟨δ, C, k, hδ, hC, hk, H⟩ :=
    selectedCenteredReadoutOn_of_connected_limits P Set.univ hd hA hκ
      (fun i j g _ hg => ⟨hdiv i j g hg, hdiv i (j+1) g hg⟩)
      (fun i w j g _ => hseries i w j g)
  exact ⟨δ, C, k, hδ, hC, hk, fun i w j g => H i w j g (Set.mem_univ j)⟩

end TiltedIsing.Impl.Reference.Packet7R1
