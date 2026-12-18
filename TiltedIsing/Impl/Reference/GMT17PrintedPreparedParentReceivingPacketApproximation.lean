-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPacketSupport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
import TiltedIsing.Impl.RG.JetKernelPlaneWaveReconstruction
import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Approximating closed-ball plane waves by printed slow packets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG MeasureTheory Filter
open scoped ContDiff Convolution InnerProductSpace Topology

private noncomputable def packetTime (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private theorem packetTime_pos (n : ℕ) : 0 < packetTime n := by
  unfold packetTime
  positivity

private theorem packetTime_le_one (n : ℕ) : packetTime n ≤ 1 := by
  unfold packetTime
  have hn : 0 ≤ (n : ℝ) := by positivity
  exact (div_le_one (by linarith)).mpr (by linarith)

private theorem packetTime_tendsto : Tendsto packetTime atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0)
  simpa [packetTime, Function.comp_def, Nat.cast_add] using
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)

private noncomputable def packetBump (R : ℝ) (hR : 0 < R) (n : ℕ) :
    ContDiffBump (0 : Momentum) where
  rIn := packetTime n * R / 8
  rOut := packetTime n * R / 4
  rIn_pos := div_pos (mul_pos (packetTime_pos n) hR) (by norm_num)
  rIn_lt_rOut := by linarith [mul_pos (packetTime_pos n) hR]

private noncomputable def packetCenter (k : Momentum) (n : ℕ) : Momentum :=
  (1 - packetTime n) • k

private theorem packetCenter_tendsto (k : Momentum) :
    Tendsto (packetCenter k) atTop (𝓝 k) := by
  change Tendsto (fun n : ℕ => (1 - packetTime n) • k) atTop (𝓝 k)
  simpa [packetCenter] using ((tendsto_const_nhds (x := (1 : ℝ))).sub packetTime_tendsto).smul
    (tendsto_const_nhds (x := k))

private noncomputable def packetBumpDensity (R : ℝ) (hR : 0 < R) (k : Momentum) (n : ℕ)
    (p : Momentum) : ℂ :=
  ((2 * Real.pi) ^ 2 : ℝ) • ((packetBump R hR n).normed volume (packetCenter k n - p) : ℂ)

private theorem packetBumpDensity_smooth (R : ℝ) (hR : 0 < R) (k : Momentum) (n : ℕ) :
    ContDiff ℝ ∞ (packetBumpDensity R hR k n) := by
  unfold packetBumpDensity
  exact ContDiff.const_smul _ (Complex.ofRealCLM.contDiff.comp
    ((packetBump R hR n).contDiff_normed.comp (contDiff_const.sub contDiff_id)))

private theorem packetBumpDensity_supported (R : ℝ) (hR : 0 < R) (k : Momentum)
    (hk : momentumNorm k ≤ R) (n : ℕ) (p : Momentum)
    (hp : packetBumpDensity R hR k n p ≠ 0) : momentumNorm p < R := by
  let t := packetTime n
  let c := packetCenter k n
  have ht : 0 < t := packetTime_pos n
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr (packetTime_le_one n)
  have hnorm : (packetBump R hR n).normed volume (c - p) ≠ 0 := by
    intro he
    exact hp (by simp [packetBumpDensity, c, he])
  have hdist : ‖p - c‖ < t * R / 4 := by
    have hmem : c - p ∈ Function.support ((packetBump R hR n).normed volume) := hnorm
    rw [ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right, norm_sub_rev] at hmem
    exact hmem
  have hcenter : momentumNorm c = (1 - t) * momentumNorm k := by
    rw [← jetComplexCoordinates_norm, ← jetComplexCoordinates_norm k]
    have he : (⟨c.1, c.2⟩ : ℂ) = (1 - t) • (⟨k.1, k.2⟩ : ℂ) := by
      apply Complex.ext <;> simp [c, t, packetCenter, Complex.real_smul]
    rw [he]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht']
  calc
    momentumNorm p ≤ momentumNorm (p - c) + momentumNorm c := by
      simpa only [sub_add_cancel] using firstIntegration_momentumNorm_add_le (p - c) c
    _ ≤ Real.sqrt 2 * ‖p - c‖ + (1 - t) * R :=
      add_le_add (momentumNorm_le_sqrt_two_mul_productNorm _) (by
        rw [hcenter]
        exact mul_le_mul_of_nonneg_left hk ht')
    _ < R := by
      have hroot : Real.sqrt 2 ≤ 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hmul := mul_lt_mul_of_pos_left hdist (by positivity : 0 < Real.sqrt 2)
      have hle := mul_le_mul_of_nonneg_right hroot (by positivity : 0 ≤ t * R)
      nlinarith [mul_pos ht hR]

/-- A normalized packet converging to the signed cell momentum, even
when that momentum is on the boundary of the closed ball. -/
noncomputable def preparedParentPlaneWavePacket (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (k : Momentum) (hk : momentumNorm k ≤ chartCellSamplingRadius D j)
    (n : ℕ) : Packet j :=
  let R := chartCellSamplingRadius D j
  let hR := chartCellSamplingRadius_pos D j
  preparedParentPacketOfCellDensity D hj (packetBumpDensity R hR k n)
    (packetBumpDensity_smooth R hR k n) (packetBumpDensity_supported R hR k hk n)

private theorem packetBump_integral_tendsto (R : ℝ) (hR : 0 < R) (k : Momentum)
    (G : Momentum → ℂ) (hG : Continuous G) :
    Tendsto (fun n => ∫ p, (packetBump R hR n).normed volume (packetCenter k n - p) • G p)
      atTop (𝓝 (G k)) := by
  have hout : Tendsto (fun n => (packetBump R hR n).rOut) atTop (𝓝 0) := by
    simpa [packetBump] using (packetTime_tendsto.mul_const R).div_const 4
  have hc := ContDiffBump.convolution_tendsto_right (μ := (volume : Measure Momentum))
    (φ := packetBump R hR) (g := fun _ : ℕ => G) hout
    (Eventually.of_forall fun _ => hG.aestronglyMeasurable)
    ((hG.tendsto k).comp tendsto_snd) (packetCenter_tendsto k)
  simpa only [MeasureTheory.convolution_eq_swap, ContinuousLinearMap.lsmul_apply] using hc

private theorem planeWavePacket_jet_eq_integral (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (α : Fin 4) (k : Momentum) (hk : momentumNorm k ≤ chartCellSamplingRadius D j)
    (m : JetMultiIndex) (x : ℂ) (n : ℕ) :
    let R := chartCellSamplingRadius D j
    let hR := chartCellSamplingRadius_pos D j
    ((preparedParentCellPacket D (preparedParentPlaneWavePacket D hj k hk n) α).jet m).value x =
      ∫ p, (packetBump R hR n).normed volume (packetCenter k n - p) •
        (jetDerivativePolynomial m p *
          Complex.exp (Complex.I * (momentumPairing p (x.re, x.im) : ℂ))) := by
  intro R hR
  rw [preparedParentCellPacket, JetLowFunction.ofSmoothDensity_jet_value _ _ _ _
    (preparedParentCellDensity_zero D hj _)]
  rw [preparedParentPlaneWavePacket, preparedParentCellDensity_packetOfCellDensity]
  unfold shellInverseFourierInterpolation
  have he (p : Momentum) :
      packetBumpDensity R hR k n p * jetDerivativePolynomial m p *
          Complex.exp (Complex.I * (momentumPairing p (x.re, x.im) : ℂ)) =
        ((2 * Real.pi) ^ 2 : ℝ) •
          ((packetBump R hR n).normed volume (packetCenter k n - p) •
            (jetDerivativePolynomial m p *
              Complex.exp (Complex.I * (momentumPairing p (x.re, x.im) : ℂ)))) := by
    simp only [packetBumpDensity, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_mul]
    ring
  change (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
    (∫ p, packetBumpDensity R hR k n p * jetDerivativePolynomial m p *
      Complex.exp (Complex.I * (momentumPairing p (x.re, x.im) : ℂ)) ∂(volume.prod volume)) = _
  rw [show (fun p => packetBumpDensity R hR k n p * jetDerivativePolynomial m p *
      Complex.exp (Complex.I * (momentumPairing p (x.re, x.im) : ℂ))) = _ from funext he]
  rw [← Measure.volume_eq_prod, integral_smul, smul_smul,
    inv_mul_cancel₀ (by positivity : ((2 * Real.pi) ^ 2 : ℝ) ≠ 0), one_smul]

/-- The normalized packet recovers each Fourier jet of the target
plane wave at every real cell coordinate. -/
theorem preparedParentPlaneWavePacket_jet_tendsto (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (α : Fin 4) (q : ℂ) (hq : ‖q‖ ≤ chartCellSamplingRadius D j)
    (m : JetMultiIndex) (x : ℂ) :
    Tendsto (fun n => ((preparedParentCellPacket D
      (preparedParentPlaneWavePacket D hj (jetSignedCoordinates α q)
        (by rwa [jetSignedCoordinates_euclidean_norm]) n) α).jet m).value x)
      atTop (𝓝 (((JetLowFunction.planeWave _ α q hq).jet m).value x)) := by
  let R := chartCellSamplingRadius D j
  let hR := chartCellSamplingRadius_pos D j
  let k := jetSignedCoordinates α q
  have hk : momentumNorm k ≤ R := by simpa [k, jetSignedCoordinates_euclidean_norm] using hq
  let G (p : Momentum) := jetDerivativePolynomial m p *
    Complex.exp (Complex.I * (momentumPairing p (x.re, x.im) : ℂ))
  have hc : Continuous G := (jetDerivativePolynomial_contDiff m).continuous.mul
    (by unfold momentumPairing; fun_prop)
  have hw : ((JetLowFunction.planeWave R α q hq).jet m).value x = G k := by
    rw [JetLowFunction.jet_value_eq_integral_phase]
    change (∫ y, Complex.exp (Complex.I * ((jetLabelSign α * inner ℝ y x : ℝ) : ℂ)) *
      (jetLegMultiplier α m (y.re, y.im) * 1) ∂Measure.dirac q) = _
    rw [integral_dirac, mul_one, ← jetDerivativePolynomial_signed α m q,
      ← jetSignedCoordinates_pairing]
    exact mul_comm _ _
  rw [hw]
  exact (packetBump_integral_tendsto R hR k G hc).congr
    (fun n => (planeWavePacket_jet_eq_integral D hj α k hk m x n).symm)

/-- The approximating jets have a uniform absolute bound, for use
inside the anchored position sum. -/
theorem preparedParentPlaneWavePacket_jet_bound (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (α : Fin 4) (q : ℂ) (hq : ‖q‖ ≤ chartCellSamplingRadius D j)
    (m : JetMultiIndex) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (x : ℂ), ‖((preparedParentCellPacket D
      (preparedParentPlaneWavePacket D hj (jetSignedCoordinates α q)
        (by rwa [jetSignedCoordinates_euclidean_norm]) n) α).jet m).value x‖ ≤ B := by
  let R := chartCellSamplingRadius D j
  let hR := chartCellSamplingRadius_pos D j
  let k := jetSignedCoordinates α q
  have hk : momentumNorm k ≤ R := by simpa [k, jetSignedCoordinates_euclidean_norm] using hq
  obtain ⟨B, hB⟩ := (jetMomentumBall_isCompact R).exists_bound_of_continuousOn
    (jetDerivativePolynomial_contDiff m).continuous.continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun n x => ?_⟩
  rw [planeWavePacket_jet_eq_integral]
  let A := (packetBump R hR n).normed volume
  let G (p : Momentum) := jetDerivativePolynomial m p *
    Complex.exp (Complex.I * (momentumPairing p (x.re, x.im) : ℂ))
  have hA : Integrable (fun p => A (packetCenter k n - p)) := by
    exact (packetBump R hR n).integrable_normed.comp_sub_left _
  apply (norm_integral_le_integral_norm _).trans
  have hle (p : Momentum) : ‖A (packetCenter k n - p) • G p‖ ≤
      max 0 B * A (packetCenter k n - p) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((packetBump R hR n).nonneg_normed _)]
    change A (packetCenter k n - p) * ‖G p‖ ≤ _
    by_cases hp : A (packetCenter k n - p) = 0
    · simp [hp]
    have hb : momentumNorm p ≤ R := by
      apply (packetBumpDensity_supported R hR k hk n p _).le
      unfold packetBumpDensity
      exact smul_ne_zero (by positivity) (by exact_mod_cast hp)
    have hnorm : ‖G p‖ = ‖jetDerivativePolynomial m p‖ := by
      simp [G, Complex.norm_exp]
    rw [hnorm, mul_comm (max 0 B)]
    exact mul_le_mul_of_nonneg_left ((hB p hb).trans (le_max_right _ _))
      ((packetBump R hR n).nonneg_normed _)
  have he := integral_mono_of_nonneg (ae_of_all _ fun p => norm_nonneg (A (packetCenter k n - p) • G p))
    (hA.const_mul (max 0 B)) (ae_of_all _ hle)
  rw [integral_const_mul, integral_sub_left_eq_self, (packetBump R hR n).integral_normed, mul_one] at he
  exact he

end TiltedIsing.Impl.Reference.GMT17Printed
