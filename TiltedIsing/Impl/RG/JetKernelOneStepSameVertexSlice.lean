-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierFactors
public import TiltedIsing.Impl.RG.JetKernelPairing
import Mathlib.Tactic

/-!
# Countable low slices of a Wick line within a vertex

The first factor is the inverse Fourier transform of the indicator of
the input low ball. Its derivatives are bounded. The second factor
is an ordinary summable shell slice, evaluated at the splitting site.
The two factors stay inside the low ball even when the shell meets its
boundary. The lattice Fourier series supplies the exact countable sum.
-/

public section
open Classical MeasureTheory
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- The spectral cutoff for the first half of an internal Wick line
is the actual low ball, with a phase at the splitting site. -/
@[expose] noncomputable def jetShellBallSlice (R : ℝ) (α : Fin 4) (z : ℂ) :
    JetLowFunction R α :=
  jetKernelOneStepTranslateLow
    { spectralMeasure := volume.restrict (Metric.closedBall 0 R)
      finite := isFiniteMeasure_restrict.mpr
        (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne
      density := fun _ => 1
      density_integrable := by
        haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℂ) R)) :=
          isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne
        exact integrable_const _
      support := by
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with q hq
        simpa using hq }
    z

/-- Every jet of the ball slice comes from its one translation phase. -/
theorem jetShellBallSlice_jet (R : ℝ) (α : Fin 4) (z x : ℂ) (m : JetMultiIndex) :
    ((jetShellBallSlice R α z).jet m).value x =
      ∫ q in Metric.closedBall (0 : ℂ) R,
        jetShellPhase α q (x - z) * jetLegMultiplier α m (q.re, q.im) := by
  unfold jetShellBallSlice
  rw [jetKernelOneStepTranslateLow_jet_value]
  rw [JetLowFunction.value_eq_integral_phase,
    (jetKernelOneStep_jet_spectrum _ m).1]
  simp_rw [(jetKernelOneStep_jet_spectrum _ m).2]
  simp only [mul_one]
  rfl

/-- Scalar low test that is zero in every derivative slot. -/
@[expose] noncomputable def jetShellZeroLow (R : ℝ) (α : Fin 4) : JetLowFunction R α :=
  jetKernelOneStepDensityLow R α (fun _ => 0) continuous_const (fun _ h => (h rfl).elim)

@[simp] theorem jetShellZeroLow_jet (R : ℝ) (α : Fin 4) (m : JetMultiIndex) (x : ℂ) :
    ((jetShellZeroLow R α).jet m).value x = 0 := by
  rw [JetLowFunction.value_eq_integral_phase,
    (jetKernelOneStep_jet_spectrum (jetShellZeroLow R α) m).1]
  simp_rw [(jetKernelOneStep_jet_spectrum (jetShellZeroLow R α) m).2]
  simp [jetShellZeroLow, jetKernelOneStepDensityLow]

/-- The central-chart Fourier series splits a band-limited integral into
a countable sum of ball slices. The multiplier can contain the second
leg's derivative and its phase. The coefficient of each split point is
then its sampled inverse transform, keeping that leg's jets together. -/
theorem jetShellBallSlice_hasSum (R : ℝ) (hR : R ≤ Real.pi) (w : Fin 2)
    (b : ℝ × ℝ → ℂ) (hb : ContDiff ℝ ∞ b)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart b x = 0)
    (m : JetMultiIndex) (x : ℂ) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation b (-(y 0 : ℝ), -(y 1 : ℝ)) *
        ((jetShellBallSlice R (jetBlackLabel w)
          (⟨-(y 0 : ℝ), -(y 1 : ℝ)⟩ : ℂ)).jet m).value x)
      (∫ q in Metric.closedBall (0 : ℂ) R,
        b (q.re, q.im) * (jetShellPhase (jetBlackLabel w) q x *
          jetLegMultiplier (jetBlackLabel w) m (q.re, q.im))) := by
  let μ := volume.restrict (Metric.closedBall (0 : ℂ) R)
  let f (q : ℂ) := jetShellPhase (jetBlackLabel w) q x *
    jetLegMultiplier (jetBlackLabel w) m (q.re, q.im)
  have hfc : Continuous f := by
    simp only [f, jetShellPhase, jetLegMultiplier, Fin.prod_univ_two]
    simp [jetMomentumCoordinate]
    fun_prop
  have hfi : Integrable f μ := hfc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hchart : ∀ᵐ q : ℂ ∂μ, ‖(q.re, q.im)‖ ≤ Real.pi := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_closedBall :
      MeasurableSet (Metric.closedBall (0 : ℂ) R))] with q hq
    have hqR : ‖q‖ ≤ R := by simpa using hq
    exact (momentumProductNorm_le _).trans (by
      rw [jetKernelOneStep_momentumNorm]
      exact hqR.trans hR)
  have hs := jetDensity_measure_pairing_low b hb hz
    (fun q : ℂ => (q.re, q.im)) (by fun_prop) μ f hfi hchart
  have he (y : Fin 2 → ℤ) :
      (∫ q, Complex.exp (Complex.I *
        (momentumPairing (q.re, q.im) ((y 0 : ℝ), (y 1 : ℝ)) : ℂ)) * f q ∂μ) =
      ((jetShellBallSlice R (jetBlackLabel w)
        (⟨-(y 0 : ℝ), -(y 1 : ℝ)⟩ : ℂ)).jet m).value x := by
    rw [jetShellBallSlice_jet]
    apply integral_congr_ae
    filter_upwards with q
    unfold f jetShellPhase
    simp only [← mul_assoc, ← Complex.exp_add]
    congr 2
    fin_cases w <;> simp [jetBlackLabel, jetLabelSign, inner_sub_right,
      momentumPairing, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    <;> push_cast <;> ring
  simp_rw [he] at hs
  exact hs

/-- A Wick line with both endpoints on the sliced vertex is a countable
sum of products of genuine jet tests. The first test is the ball slice,
and the second is the shell pairing with a zero-jet black occurrence
at the splitting site. Both use the same Fourier sign convention. -/
theorem jetShellMultiplierJets_hasSum_ballSlices
    (R : ℝ) (hR : R ≤ Real.pi) (F : Fin 2 → ℝ × ℝ → ℂ) (w : Fin 2)
    (hF : ContDiff ℝ ∞ (F w))
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ q : ℂ, F w (q.re, q.im) ≠ 0 → ‖q‖ ≤ R)
    (m m' : JetMultiIndex) (x y : ℤ × ℤ) :
    let f := fun v => jetShellInverseDensity 1 (F v)
    HasSum (fun z : Fin 2 → ℤ =>
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        ((jetShellBallSlice R (jetBlackLabel w)
          (jetShellSite (-z 0, -z 1))).jet m).value (jetShellSite x) *
        jetShellMultiplierJets f JetMultiIndex.zero m' w ((-z 0, -z 1) - y))
      (jetShellMultiplierJets f m m' w (x - y)) := by
  dsimp only
  let H (q : ℝ × ℝ) := jetLegMultiplier (jetWhiteLabel w) m' q * F w q
  let b (q : ℝ × ℝ) := H q *
    Complex.exp (Complex.I * (momentumPairing q (-rgIntegerDisplacement y) : ℂ))
  have hH : ContDiff ℝ ∞ H := by
    have hj : ContDiff ℝ ∞ (fun q : ℝ × ℝ => jetLegMultiplier (jetWhiteLabel w) m' q) := by
      simp only [jetLegMultiplier, Fin.prod_univ_two]
      have h₁ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.1 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp contDiff_fst
      have h₂ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.2 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp contDiff_snd
      simpa [jetMomentumCoordinate, Complex.ofReal_mul] using
        (((contDiff_const.mul (contDiff_const.mul h₁)).pow (m'.val 0)).mul
          ((contDiff_const.mul (contDiff_const.mul h₂)).pow (m'.val 1)) :
          ContDiff ℝ ∞ (fun q : ℝ × ℝ =>
            (Complex.I * ((jetLabelSign (jetWhiteLabel w) : ℂ) * (q.1 : ℂ))) ^ m'.val 0 *
            (Complex.I * ((jetLabelSign (jetWhiteLabel w) : ℂ) * (q.2 : ℂ))) ^ m'.val 1))
    exact hj.mul hF
  have hb : ContDiff ℝ ∞ b := by
    apply hH.mul
    have hh : ContDiff ℝ ∞ (fun q : ℝ × ℝ =>
        (momentumPairing q (-rgIntegerDisplacement y) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        ((contDiff_fst.mul contDiff_const).add (contDiff_snd.mul contDiff_const))
    exact (contDiff_const.mul hh).cexp
  have hzb (q : Fin 2 → ℝ) (hq : ∃ i, 1 / 2 ≤ |q i|) : infraredUnitChart b q = 0 := by
    have hh := hz q hq
    simp only [infraredUnitChart] at hh ⊢
    dsimp only [b, H]
    rw [hh, mul_zero, zero_mul]
  have ht := jetShellBallSlice_hasSum R hR w b hb hzb m (jetShellSite x)
  let c : ℂ := (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ)
  have hmain : c * (∫ q in Metric.closedBall (0 : ℂ) R,
      b (q.re, q.im) * (jetShellPhase (jetBlackLabel w) q (jetShellSite x) *
        jetLegMultiplier (jetBlackLabel w) m (q.re, q.im))) =
      jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (F v)) m m' w (x - y) := by
    rw [jetShellMultiplierJets_eq_integral_legFactors R _ w
      (fun q h => hsupp q (by intro hzq; exact h (by simp [jetShellInverseDensity, hzq])))]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    have hy : jetShellPhase (jetWhiteLabel w) q (jetShellSite y) =
        Complex.exp (Complex.I * (momentumPairing (q.re, q.im) (-rgIntegerDisplacement y) : ℂ)) := by
      unfold jetShellPhase
      congr 2
      fin_cases w <;> simp [jetWhiteLabel, jetLabelSign, jetShellSite,
        rgIntegerDisplacement, momentumPairing, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      <;> ring
    rw [hy]
    unfold b H jetShellInverseDensity c
    ring
  rw [← hmain]
  refine (ht.mul_left c).congr_fun ?_
  intro z
  have hx : jetShellSite (-z 0, -z 1) = (⟨-(z 0 : ℝ), -(z 1 : ℝ)⟩ : ℂ) := by
    apply Complex.ext <;> simp [jetShellSite]
  rw [hx]
  unfold b
  rw [jetInverseFourier_phase_shift]
  have hpos : -rgIntegerDisplacement y + (-(z 0 : ℝ), -(z 1 : ℝ)) =
      rgIntegerDisplacement ((-z 0, -z 1) - y) := by
    ext <;> simp [rgIntegerDisplacement] <;> ring
  rw [hpos]
  have hjet : jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (F v))
      JetMultiIndex.zero m' w ((-z 0, -z 1) - y) =
      shellInverseFourierInterpolation H (rgIntegerDisplacement ((-z 0, -z 1) - y)) := by
    unfold jetShellMultiplierJets shellInverseFourierInterpolation
    simp only [jetLegMultiplier_zero, one_mul, jetShellInverseDensity,
      Complex.real_smul, Complex.ofReal_inv]
    rw [← integral_const_mul]
    have he (q : ℂ) :
        jetShellPhase (jetBlackLabel w) q (jetShellSite ((-z 0, -z 1) - y)) =
          Complex.exp (Complex.I * (momentumPairing (q.re, q.im)
            (rgIntegerDisplacement ((-z 0, -z 1) - y)) : ℂ)) := by
      unfold jetShellPhase
      congr 2
      fin_cases w <;> simp [jetBlackLabel, jetLabelSign, jetShellSite,
        rgIntegerDisplacement, momentumPairing, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      <;> ring
    simp_rw [he]
    let G := fun q : ℝ × ℝ => c * (H q *
      Complex.exp (Complex.I * (momentumPairing q
        (rgIntegerDisplacement ((-z 0, -z 1) - y)) : ℂ)))
    change _ = ∫ q : ℝ × ℝ, G q
    rw [← Complex.volume_preserving_equiv_real_prod.integral_comp' G]
    apply integral_congr_ae
    filter_upwards with q
    change _ = c * (H (q.re, q.im) * _)
    simp only [H, c, Complex.measurableEquivRealProd_apply]
    ring
  rw [hjet]
  ring

/-- The actual splitting row is absolutely summable over the intermediate
lattice site, uniformly in both endpoint positions. The bound uses the
summable second leg and a uniform bound on the first leg's ball jets. -/
theorem jetShellMultiplierJets_ballSlice_absMass
    (R : ℝ) (f : Fin 2 → ℂ → ℂ) (w : Fin 2) (m m' : JetMultiIndex)
    (hG1 : Summable (fun v => ‖jetShellMultiplierJets f JetMultiIndex.zero m' w v‖)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : ℤ × ℤ,
      let F := fun z : Fin 2 → ℤ =>
        ‖(((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
          ((jetShellBallSlice R (jetBlackLabel w) (jetShellSite (-z 0, -z 1))).jet m).value
            (jetShellSite x) *
          jetShellMultiplierJets f JetMultiIndex.zero m' w ((-z 0, -z 1) - y)‖
      Summable F ∧ (∑' z, F z) ≤ B := by
  let α := jetBlackLabel w
  let B₀ := ∫ q in Metric.closedBall (0 : ℂ) R, ‖jetLegMultiplier α m (q.re, q.im)‖
  have hB₀ : 0 ≤ B₀ := integral_nonneg (fun _ => norm_nonneg _)
  have hb (u v : ℂ) : ‖((jetShellBallSlice R α v).jet m).value u‖ ≤ B₀ := by
    rw [jetShellBallSlice_jet]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    filter_upwards with q
    have hphase : ‖jetShellPhase α q (u - v)‖ = 1 := by
      simp [jetShellPhase, Complex.norm_exp]
    rw [norm_mul, hphase, one_mul]
  let c : ℂ := (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ)
  let G (v : ℤ × ℤ) := ‖jetShellMultiplierJets f JetMultiIndex.zero m' w v‖
  refine ⟨‖c‖ * B₀ * (∑' v, G v), by positivity, ?_⟩
  intro x y F
  let e := ((finTwoArrowEquiv ℤ).trans (Equiv.neg (ℤ × ℤ))).trans (Equiv.addRight (-y))
  have he (z : Fin 2 → ℤ) : e z = (-z 0, -z 1) - y := by
    change (-(z 0, z 1) + -y : ℤ × ℤ) = _
    rfl
  have hs : Summable (fun z => (‖c‖ * B₀) * G (e z)) :=
    (hG1.comp_injective e.injective).mul_left _
  have hF (z : Fin 2 → ℤ) : F z ≤ (‖c‖ * B₀) * G (e z) := by
    rw [he]
    unfold F
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _))
      (norm_nonneg _)
  have hf := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hF
  refine ⟨hf, (hf.tsum_le_tsum hF hs).trans_eq ?_⟩
  rw [tsum_mul_left, e.tsum_eq G]

end TiltedIsing.Impl.RG
