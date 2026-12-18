-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowForm
public import TiltedIsing.Impl.RG.JetKernelSymbol
public import TiltedIsing.Impl.RG.JetKernelOneStepCarrier
import TiltedIsing.Impl.RG.InfraredCovarianceSpatialDecay
public import TiltedIsing.Impl.RG.InfraredCovarianceSpatialInterpolation
public import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic

/-!
# Spectral realization of shell slices

(G3). The finite measure is Lebesgue measure restricted
to the low ball. Translation multiplies the density by its Fourier
phase; all derivative labels use this same measure and density.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- A continuous density supported in the low ball is a low function.
The measure is finite even though ambient Lebesgue measure is infinite. -/
@[expose] noncomputable def jetKernelOneStepDensityLow (R : ℝ) (α : Fin 4)
    (f : ℂ → ℂ) (hf : Continuous f)
    (hsupp : ∀ q, f q ≠ 0 → ‖q‖ ≤ R) : JetLowFunction R α where
  spectralMeasure := volume.restrict (Metric.closedBall 0 R)
  finite := isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne
  density := f
  density_integrable := hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  support := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with q hq
    simpa using hq

/-- The restriction does not change the Fourier integral of a supported density. -/
theorem jetKernelOneStepDensityLow_value (R : ℝ) (α : Fin 4)
    (f : ℂ → ℂ) (hf : Continuous f) (hsupp : ∀ q, f q ≠ 0 → ‖q‖ ≤ R) (x : ℂ) :
    (jetKernelOneStepDensityLow R α f hf hsupp).value x =
      ∫ q : ℂ, Complex.exp (Complex.I *
        ((jetLabelSign α * inner ℝ q x : ℝ) : ℂ)) * f q := by
  rw [JetLowFunction.value_eq_integral_phase]
  change (∫ q in Metric.closedBall 0 R, Complex.exp _ * f q) = _
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro q hq
  have hz : f q = 0 := by
    by_contra hz
    exact hq (by simpa using hsupp q hz)
  simp [hz]

/-- Translation of a low function, at the same radius and label. -/
@[expose] noncomputable def jetKernelOneStepTranslateLow {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (y : ℂ) : JetLowFunction R α where
  spectralMeasure := φ.spectralMeasure
  finite := φ.finite
  density q := Complex.exp (-(Complex.I *
    ((jetLabelSign α * inner ℝ q y : ℝ) : ℂ))) * φ.density q
  density_integrable := φ.density_integrable.bdd_mul (c := 1)
    (by fun_prop) (Filter.Eventually.of_forall (fun q => by simp [Complex.norm_exp]))
  support := φ.support

/-- The density phase gives the exact translated function. -/
theorem jetKernelOneStepTranslateLow_value {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (y x : ℂ) :
    (jetKernelOneStepTranslateLow φ y).value x = φ.value (x - y) := by
  rw [JetLowFunction.value_eq_integral_phase, JetLowFunction.value_eq_integral_phase]
  change (∫ q, Complex.exp _ * (Complex.exp _ * φ.density q) ∂φ.spectralMeasure) = _
  apply integral_congr_ae
  filter_upwards with q
  change Complex.exp _ * (Complex.exp _ * φ.density q) = _
  rw [← mul_assoc, ← Complex.exp_add, inner_sub_right]
  congr 2
  push_cast
  ring

/-- Fourier multipliers commute with the translation phase. -/
theorem jetKernelOneStepTranslateLow_directional {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (y u : ℂ) :
    (jetKernelOneStepTranslateLow φ y).directional u =
      jetKernelOneStepTranslateLow (φ.directional u) y := by
  cases φ
  simp only [JetLowFunction.directional, jetKernelOneStepTranslateLow]
  congr 1
  funext q
  ring

/-- One translated function supplies every iterated derivative. -/
theorem jetKernelOneStepTranslateLow_iterated {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (y : ℂ) (us : List ℂ) :
    (jetKernelOneStepTranslateLow φ y).iteratedDirectional us =
      jetKernelOneStepTranslateLow (φ.iteratedDirectional us) y := by
  induction us generalizing φ with
  | nil => rfl
  | cons u us ih =>
    simp only [JetLowFunction.iteratedDirectional,
      jetKernelOneStepTranslateLow_directional, ih]

/-- The jet identity holds simultaneously for all multi-indices. -/
theorem jetKernelOneStepTranslateLow_jet_value {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (y x : ℂ) (m : JetMultiIndex) :
    ((jetKernelOneStepTranslateLow φ y).jet m).value x = (φ.jet m).value (x - y) := by
  unfold JetLowFunction.jet
  rw [jetKernelOneStepTranslateLow_iterated, jetKernelOneStepTranslateLow_value]

/-- Iterated differentiation retains its measure and multiplies the density. -/
theorem jetKernelOneStep_iterated_spectrum {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (us : List ℂ) :
    (φ.iteratedDirectional us).spectralMeasure = φ.spectralMeasure ∧
    ∀ q, (φ.iteratedDirectional us).density q =
      (us.map (fun u => jetDirectionalMultiplier α u q)).prod * φ.density q := by
  induction us generalizing φ with
  | nil => exact ⟨rfl, fun q => (one_mul _).symm⟩
  | cons u us ih =>
    refine ⟨(ih (φ.directional u)).1, ?_⟩
    intro q
    simp only [JetLowFunction.iteratedDirectional]
    rw [(ih (φ.directional u)).2]
    simp only [List.map_cons, List.prod_cons, JetLowFunction.directional]
    ring

/-- The low-function jets use precisely the kernel-symbol multipliers. -/
theorem jetKernelOneStep_jet_spectrum {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (m : JetMultiIndex) :
    (φ.jet m).spectralMeasure = φ.spectralMeasure ∧
    ∀ q, (φ.jet m).density q = jetLegMultiplier α m (q.re, q.im) * φ.density q := by
  have ht := jetKernelOneStep_iterated_spectrum φ
    (List.replicate (m.val 0) 1 ++ List.replicate (m.val 1) Complex.I)
  refine ⟨ht.1, fun q => ?_⟩
  unfold JetLowFunction.jet
  rw [ht.2]
  simp [jetLegMultiplier, Fin.prod_univ_two, jetMomentumCoordinate,
    List.map_append, List.prod_append, jetDirectionalMultiplier,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]

/-- The whole double jet is a single spectral density on the same ball. -/
theorem jetKernelOneStepDensityLow_jets_value (R : ℝ) (α : Fin 4)
    (f : ℂ → ℂ) (hf : Continuous f) (hsupp : ∀ q, f q ≠ 0 → ‖q‖ ≤ R)
    (m m' : JetMultiIndex) (x : ℂ) :
    (((jetKernelOneStepDensityLow R α f hf hsupp).jet m').jet m).value x =
      ∫ q : ℂ, Complex.exp (Complex.I *
        ((jetLabelSign α * inner ℝ q x : ℝ) : ℂ)) *
          (jetLegMultiplier α m (q.re, q.im) *
            (jetLegMultiplier α m' (q.re, q.im) * f q)) := by
  let φ := jetKernelOneStepDensityLow R α f hf hsupp
  change ((φ.jet m').jet m).value x = _
  rw [JetLowFunction.value_eq_integral_phase,
    (jetKernelOneStep_jet_spectrum (φ.jet m') m).1,
    (jetKernelOneStep_jet_spectrum φ m').1]
  simp_rw [(jetKernelOneStep_jet_spectrum (φ.jet m') m).2,
    (jetKernelOneStep_jet_spectrum φ m').2]
  change (∫ q in Metric.closedBall 0 R, Complex.exp _ *
    (jetLegMultiplier α m (q.re, q.im) *
      (jetLegMultiplier α m' (q.re, q.im) * f q))) = _
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro q hq
  have hz : f q = 0 := by
    by_contra hz
    exact hq (by simpa using hsupp q hz)
  simp [hz]

/-- The shell multiplier in the Euclidean complex momentum coordinates,
including the source inverse-transform normalization. -/
@[expose] noncomputable def jetKernelOneStepShellDensity
    (D : InfraredShellData) (h : ℕ) (flavor : Fin 2) (q : ℂ) : ℂ :=
  (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * shellMultiplier D h flavor (q.re, q.im)

/-- The source Euclidean momentum norm agrees exactly with complex norm. -/
theorem jetKernelOneStep_momentumNorm (q : ℂ) : momentumNorm (q.re, q.im) = ‖q‖ := by
  simp [momentumNorm, Complex.norm_def, Complex.normSq_apply, pow_two]

/-- (G3) for the actual shell density, in the low-function radius. -/
theorem jetKernelOneStepShellDensity_support
    (D : InfraredShellData) (h : ℕ) (flavor : Fin 2) (q : ℂ)
    (hq : jetKernelOneStepShellDensity D h flavor q ≠ 0) : ‖q‖ ≤ 2 * infraredScale D h := by
  have hm : shellMultiplier D h flavor (q.re, q.im) ≠ 0 := by
    intro hz
    exact hq (by simp [jetKernelOneStepShellDensity, hz])
  have ha : (q.re, q.im) ∈ infraredMomentumAnnulus D h := by
    by_contra hn
    exact hm (shellMultiplier_eq_zero_of_not_mem_annulus D h flavor _ hn)
  exact (jetKernelOneStep_momentumNorm q) ▸ ha.2

/-- The shell's genuine finite-measure low representative, for either
Fourier sign. No input about low-function membership is assumed. -/
@[expose] noncomputable def jetKernelOneStepShellLow
    (D : InfraredShellData) (h : ℕ) (flavor : Fin 2) (α : Fin 4) :
    JetLowFunction (2 * infraredScale D h) α :=
  jetKernelOneStepDensityLow _ α (jetKernelOneStepShellDensity D h flavor)
    (by
      unfold jetKernelOneStepShellDensity
      exact continuous_const.mul ((shellMultiplier_contDiff D h flavor).continuous.comp
        (by fun_prop))) (jetKernelOneStepShellDensity_support D h flavor)

/-- This low representative is the actual shell interpolation, with
the black/white sign on the position argument. -/
theorem jetKernelOneStepShellLow_value
    (D : InfraredShellData) (h : ℕ) (flavor : Fin 2) (α : Fin 4) (x : ℂ) :
    (jetKernelOneStepShellLow D h flavor α).value x =
      shellCovarianceInterpolation D h flavor (jetSignedCoordinates α x) := by
  rw [jetKernelOneStepShellLow, jetKernelOneStepDensityLow_value]
  simp only [jetKernelOneStepShellDensity]
  have he (q : ℂ) : jetLabelSign α * inner ℝ q x =
      momentumPairing (q.re, q.im) (jetSignedCoordinates α x) := by
    simp [momentumPairing, jetSignedCoordinates,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    <;> ring
  simp_rw [he]
  simp only [mul_left_comm _ (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ),
    integral_const_mul]
  have hi := Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun q : ℝ × ℝ => Complex.exp (Complex.I *
      (momentumPairing q (jetSignedCoordinates α x) : ℂ)) * shellMultiplier D h flavor q)
  change (∫ q : ℂ, Complex.exp (Complex.I *
    (momentumPairing (q.re, q.im) (jetSignedCoordinates α x) : ℂ)) *
      shellMultiplier D h flavor (q.re, q.im)) = _ at hi
  rw [hi]
  simp only [shellCovarianceInterpolation, shellInverseFourierInterpolation,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  exact mul_comm _ _

/-- Combining two jet multipliers gives the actual coordinate derivative
multiplier, with the label sign retained. -/
theorem jetKernelOneStep_jet_multiplier_product (α : Fin 4)
    (m m' : JetMultiIndex) (q : ℝ × ℝ) :
    jetLegMultiplier α m q * jetLegMultiplier α m' q =
      (jetLabelSign α : ℂ) ^ (m.order + m'.order) *
        infraredMomentumPower (m.val 0 + m'.val 0) (m.val 1 + m'.val 1) q := by
  simp [jetLegMultiplier, Fin.prod_univ_two, jetMomentumCoordinate,
    infraredMomentumPower, JetMultiIndex.order,
    Fin.sum_univ_two, Complex.ofReal_mul, mul_pow, pow_add]
  <;> ring

/-- Simultaneous jets of the shell low representative are the actual
coordinate derivatives of the source shell, including the Fourier sign. -/
theorem jetKernelOneStepShellLow_jets_value
    (D : InfraredShellData) (h : ℕ) (flavor : Fin 2) (α : Fin 4)
    (m m' : JetMultiIndex) (x : ℂ) :
    (((jetKernelOneStepShellLow D h flavor α).jet m').jet m).value x =
      (jetLabelSign α : ℂ) ^ (m.order + m'.order) *
        shellMultiPartial (shellCovarianceInterpolation D h flavor)
          (m.val 0 + m'.val 0, m.val 1 + m'.val 1) (jetSignedCoordinates α x) := by
  unfold jetKernelOneStepShellLow
  rw [jetKernelOneStepDensityLow_jets_value]
  have hp (q : ℂ) :
      jetLegMultiplier α m (q.re, q.im) *
        (jetLegMultiplier α m' (q.re, q.im) * jetKernelOneStepShellDensity D h flavor q) =
      ((jetLabelSign α : ℂ) ^ (m.order + m'.order) *
        infraredMomentumPower (m.val 0 + m'.val 0) (m.val 1 + m'.val 1) (q.re, q.im)) *
          jetKernelOneStepShellDensity D h flavor q := by
    rw [← mul_assoc, jetKernelOneStep_jet_multiplier_product]
  simp_rw [hp]
  have he (q : ℂ) : jetLabelSign α * inner ℝ q x =
      momentumPairing (q.re, q.im) (jetSignedCoordinates α x) := by
    simp [momentumPairing, jetSignedCoordinates,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    <;> ring
  simp_rw [he]
  simp only [jetKernelOneStepShellDensity]
  have hi := Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun q : ℝ × ℝ => Complex.exp (Complex.I *
      (momentumPairing q (jetSignedCoordinates α x) : ℂ)) *
        (((jetLabelSign α : ℂ) ^ (m.order + m'.order) *
          infraredMomentumPower (m.val 0 + m'.val 0) (m.val 1 + m'.val 1) q) *
          ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * shellMultiplier D h flavor q)))
  simp only [Complex.measurableEquivRealProd_apply] at hi
  rw [hi]
  unfold shellCovarianceInterpolation
  rw [shellInverseFourierInterpolation_multiPartial (shellMultiplier_contDiff D h flavor)
      (shellMultiplier_hasCompactSupport D h flavor)]
  simp only [shellInverseFourierInterpolation, Complex.real_smul, Complex.ofReal_inv]
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  ring

/-- G1 implies unweighted summability for every coordinate derivative
of the actual shell interpolation. -/
theorem jetKernelOneStep_shellPartial_summable
    (D : InfraredShellData) (h : ℕ) (flavor : Fin 2) (a b : ℕ) :
    Summable (fun x : ℤ × ℤ => ‖shellMultiPartial
      (shellCovarianceInterpolation D h flavor) (a, b) (rgIntegerDisplacement x)‖) := by
  obtain ⟨C, c, hC, hc, hb⟩ := shellCovarianceInterpolation_uniform_bound_multiPartial D a b
  have hs : 0 < infraredScale D h := by simp [infraredScale, D.dStar.property]
  obtain ⟨K, hK, hw⟩ := infraredWeightedL1_le_of_decay c D.dStar.val hc D.dStar.property
  have hw' := (hw (infraredScale D h) (C * infraredScale D h ^ (1 + (a + b)))
    hs (infraredScale_le_dStar D h) (by positivity)
    (fun x => shellMultiPartial (shellCovarianceInterpolation D h flavor) (a, b)
      (rgIntegerDisplacement x)) (fun x => hb h flavor (rgIntegerDisplacement x))).1
  apply hw'.of_nonneg_of_le (fun x => norm_nonneg _)
  intro x
  apply le_mul_of_one_le_left (norm_nonneg _)
  exact Real.one_le_exp (by positivity)

/-- Scalar multiples are low without changing the spectral measure. -/
@[expose] noncomputable def jetKernelOneStepScalarLow {R : ℝ} {α : Fin 4}
    (c : ℂ) (φ : JetLowFunction R α) : JetLowFunction R α where
  spectralMeasure := φ.spectralMeasure
  finite := φ.finite
  density q := c * φ.density q
  density_integrable := φ.density_integrable.const_mul c
  support := φ.support

/-- Scalar multiplication commutes with each actual jet. -/
theorem jetKernelOneStepScalarLow_jet_value {R : ℝ} {α : Fin 4}
    (c : ℂ) (φ : JetLowFunction R α) (m : JetMultiIndex) (x : ℂ) :
    ((jetKernelOneStepScalarLow c φ).jet m).value x = c * (φ.jet m).value x := by
  rw [JetLowFunction.value_eq_integral_phase, JetLowFunction.value_eq_integral_phase,
    (jetKernelOneStep_jet_spectrum (jetKernelOneStepScalarLow c φ) m).1,
    (jetKernelOneStep_jet_spectrum φ m).1]
  simp_rw [(jetKernelOneStep_jet_spectrum (jetKernelOneStepScalarLow c φ) m).2,
    (jetKernelOneStep_jet_spectrum φ m).2]
  change (∫ q, Complex.exp _ * (jetLegMultiplier α m (q.re, q.im) *
    (c * φ.density q)) ∂φ.spectralMeasure) = _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  ring

/-- The shell jet pairing, using actual derivatives of the source interpolation. -/
@[expose] noncomputable def jetKernelOneStepShellJets (D : InfraredShellData) (h : ℕ)
    (m m' : JetMultiIndex) (flavor : Fin 2) (x : ℤ × ℤ) : ℂ :=
  (-1 : ℂ) ^ m'.order * shellMultiPartial (shellCovarianceInterpolation D h flavor)
    (m.val 0 + m'.val 0, m.val 1 + m'.val 1) (rgIntegerDisplacement x)

/-- The fixed other leg contributes its multiplier and phase to one
low function. A forbidden color/flavor pair has the zero density. -/
@[expose] noncomputable def jetKernelOneStepShellSlice
    (D : InfraredShellData) (h : ℕ) (α β : Fin 4) (m' : JetMultiIndex)
    (y : ℤ × ℤ) : JetLowFunction (2 * infraredScale D h) α :=
  jetKernelOneStepTranslateLow
    (jetKernelOneStepScalarLow
      (if α.val % 2 ≠ β.val % 2 ∧ infraredLabelFlavor α = infraredLabelFlavor β
        then (-1 : ℂ) ^ m'.order else 0)
      ((jetKernelOneStepShellLow D h (infraredLabelFlavor α) α).jet m'))
    (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)

/-- Evaluation of the fixed-leg low slice, with both jet multipliers
and the translated signed argument explicit. -/
theorem jetKernelOneStepShellSlice_jet_value
    (D : InfraredShellData) (h : ℕ) (α β : Fin 4) (m m' : JetMultiIndex)
    (y : ℤ × ℤ) (x : ℂ) :
    ((jetKernelOneStepShellSlice D h α β m' y).jet m).value x =
      (if α.val % 2 ≠ β.val % 2 ∧ infraredLabelFlavor α = infraredLabelFlavor β
        then (-1 : ℂ) ^ m'.order else 0) *
      ((jetLabelSign α : ℂ) ^ (m.order + m'.order) *
        shellMultiPartial (shellCovarianceInterpolation D h (infraredLabelFlavor α))
          (m.val 0 + m'.val 0, m.val 1 + m'.val 1)
          (jetSignedCoordinates α (x - (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)))) := by
  unfold jetKernelOneStepShellSlice
  rw [jetKernelOneStepTranslateLow_jet_value, jetKernelOneStepScalarLow_jet_value,
    jetKernelOneStepShellLow_jets_value]

/-- The two column signs cancel when the white leg varies. -/
theorem jetKernelOneStep_column_sign (k l : ℕ) :
    (-1 : ℂ) ^ l * (-1) ^ (k + l) = (-1) ^ k := by
  rw [pow_add]
  calc
    _ = (-1 : ℂ) ^ k * ((-1) * (-1)) ^ l := by rw [mul_pow]; ring
    _ = _ := by simp

/-- For every fixed other leg there is ONE low function
whose jets are ALL the shell-pairing jets. This is the G3 typing lemma
needed by Wick slicing, proved for the actual differentiated shell. -/
theorem jetKernelOneStepShellSlice_pairing
    (D : InfraredShellData) (h : ℕ) (α β : Fin 4) (m' : JetMultiIndex)
    (y : ℤ × ℤ) (m : JetMultiIndex) (x : ℤ × ℤ) :
    ((jetKernelOneStepShellSlice D h α β m' y).jet m).value
      (⟨(x.1 : ℝ), (x.2 : ℝ)⟩ : ℂ) =
      if α.val % 2 = 0 then
        jetKernelOneStepShellPairing (jetKernelOneStepShellJets D h) ((α, m), x) ((β, m'), y)
      else
        jetKernelOneStepShellPairing (jetKernelOneStepShellJets D h) ((β, m'), y) ((α, m), x) := by
  rw [jetKernelOneStepShellSlice_jet_value]
  fin_cases α <;> fin_cases β <;>
    simp [jetKernelOneStepShellPairing, jetKernelOneStepShellJets,
      jetLabelSign, infraredLabelFlavor, jetSignedCoordinates,
      rgIntegerDisplacement, ← mul_assoc, add_comm, neg_sub]
  all_goals exact Or.inl (by
    rw [Nat.add_comm m'.order m.order]
    exact jetKernelOneStep_column_sign m.order m'.order)

/-- G1 summability is unaffected by the column derivative sign. -/
theorem jetKernelOneStepShellJets_summable
    (D : InfraredShellData) (h : ℕ) (m m' : JetMultiIndex) (flavor : Fin 2) :
    Summable (fun x : ℤ × ℤ => ‖jetKernelOneStepShellJets D h m m' flavor x‖) := by
  simpa only [jetKernelOneStepShellJets, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul] using jetKernelOneStep_shellPartial_summable D h flavor
      (m.val 0 + m'.val 0) (m.val 1 + m'.val 1)

/-- All jets of the fixed-leg slice are summable, from the shell's
spatial derivative decay (G1), including either orientation. -/
theorem jetKernelOneStepShellSlice_summable
    (D : InfraredShellData) (h : ℕ) (α β : Fin 4) (m' m : JetMultiIndex) (y : ℤ × ℤ) :
    Summable (fun x : ℤ × ℤ => ‖((jetKernelOneStepShellSlice D h α β m' y).jet m).value
      (⟨(x.1 : ℝ), (x.2 : ℝ)⟩ : ℂ)‖) := by
  have hp (u v : JetMultiIndex) (flavor : Fin 2) :
      Summable (fun x : ℤ × ℤ => ‖jetKernelOneStepShellJets D h u v flavor (x - y)‖) := by
    have hh := (jetKernelOneStepShellJets_summable D h u v flavor).comp_injective
      (Equiv.addRight (-y)).injective
    change Summable (fun x => ‖jetKernelOneStepShellJets D h u v flavor (x + -y)‖) at hh
    simpa only [sub_eq_add_neg] using hh
  have hn (u v : JetMultiIndex) (flavor : Fin 2) :
      Summable (fun x : ℤ × ℤ => ‖jetKernelOneStepShellJets D h u v flavor (y - x)‖) := by
    have hh := (jetKernelOneStepShellJets_summable D h u v flavor).comp_injective
      ((Equiv.neg (ℤ × ℤ)).trans (Equiv.addRight y)).injective
    change Summable (fun x => ‖jetKernelOneStepShellJets D h u v flavor (-x + y)‖) at hh
    simpa only [sub_eq_add_neg, add_comm] using hh
  simp_rw [jetKernelOneStepShellSlice_pairing]
  by_cases ha : α.val % 2 = 0
  · simp only [if_pos ha, jetKernelOneStepShellPairing]
    by_cases hc : α.val % 2 = 0 ∧ β.val % 2 = 1 ∧
        infraredLabelFlavor α = infraredLabelFlavor β
    · simp only [if_pos hc]
      exact hp m m' _
    · simp only [if_neg hc, norm_zero]
      exact summable_zero
  · simp only [if_neg ha, jetKernelOneStepShellPairing]
    by_cases hc : β.val % 2 = 0 ∧ α.val % 2 = 1 ∧
        infraredLabelFlavor β = infraredLabelFlavor α
    · simp only [if_pos hc]
      exact hn m' m _
    · simp only [if_neg hc, norm_zero]
      exact summable_zero

/-- Quantifiers `D,h,α,β,m',y`
precede the existential. Its first conjunct holds for every jet and
position; its second conjunct is absolute lattice summability for every
jet. The pairing is defined by the actual coordinate derivatives of
`D`'s shell interpolation, rather than by independently assigned jets. -/
theorem jetKernelOneStep_shell_pairing_low
    (D : InfraredShellData) (h : ℕ) (α β : Fin 4) (m' : JetMultiIndex) (y : ℤ × ℤ) :
    ∃ φ : JetLowFunction (2 * infraredScale D h) α,
      (∀ (m : JetMultiIndex) (x : ℤ × ℤ),
        (φ.jet m).value (⟨(x.1 : ℝ), (x.2 : ℝ)⟩ : ℂ) =
          if α.val % 2 = 0 then
            jetKernelOneStepShellPairing (jetKernelOneStepShellJets D h)
              ((α, m), x) ((β, m'), y)
          else
            jetKernelOneStepShellPairing (jetKernelOneStepShellJets D h)
              ((β, m'), y) ((α, m), x)) ∧
      (∀ m : JetMultiIndex, Summable (fun x : ℤ × ℤ =>
        ‖(φ.jet m).value (⟨(x.1 : ℝ), (x.2 : ℝ)⟩ : ℂ)‖)) := by
  exact ⟨jetKernelOneStepShellSlice D h α β m' y,
    fun m x => jetKernelOneStepShellSlice_pairing D h α β m' y m x,
    fun m => jetKernelOneStepShellSlice_summable D h α β m' m y⟩

/-- Inclusion of low balls changes no spectral data. -/
@[expose] noncomputable def jetKernelOneStepEnlargeLow {R T : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (hRT : R ≤ T) : JetLowFunction T α where
  spectralMeasure := φ.spectralMeasure
  finite := φ.finite
  density := φ.density
  density_integrable := φ.density_integrable
  support := φ.support.mono (fun _ hq => hq.trans hRT)

/-- Inclusion of low balls preserves every iterated derivative value. -/
theorem jetKernelOneStepEnlargeLow_iterated {R T : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (hRT : R ≤ T) (us : List ℂ) (x : ℂ) :
    ((jetKernelOneStepEnlargeLow φ hRT).iteratedDirectional us).value x =
      (φ.iteratedDirectional us).value x := by
  induction us generalizing φ with
  | nil => rfl
  | cons u us ih =>
    change ((jetKernelOneStepEnlargeLow (φ.directional u) hRT).iteratedDirectional us).value x = _
    exact ih (φ.directional u)

/-- Shells at later infrared indices fit in the earlier low ball. -/
theorem jetKernelOneStep_scale_antitone (D : InfraredShellData) {h k : ℕ} (hhk : h ≤ k) :
    infraredScale D k ≤ infraredScale D h := by
  unfold infraredScale
  exact div_le_div_of_nonneg_left D.dStar.property.le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hhk)

/-- The same simultaneous shell-pairing slice is low and summable at
any earlier infrared scale, as in the example of the source. -/
theorem jetKernelOneStep_shell_pairing_low_of_le
    (D : InfraredShellData) (h k : ℕ) (hhk : h ≤ k)
    (α β : Fin 4) (m' : JetMultiIndex) (y : ℤ × ℤ) :
    ∃ φ : JetLowFunction (2 * infraredScale D h) α,
      (∀ (m : JetMultiIndex) (x : ℤ × ℤ),
        (φ.jet m).value (⟨(x.1 : ℝ), (x.2 : ℝ)⟩ : ℂ) =
          if α.val % 2 = 0 then
            jetKernelOneStepShellPairing (jetKernelOneStepShellJets D k)
              ((α, m), x) ((β, m'), y)
          else
            jetKernelOneStepShellPairing (jetKernelOneStepShellJets D k)
              ((β, m'), y) ((α, m), x)) ∧
      (∀ m : JetMultiIndex, Summable (fun x : ℤ × ℤ =>
        ‖(φ.jet m).value (⟨(x.1 : ℝ), (x.2 : ℝ)⟩ : ℂ)‖)) := by
  obtain ⟨φ, hp, hs⟩ := jetKernelOneStep_shell_pairing_low D k α β m' y
  let hRT := mul_le_mul_of_nonneg_left (jetKernelOneStep_scale_antitone D hhk) (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨jetKernelOneStepEnlargeLow φ hRT, ?_, ?_⟩
  · intro m x
    exact (jetKernelOneStepEnlargeLow_iterated φ hRT _ _).trans (hp m x)
  · intro m
    simpa only [JetLowFunction.jet, jetKernelOneStepEnlargeLow_iterated] using hs m

end TiltedIsing.Impl.RG
