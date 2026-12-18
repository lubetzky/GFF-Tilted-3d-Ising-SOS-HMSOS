-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrimEngineering
public import TiltedIsing.Impl.Reference.PositionShellSubsets
import TiltedIsing.Impl.Reference.PlaneShellDilationMoments
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import TiltedIsing.Impl.Reference.PlaneVectorFubini
import all TiltedIsing.Impl.Reference.PositionTrimLiftAgreement
import Mathlib.Tactic

/-! # Moving a complex incoming field factor through the marked trim -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- For the complex multiplication pairing, a complex scalar on the
measure can be taken outside the vector integral. -/
theorem vectorIntegral_smul_complexMeasure {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (c : ℂ)
    (f : X → ℂ) (hf : Measurable f) (hi : μ.Integrable f) :
    (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; c • μ]) =
      c * ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  let d := ComplexMeasure.rnDeriv μ μ.variation
  have hd : Integrable d μ.variation := ComplexMeasure.integrable_rnDeriv _ _
  have hμ : μ.variation.withDensityᵥ d = μ := complex_withDensityᵥ_rnDeriv_variation μ
  have hNorm : (fun x => ‖d x‖ₑ) =ᵐ[μ.variation] fun _ => 1 := by
    have h := Measure.variation_withDensityᵥ hd
    rw [hμ] at h
    apply (withDensity_eq_iff_of_sigmaFinite hd.aestronglyMeasurable.enorm
      aemeasurable_const).mp
    simpa using h.symm
  have hfd : Integrable (fun x => f x * d x) μ.variation := by
    refine hi.norm.mono' (hf.aestronglyMeasurable.mul hd.1) ?_
    filter_upwards [hNorm] with x hx
    have h : ‖d x‖ = 1 := by simpa using congrArg ENNReal.toReal hx
    simp [h]
  have hcν : μ.variation.withDensityᵥ (c • d) = c • μ := by rw [withDensityᵥ_smul, hμ]
  have hci : (c • μ).Integrable f := by
    show Integrable f (c • μ).variation
    rw [VectorMeasure.variation_smul]
    exact hi.smul_measure_nnreal
  have hcd : Integrable (fun x => f x * (c • d) x) μ.variation := by
    have heq (x : X) : f x * (c • d) x = c * (f x * d x) := by
      change f x * (c * d x) = _
      ring
    simpa only [heq] using hfd.const_mul c
  rw [← hcν, referenceUV_pair_withDensityᵥ_of_integrable _ _ (hd.smul c) f hf
    (hcν.symm ▸ hci) hcd, vectorIntegral_eq_integral_rnDeriv μ f hf hi, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by change f x * (c * d x) = _; ring

/-- The fixed Taylor segment is complex homogeneous at finite weighted
input, as needed for the marked incoming divisor. -/
theorem referencePlanar_taylorJetMeasure_complex_smul
    {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] [SMul ℝ E] [MeasurableSMul₂ ℝ E]
    (k : ℕ) (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (u : X → E) (hu : Measurable u) (m : X → ℝ) (hm : Measurable m)
    (hInt : Integrable m μ.variation) (c : ℂ) :
    referencePlanar_p115_taylorJetMeasure k (c • μ) u m =
      c • referencePlanar_p115_taylorJetMeasure k μ u m := by
  let : IsFiniteMeasure (c • μ).variation := by
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hScaled : Integrable m (c • μ).variation := by
    rw [VectorMeasure.variation_smul]
    exact hInt.smul_measure_nnreal
  let : IsFiniteMeasure (referencePlanar_p115_taylorJetMeasure k (c • μ) u m).variation :=
    finiteVariation_taylorJetMeasure k (c • μ) u hu m hScaled hm
  let : IsFiniteMeasure (referencePlanar_p115_taylorJetMeasure k μ u m).variation :=
    finiteVariation_taylorJetMeasure k μ u hu m hInt hm
  ext S hS
  let G := S.indicator (fun _ : E => (1 : ℂ))
  have hG : Measurable G := measurable_const.indicator hS
  have hG₁ (y : E) : ‖G y‖ ≤ 1 := by by_cases hy : y ∈ S <;> simp [G, hy]
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let Q (p : X × ℝ) : ℂ := m p.1 • ((1-p.2)^k • G (p.2 • u p.1))
  have hQ : Measurable Q :=
    (hm.comp measurable_fst).smul
      (((measurable_const.sub measurable_snd).pow_const _).smul
        (hG.comp (measurable_snd.smul (hu.comp measurable_fst))))
  have ht : ∀ᵐ p : X × ℝ ∂μ.variation.prod ν, p.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume) measurableSet_Ioc)
  have hQI : Integrable Q (μ.variation.prod ν) := by
    refine (hInt.comp_fst ν).norm.mono' hQ.aestronglyMeasurable ?_
    filter_upwards [ht] with p hp
    have hb : ‖(1-p.2)^k‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hp.2) _)]
      exact pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1])
    show ‖Q p‖ ≤ ‖m p.1‖
    dsimp only [Q]
    rw [norm_smul, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ hb (norm_nonneg _) (hG₁ _))
  let f (x : X) := m x • (∫ t in Ioc (0 : ℝ) 1, (1-t)^k • G (t • u x))
  have hEq (x : X) : (∫ t, Q (x,t) ∂ν) = f x := by
    dsimp only [Q, f, ν]
    exact integral_smul (m x) _
  have hf : Measurable f := by
    simpa only [hEq] using (hQ.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hfI : μ.Integrable f := by simpa only [hEq] using hQI.integral_prod_left
  let B := ContinuousLinearMap.mul ℝ ℂ
  have h : (∫ᵛ y, G y ∂[B; referencePlanar_p115_taylorJetMeasure k (c • μ) u m]) =
      c * (∫ᵛ y, G y ∂[B; referencePlanar_p115_taylorJetMeasure k μ u m]) := by
    rw [referencePlanar_p115_taylorJetMeasure_pair k (c • μ) u hu m hm hScaled G hG 1 hG₁,
      referencePlanar_p115_taylorJetMeasure_pair k μ u hu m hm hInt G hG 1 hG₁]
    exact vectorIntegral_smul_complexMeasure μ c f hf hfI
  simpa only [G, B, VectorMeasure.integral_indicator_const _ hS,
    ContinuousLinearMap.mul_apply', one_mul, _root_.smul_apply, smul_eq_mul] using h

/-- A carry or marked Taylor branch preserves a complex field
multiplication on the incoming measure. -/
theorem NativePositionTrim.marked_measure_plane_complex_smul
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f 1 dirs)
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hLin : ∀ (pin : Fin f ⊕ Fin 1) (i : Fin f) (a : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x pin) a) U.variation)
    (b : trim.Branch) (c : ℂ) :
    trim.measure nativePositionTrimGeometryP (c • U) b =
      c • trim.measure nativePositionTrimGeometryP U b := by
  cases trim with
  | keep => rfl
  | quadratic _ hm _ => omega
  | slope _ hm _ => omega
  | quartic _ hm _ => omega
  | marked _ hm _ =>
    let pin : Fin f ⊕ Fin 1 := .inr (Fin.cast hm.symm 0)
    let i : Fin f × Fin 2 := b
    let u : ((Fin f ⊕ Fin 1) → ℝ × ℝ) → ((Fin f ⊕ Fin 1) → ℝ × ℝ) :=
      referenceUV_reanchor pin
    let m (x : (Fin f ⊕ Fin 1) → ℝ × ℝ) := nativePositionQuadraticComponent (u x (.inl i.1)) i.2
    have hu : Measurable u := referenceUV_reanchor_measurable _
    have hm' : Measurable m := by
      have h := (measurable_pi_apply (.inl i.1 : Fin f ⊕ Fin 1)).comp hu
      rcases i with ⟨i, a⟩
      fin_cases a
      · exact h.fst
      · exact h.snd
    exact referencePlanar_taylorJetMeasure_complex_smul 0 U u hu m hm' (hLin pin i.1 i.2) c

/-- At fixed geometry the marked Wick branch depends on the incoming
field factor through the degree of its source root. The degree in this
factor belongs to the incoming slot. -/
theorem NativePositionRetainedSubset.marked_trimmedCoefficient_rootFactor
    {r : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (G : NativePositionShellGeometry)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keep : Fin 1 → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    (κ R : ℝ) (hκ : 0 ≤ κ) (hR : 0 < R)
    (x : ℂ) (br : (K.trim dirs (by omega : (1 : ℕ) ≤ 1)).Branch) :
    let η := K.coefficient G 0 dirs keep U (fun _ => 1) 1
    (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂η.variation) < ⊤ →
    K.trimmedCoefficient G nativePositionTrimGeometryP 0 dirs keep (by omega) U
      (Fin.cases x (fun _ => 1)) 1 1 br =
      x^(f 0/2) • K.trimmedCoefficient G nativePositionTrimGeometryP 0 dirs keep (by omega) U
        (fun _ => 1) 1 1 br := by
  intro η hη
  obtain ⟨hFin, hLin, _⟩ := planeTrimCoordinateMoments_of_scaledSteinerMass η K.degree_pos κ R hκ hR hη
  letI := hFin
  unfold NativePositionRetainedSubset.trimmedCoefficient
  simp only [inv_one, one_pow, one_smul]
  conv_lhs => rw [NativePositionRetainedSubset.coefficient_eq_smul_unit]
  simp only [one_mul, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ, one_pow,
    Finset.prod_const_one, mul_one]
  exact (K.trim dirs (by omega)).marked_measure_plane_complex_smul η hLin br (x^(f 0/2))

end TiltedIsing.Impl.Reference.Packet7R1
