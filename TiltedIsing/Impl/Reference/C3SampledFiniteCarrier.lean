-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AntiperiodizationCalibration
public import TiltedIsing.Impl.Reference.C3NativeOccurrenceTransport
public import TiltedIsing.Impl.Reference.NativeSampledNormInstances
import TiltedIsing.Impl.RG.JetKernelNormSummability
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic

/-! # Finite-period carrier of the ordinary sampled readout -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters Packet7R1

/-- Keep every labelled sector that can contribute to the finite readout.
The cutoff is on the fermion degree alone. All derivative labels at each
retained degree use the original pinned measures. -/
@[expose] noncomputable def packet7C3SampledRetainedMeasures
    {p : Fin 2 → ℝ × ℝ} (d : ℕ) (K : JetKernel p)
    (a : Packet7C3SampledOccurrenceLabel) :
    VectorMeasure ((Fin (packet7C3SampledDegree a) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  if a.1 < 2 * (2 * d) then packet7C3SampledOrdinaryMeasures K a else 0

private theorem nativeJetMass_lt_top_of_finiteVariation {f m : ℕ}
    [Nonempty (Fin f ⊕ Fin m)]
    (L κ ρ s r : ℝ) [Fact (0 < r * L)] (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    nativeJetMass L κ ρ s r dirs U < ⊤ := by
  classical
  let W : ((Fin f ⊕ Fin m) → ReferenceUVSquareTorus (r * L)) → ℝ :=
    referenceUV_steinerTupleWeight κ
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image
    (referenceUV_steinerTupleWeight_continuous (I := Fin f ⊕ Fin m)
      (G := ReferenceUVSquareTorus (r * L)) κ).continuousOn
  have hweight (x : (Fin f ⊕ Fin m) → ℝ × ℝ) :
      referenceUV_torusSteinerWeight (r * L) κ (fun i => r • x i) ≤ ENNReal.ofReal B := by
    apply ENNReal.ofReal_le_ofReal
    exact hB (mem_image_of_mem W (mem_univ _))
  unfold nativeJetMass
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  calc
    _ ≤ ∫⁻ _x, ENNReal.ofReal B ∂U.variation := lintegral_mono hweight
    _ < ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- At a fixed period, measurable position transport of every retained
sampled sector stays in the finite-mass carrier. -/
theorem packet7C3SampledRetainedMeasures_map_mem_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p}
    {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (d : ℕ) (L κ' ρ' s' r : ℝ)
    (φ : ∀ a : Packet7C3SampledOccurrenceLabel,
      ((Fin (packet7C3SampledDegree a) ⊕ Fin 0) → ℝ × ℝ) →
      ((Fin (packet7C3SampledDegree a) ⊕ Fin 0) → ℝ × ℝ)) :
    (fun a => (packet7C3SampledRetainedMeasures d K a).map (φ a)) ∈
      nativeJetFiniteFamilies 0 packet7C3SampledDegree L κ' ρ' s' r
        packet7C3SampledDirections := by
  classical
  change nativeJetFamilyMassAt packet7C3SampledDegree L κ' ρ' s' r
    packet7C3SampledDirections
      (fun a => (packet7C3SampledRetainedMeasures d K a).map (φ a)) < ⊤
  by_cases hL : 0 < r * L
  · let periodPositive : Fact (0 < r * L) := ⟨hL⟩
    rw [nativeJetFamilyMassAt, dite_eq_left hL, nativeJetFamilyMass]
    let S : Finset Packet7C3SampledOccurrenceLabel :=
      (Finset.range (2 * (2 * d))).sigma (fun _ => Finset.univ)
    rw [tsum_eq_sum (s := S)]
    · apply ENNReal.sum_lt_top.mpr
      intro a ha
      have hd : a.1 < 2 * (2 * d) :=
        Finset.mem_range.mp (Finset.mem_sigma.mp ha).1
      rw [packet7C3SampledRetainedMeasures, ite_eq_left hd]
      let D (x : RGAnchoredPositionTuple (a.1 + 1)) :=
        K.value (a.1 + 1 + 1) a.2 x.val
      have hD : Integrable D Measure.count :=
        integrable_count_iff.mpr (hK.pinned_summable hκ hρ hs a.1 a.2)
      let μ := Measure.count.withDensityᵥ D
      have densityFinite : IsFiniteMeasure μ.variation := by
        rw [show μ = Measure.count.withDensityᵥ D from rfl, Measure.variation_withDensityᵥ hD]
        exact isFiniteMeasure_withDensity (hasFiniteIntegral_iff_enorm.mp hD.2).ne
      have sectorFinite : IsFiniteMeasure (packet7C3SampledOrdinaryMeasures K a).variation := by
        change IsFiniteMeasure ((μ.map (packet7C3SampledOccurrence (n := a.1 + 1))).variation)
        infer_instance
      have transportedFinite : IsFiniteMeasure
          ((packet7C3SampledOrdinaryMeasures K a).map (φ a)).variation := inferInstance
      have occurrencesNonempty : Nonempty (Fin (packet7C3SampledDegree a) ⊕ Fin 0) :=
        ⟨Sum.inl ⟨0, Nat.zero_lt_succ _⟩⟩
      exact nativeJetMass_lt_top_of_finiteVariation L κ' ρ' s' r _ _
    · intro a ha
      have hd : ¬ a.1 < 2 * (2 * d) := fun h =>
        ha (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr h, Finset.mem_univ _⟩)
      simp [packet7C3SampledRetainedMeasures, hd, nativeJetMass]
  · simp [nativeJetFamilyMassAt, hL]

/-- At each finite period the sampled readout belongs to the finite-mass
carrier under the existing sampled budget. -/
theorem packet7C3SampledRetainedMeasures_mem_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p}
    {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (d : ℕ) (L κ' ρ' s' r : ℝ) :
    packet7C3SampledRetainedMeasures d K ∈
      nativeJetFiniteFamilies 0 packet7C3SampledDegree L κ' ρ' s' r
        packet7C3SampledDirections := by
  simpa only [VectorMeasure.map_id] using
    packet7C3SampledRetainedMeasures_map_mem_of_finiteAt hK hκ hρ hs d L κ' ρ' s' r (fun _ => id)

/-- The sampled ordinary input on the square chart of the native
coefficient measures. The period is in the same length units on both sides. -/
@[expose] noncomputable def packet7C3SquareSampledCarrier_of_finiteAt
    (G : AdaptedInfraredCutoffData) (L κ' ρ' s' r : ℝ) {K : JetKernel G.shell.p}
    {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    nativeJetFiniteFamilies 0 packet7C3SampledDegree ((packet7InitialRadius G / 2) * L)
      κ' ρ' s' r packet7C3SampledDirections :=
  ⟨fun a => packet7C3SquareOccurrenceMeasure G
      (packet7C3SampledRetainedMeasures (irDim (packet7InitialRadius G) L) K a),
    packet7C3SampledRetainedMeasures_map_mem_of_finiteAt hK hκ hρ hs
      (irDim (packet7InitialRadius G) L) ((packet7InitialRadius G / 2) * L) κ' ρ' s' r _⟩

/-- Removing the sectors outside the finite mode readout preserves the
calibrated exterior polynomial, including every ordered coefficient. -/
theorem packet7C3ReadSampledRetainedMeasures_eq_calibratedAntiperiodization
    (G : AdaptedInfraredCutoffData) (L : ℝ) {K : JetKernel G.shell.p}
    {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    packet7C3ReadSampledOrdinaryMeasures (M := Packet7C3NativeMode G L)
      (d := irDim (packet7InitialRadius G) L) (p := G.shell.p)
      Prod.fst (packet7C3NativeModeMomentum G L)
      (packet7C3NativeModeGenerator G L)
      (fun n => (((L : ℂ) ^ 2) ^ (n + 1) * ((n + 2).factorial : ℂ))⁻¹)
      (packet7C3SampledRetainedMeasures (irDim (packet7InitialRadius G) L) K) =
      packet7C3CalibratedAntiperiodization G L K := by
  rw [← packet7C3ReadSampledOrdinaryMeasures_eq_calibratedAntiperiodization G L hK hκ hρ hs]
  classical
  unfold packet7C3ReadSampledOrdinaryMeasures packet7C3ModeSymbolPolynomial
  apply Finset.sum_congr rfl
  intro f hf
  simp only [packet7C3SampledRetainedMeasures, ite_eq_left (Finset.mem_range.mp hf)]

/-- The square-chart member used by the norm reads back to the calibrated
finite-mode sampled polynomial. -/
theorem packet7C3SquareSampledCarrier_read_eq_antiperiodization_of_finiteAt
    (G : AdaptedInfraredCutoffData) (L κ' ρ' s' r : ℝ) {K : JetKernel G.shell.p}
    {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    let U := packet7C3SquareSampledCarrier_of_finiteAt G L κ' ρ' s' r hK hκ hρ hs
    packet7C3ReadSampledOrdinaryMeasures (M := Packet7C3NativeMode G L)
      (d := irDim (packet7InitialRadius G) L) (p := G.shell.p)
      Prod.fst (packet7C3NativeModeMomentum G L)
      (packet7C3NativeModeGenerator G L)
      (fun n => (((L : ℂ) ^ 2) ^ (n + 1) * ((n + 2).factorial : ℂ))⁻¹)
      (fun a => packet7C3PhysicalOccurrenceMeasure G (U.val a)) =
      packet7C3CalibratedAntiperiodization G L K := by
  dsimp only [packet7C3SquareSampledCarrier_of_finiteAt]
  simp only [packet7C3PhysicalOccurrenceMeasure_square]
  exact packet7C3ReadSampledRetainedMeasures_eq_calibratedAntiperiodization G L hK hκ hρ hs

end TiltedIsing.Impl.Reference
