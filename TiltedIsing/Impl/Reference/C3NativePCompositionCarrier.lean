-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeSampledLattice
public import TiltedIsing.Impl.Reference.C3SampledCoefficientMeasure
public import TiltedIsing.Impl.Reference.C3NativeOccurrenceTransport
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing

/-! # The native P-composition as a signed lattice coefficient measure -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG
open Packet7R1

/-- The lattice coefficient measure obtained by composing every leg of a
native pinned coefficient with the selected C.3 reconstruction kernel.
The density at each anchored lattice tuple is the signed sampled value, so
contacts and coincident occurrences remain in the measure. -/
@[expose] noncomputable def packet7C3NativePCompositionCoefficientMeasure
    (G : AdaptedInfraredCutoffData) (j : ℕ) {n : ℕ}
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) :
    VectorMeasure ((Fin (n + 1) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  (Measure.count.withDensityᵥ
    (fun y : RGAnchoredPositionTuple n => packet7C3NativePComposition G j μ y)).map
      packet7C3SampledOccurrence

/-- Absolute summability of the P-composed rows gives finite variation of
the resulting lattice coefficient measure. -/
theorem packet7C3NativePCompositionCoefficientMeasure_finite
    (G : AdaptedInfraredCutoffData) (j : ℕ) {n : ℕ}
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    (hrows : Summable (fun y : RGAnchoredPositionTuple n =>
      ‖packet7C3NativePComposition G j μ y‖)) :
    IsFiniteMeasure (packet7C3NativePCompositionCoefficientMeasure G j μ).variation := by
  let D (y : RGAnchoredPositionTuple n) := packet7C3NativePComposition G j μ y
  have hD : Integrable D Measure.count := integrable_count_iff.mpr hrows
  have hfinite : IsFiniteMeasure (Measure.count.withDensityᵥ D).variation := by
    rw [Measure.variation_withDensityᵥ hD]
    exact isFiniteMeasure_withDensity (hasFiniteIntegral_iff_enorm.mp hD.2).ne
  change IsFiniteMeasure ((Measure.count.withDensityᵥ D).map
    packet7C3SampledOccurrence).variation
  infer_instance

/-- Pairing the native P-composed coefficient measure with a bounded
Fourier character is exactly the sum of its signed sampled rows. -/
theorem packet7C3NativePCompositionCoefficientMeasure_pairing
    (G : AdaptedInfraredCutoffData) (j : ℕ) {n : ℕ}
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    (hrows : Summable (fun y : RGAnchoredPositionTuple n =>
      ‖packet7C3NativePComposition G j μ y‖))
    (q : Fin (n + 1) → ℝ × ℝ) :
    (∫ᵛ x, (∏ i, o4WardSamplingPhase (q i) (x (.inl i)))
      ∂[ContinuousLinearMap.mul ℝ ℂ;
        packet7C3NativePCompositionCoefficientMeasure G j μ]) =
      ∑' y : RGAnchoredPositionTuple n,
        packet7C3NativePComposition G j μ y *
          ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)) := by
  let D (y : RGAnchoredPositionTuple n) := packet7C3NativePComposition G j μ y
  let occ := packet7C3SampledOccurrence (n := n)
  let phase (x : (Fin (n + 1) ⊕ Fin 0) → ℝ × ℝ) :=
    ∏ i, o4WardSamplingPhase (q i) (x (.inl i))
  have hD : Integrable D Measure.count := integrable_count_iff.mpr hrows
  have hocc : Measurable occ := measurable_of_countable _
  have hphase : Measurable phase := by
    unfold phase o4WardSamplingPhase momentumPairing
    fun_prop
  have hnorm (x) : ‖phase x‖ = 1 := by
    rw [norm_prod]
    simp only [o4WardSamplingPhase_norm, Finset.prod_const_one]
  have hphaseInt : Integrable (fun y => phase (occ y) * D y) Measure.count :=
    hD.bdd_mul (c := 1) (hphase.comp hocc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => (hnorm (occ y)).le)
  change (∫ᵛ x, phase x ∂[ContinuousLinearMap.mul ℝ ℂ;
      (Measure.count.withDensityᵥ D).map occ]) = _
  have hfinite : IsFiniteMeasure (Measure.count.withDensityᵥ D).variation := by
    rw [Measure.variation_withDensityᵥ hD]
    exact ⟨by
      simpa [MeasureTheory.withDensity_apply] using
        (show (∫⁻ y, ‖D y‖ₑ ∂Measure.count) < ⊤ from hD.2)⟩
  letI finiteDensity : IsFiniteMeasure (Measure.count.withDensityᵥ D).variation := hfinite
  have hmap : Integrable (phase ∘ occ) (Measure.count.withDensityᵥ D).variation := by
    apply Integrable.of_bound (hphase.comp hocc).aestronglyMeasurable 1
    filter_upwards [] with y
    change ‖phase (occ y)‖ ≤ 1
    exact (hnorm (occ y)).le
  calc
    _ = ∫ᵛ y, phase (occ y) ∂[ContinuousLinearMap.mul ℝ ℂ;
        Measure.count.withDensityᵥ D] :=
      VectorMeasure.integral_map hocc hphase.aestronglyMeasurable hmap
    _ = ∫ y, phase (occ y) * D y ∂Measure.count :=
      referenceUV_pair_withDensityᵥ Measure.count D hD (phase ∘ occ)
        (hphase.comp hocc) 1 (fun y => (hnorm (occ y)).le)
    _ = _ := by
      rw [integral_countable hphaseInt]
      apply tsum_congr
      intro y
      have hphase_eval : phase (occ y) =
          ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)) := by
        simp [phase, occ, packet7C3SampledOccurrence]
      simp only [MeasureTheory.count_real_singleton, one_smul]
      change phase (occ y) * D y =
        packet7C3NativePComposition G j μ y *
          ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
      rw [hphase_eval]
      exact mul_comm _ _

/-- On the plateau, the lattice coefficient measure has the same
Fourier readout as the original native signed measure, including any
contact component. -/
theorem packet7C3NativePCompositionCoefficientMeasure_fourier_readout
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j n : ℕ)
    (q : Fin (n + 1) → ℝ × ℝ)
    (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius G j)
    (hzero : ∑ i, q i = 0)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0)
    (hrows : Summable (fun y : RGAnchoredPositionTuple n =>
      ‖packet7C3NativePComposition G j
        (μ.map (fun x => (nativeUVC3PositionEquiv (packet7C3Parameters G)
          s hs).symm ∘ x)) y‖)) :
    (∫ᵛ x, (∏ i, o4WardSamplingPhase (q i) (x (.inl i)))
      ∂[ContinuousLinearMap.mul ℝ ℂ;
        packet7C3NativePCompositionCoefficientMeasure G j
          (μ.map (fun x => (nativeUVC3PositionEquiv (packet7C3Parameters G)
            s hs).symm ∘ x))]) =
      ∫ᵛ x, (∏ i, o4WardSamplingPhase (s⁻¹ • (packet7C3Parameters G).chartInv (q i))
        (x i)) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [packet7C3NativePCompositionCoefficientMeasure_pairing G j _ hrows]
  exact (packet7C3NativePComposition_fourier_readout G s hs j n q hq hzero μ hpin).2

end TiltedIsing.Impl.Reference
