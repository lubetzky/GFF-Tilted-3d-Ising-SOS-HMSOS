-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.MarkedUVPositionDegreeMass
public import TiltedIsing.Impl.Reference.MarkedUVWeightedSourceRow
public import TiltedIsing.Impl.Reference.MarkedUVSamplerControl
public import TiltedIsing.Impl.Reference.SelectedMarkedUVEndpoint
public import TiltedIsing.Impl.RG.JetKernelRelativeMass
import Mathlib.Tactic

/-! # The norm of a marked UV readout, from the weighted rows of its measures

The marked analogue of `referencePlanar_markRelative_mass_le`: the dimensionless norm of
`markedUVRead G μ` is at most the degree-weighted chart-mapped source-position rows of the
measures `μ f β`. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference.GMT20Parameters

/-- The absolute sampled source-position readout of the chart-mapped image of an arbitrary
marked measure. -/
noncomputable def markedUVSourcePositionRowOf
    (G : AdaptedInfraredCutoffData) (n : ℕ) (κJet scale : ℝ) (k : ℝ × ℝ → ℂ)
    (ν : VectorMeasure ((Fin (n + 1) ⊕ Fin 1) → ℝ × ℝ) ℂ) : ℝ≥0∞ :=
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G)
    (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)).symm
  let E (x : (Fin (n + 1) ⊕ Fin 1) → ℝ × ℝ) : Fin (n + 2) → ℝ × ℝ :=
    Fin.snoc (fun i => e (x (.inl i))) (e (x (.inr 0)))
  ∑' y : RGAnchoredPositionTuple n, ∑' b : ℤ × ℤ,
    ENNReal.ofReal (jetPositionWeight κJet scale y.val) *
      ‖referencePlanar_sampledValue k (ν.map E) (Fin.snoc y.val b)‖ₑ

/-- The chart-mapped source-position row of any finite pinned marked measure is bounded by
the Steiner mass of the measure, with the sampler row constant to the power `n + 2` and the
square of the chart distortion. -/
theorem markedUVSourcePositionRowOf_le_of_pinned
    (G : AdaptedInfraredCutoffData) (n : ℕ)
    (κ κBase κJet scale L : ℝ) (hκ : 0 ≤ κ)
    (hκJet : 0 ≤ κJet) (hscale : 0 ≤ scale) (hL : 1 ≤ L)
    (hChart : ‖((nativeUVC3PositionEquiv (packet7C3Parameters G)
      (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)).symm).toContinuousLinearMap‖ ≤ L)
    (hExponent : Real.sqrt L * κ ≤ κBase)
    (hJetExponent : κJet * Real.sqrt scale ≤ 2 * κ)
    (k : ℝ × ℝ → ℂ) (hk : Measurable k) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ,
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x
        (rgIntegerDisplacement z)) *
        ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ B)
    (μ : VectorMeasure ((Fin (n + 1) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation]
    (hsource : ∀ᵐ x ∂μ.variation, x (.inr 0) = 0) :
    markedUVSourcePositionRowOf G n κJet scale k μ ≤
      B ^ (n + 2) * ENNReal.ofReal (L ^ 2) *
        ∫⁻ x, referencePlanar_steinerWeight κBase x ∂μ.variation := by
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G)
    (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)).symm
  let E0 (x : (Fin (n + 1) ⊕ Fin 1) → ℝ × ℝ) : Fin (n + 2) → ℝ × ℝ :=
    Fin.snoc (fun i => x (.inl i)) (x (.inr 0))
  let E (x : (Fin (n + 1) ⊕ Fin 1) → ℝ × ℝ) : Fin (n + 2) → ℝ × ℝ :=
    Fin.snoc (fun i => e (x (.inl i))) (e (x (.inr 0)))
  have hE : Measurable E := by
    apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [E, Fin.snoc_last]
      exact e.continuous.measurable.comp
        (measurable_pi_apply (Sum.inr (0 : Fin 1)))
    · simp only [E, Fin.snoc_castSucc]
      exact e.continuous.measurable.comp (measurable_pi_apply (Sum.inl j))
  have hset : MeasurableSet
      {x : Fin (n + 2) → ℝ × ℝ | x (Fin.last (n + 1)) = 0} :=
    measurableSet_eq_fun (measurable_pi_apply (Fin.last (n + 1))) measurable_const
  have hpinMap : ∀ᵐ x ∂μ.variation.map E, x (Fin.last (n + 1)) = 0 := by
    apply (ae_map_iff hE.aemeasurable hset).2
    filter_upwards [hsource] with x hx
    simp only [E, Fin.snoc_last, hx, map_zero]
  let finiteMapped : IsFiniteMeasure (μ.map E).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hpin : ∀ᵐ x ∂(μ.map E).variation, x (Fin.last (n + 1)) = 0 :=
    (ae_mono VectorMeasure.variation_map_le) hpinMap
  have hE0 : Measurable E0 := by
    apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [E0, Fin.snoc_last]
      exact measurable_pi_apply (Sum.inr (0 : Fin 1))
    · simp only [E0, Fin.snoc_castSucc]
      exact measurable_pi_apply (Sum.inl j)
  have hEcomp (x : (Fin (n + 1) ⊕ Fin 1) → ℝ × ℝ) :
      E x = e ∘ E0 x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [E, E0]
    · simp [E, E0]
  have hImage (x : (Fin (n + 1) ⊕ Fin 1) → ℝ × ℝ) :
      Finset.univ.image (E0 x) = Finset.univ.image x := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      cases i using Fin.lastCases with
      | last => exact ⟨Sum.inr 0, by simpa [E0] using hi⟩
      | cast j => exact ⟨Sum.inl j, by simpa [E0] using hi⟩
    · rintro ⟨i, hi⟩
      cases i with
      | inl j => exact ⟨j.castSucc, by simpa [E0] using hi⟩
      | inr j =>
        fin_cases j
        exact ⟨Fin.last (n + 1), by simpa [E0] using hi⟩
  have hReindex (x : (Fin (n + 1) ⊕ Fin 1) → ℝ × ℝ) :
      referencePlanar_steinerWeight κBase (E0 x) =
        referencePlanar_steinerWeight κBase x := by
    unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
    exact congrArg (fun S : Finset (ℝ × ℝ) =>
      ENNReal.ofReal (referenceUV_steinerWeight κBase S)) (hImage x)
  have hWeight (x : (Fin (n + 1) ⊕ Fin 1) → ℝ × ℝ) :
      referencePlanar_steinerWeight κ (E x) ≤
        ENNReal.ofReal (L ^ 2) * referencePlanar_steinerWeight κBase x := by
    rw [hEcomp]
    calc
      referencePlanar_steinerWeight κ (e ∘ E0 x) ≤
          ENNReal.ofReal (L ^ 2) * referencePlanar_steinerWeight κBase (E0 x) :=
        referencePlanar_steinerWeight_positionMap_le e κ κBase hκ L hL hChart
          hExponent (E0 x)
      _ = ENNReal.ofReal (L ^ 2) * referencePlanar_steinerWeight κBase x := by
        rw [hReindex]
  have hMappedMass :
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂(μ.map E).variation) ≤
        ENNReal.ofReal (L ^ 2) *
          ∫⁻ x, referencePlanar_steinerWeight κBase x ∂μ.variation := by
    calc
      _ ≤ ∫⁻ x, referencePlanar_steinerWeight κ x ∂Measure.map E μ.variation :=
        lintegral_mono' VectorMeasure.variation_map_le le_rfl
      _ = ∫⁻ x, referencePlanar_steinerWeight κ (E x) ∂μ.variation :=
        lintegral_map (referencePlanar_steinerWeight_measurable κ) hE
      _ ≤ ∫⁻ x, ENNReal.ofReal (L ^ 2) *
          referencePlanar_steinerWeight κBase x ∂μ.variation :=
        lintegral_mono hWeight
      _ = ENNReal.ofReal (L ^ 2) *
          ∫⁻ x, referencePlanar_steinerWeight κBase x ∂μ.variation := by
        rw [← lintegral_const_mul _ (referencePlanar_steinerWeight_measurable κBase)]
  have hrows := markedUV_sampledValue_weightedSourceSite_le_of_lastPinnedVariation
    κ κJet scale hκ hκJet hscale hJetExponent k hk B hB hrow (μ.map E) hpin
  calc
    _ ≤ B ^ (n + 2) *
        ∫⁻ x, referencePlanar_steinerWeight κ x ∂(μ.map E).variation := hrows
    _ ≤ B ^ (n + 2) * (ENNReal.ofReal (L ^ 2) *
        ∫⁻ x, referencePlanar_steinerWeight κBase x ∂μ.variation) :=
      mul_le_mul' le_rfl hMappedMass
    _ = B ^ (n + 2) * ENNReal.ofReal (L ^ 2) *
        ∫⁻ x, referencePlanar_steinerWeight κBase x ∂μ.variation := by ac_rfl

/-- The phase-twisted lattice sum is bounded by the sum of absolute values. -/
theorem enorm_tsum_mul_phase_le (X : ℤ × ℤ → ℂ) :
    ‖∑' b : ℤ × ℤ, X b * o4WardSamplingPhase 0 (rgIntegerDisplacement b)‖ₑ ≤
      ∑' b : ℤ × ℤ, ‖X b‖ₑ :=
  enorm_tsum_le_tsum_enorm.trans (le_of_eq (tsum_congr fun b => by
    rw [enorm_mul, ← ofReal_norm (o4WardSamplingPhase 0 (rgIntegerDisplacement b)),
      o4WardSamplingPhase_norm, ENNReal.ofReal_one, mul_one]))

/-- The marked analogue of `referencePlanar_markRelative_mass_le`: the dimensionless norm of
the readout of a family of marked measures is at most the degree-weighted chart-mapped
source-position rows of the measures, with the physical field factor. -/
theorem markedUVRead_normAt_le (G : AdaptedInfraredCutoffData) (μ : MarkedMeasures)
    (κ ρ s : ℝ) :
    (markedUVRead G μ).normAt κ ρ s ≤
      ∑' n : ℕ, ENNReal.ofReal (ρ ^ (n + 2) * s ^ (((n : ℝ) + 2) / 2 - 2)) *
        (‖(packet7C3SeedPhysicalFactor G (n + 1 + 1) : ℂ)‖ₑ *
          ∑ β : Fin (n + 1 + 1) → Bool × Bool,
            markedUVSourcePositionRowOf G (n + 1) κ s
              ((jetF54SamplingKernel G).kernel G.shell 0) (μ (n + 1 + 1) β)) := by
  classical
  unfold markedUVRead
  refine (JetKernel.ofRelative_normAt_le _ _ κ ρ s).trans (ENNReal.tsum_le_tsum fun n => ?_)
  refine mul_le_mul' le_rfl ?_
  have hfac0 : ((n + 2).factorial : ℝ≥0∞) ≠ 0 := by simp [Nat.factorial_ne_zero]
  have hfact : ((n + 2).factorial : ℝ≥0∞) ≠ ⊤ := by simp
  suffices h : ∀ X : ℝ≥0∞, ∀ Y : ℝ≥0∞, X ≤ ((n + 2).factorial : ℝ≥0∞) * Y →
      ((n + 2).factorial : ℝ≥0∞)⁻¹ * X ≤ Y by
    refine h _ _ ?_
    unfold jetRelativeMass
    simp only []
    let g : (Fin (n + 1 + 1) → Fin 4) → (Fin (n + 1 + 1) → JetLeg) :=
      fun ℓ i => (ℓ i, JetMultiIndex.zero)
    have hg : Function.Injective g := fun _ _ h =>
      funext fun i => congrArg Prod.fst (congrFun h i)
    rw [← hg.tsum_eq]
    · rw [tsum_fintype]
      let σ : (Fin (n + 1 + 1) → Fin 4) → (Fin (n + 1 + 1) → Bool × Bool) := fun ℓ =>
        (packet7C3SeedLabelEquiv G (n + 1 + 1))
          fun i => referenceTorus_jetToLabel (ℓ i)
      have hσ : Function.Bijective σ :=
        ((packet7C3SeedLabelEquiv G (n + 1 + 1)).bijective).comp
          (Equiv.piCongrRight fun _ : Fin (n + 1 + 1) => referenceTorus_labelEquiv.symm).bijective
      refine le_trans (Finset.sum_le_sum (g := fun ℓ => ((n + 2).factorial : ℝ≥0∞) *
        (‖(packet7C3SeedPhysicalFactor G (n + 1 + 1) : ℂ)‖ₑ *
          markedUVSourcePositionRowOf G (n + 1) κ s
            ((jetF54SamplingKernel G).kernel G.shell 0) (μ (n + 1 + 1) (σ ℓ)))) fun ℓ _ => ?_) ?_
      · have hif : ∀ i, (g ℓ i).2 = JetMultiIndex.zero := fun i => rfl
        have hord : jetWordOrder (g ℓ) = 0 := Finset.sum_eq_zero fun i _ => rfl
        simp only [if_pos hif, hord, pow_zero, one_mul]
        unfold markedUVSourcePositionRowOf
        simp only []
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun z => ?_
        have hn : ‖((n + 1 + 1).factorial : ℂ)‖ₑ = ((n + 2).factorial : ℝ≥0∞) := by
          rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
        rw [enorm_mul, enorm_mul, hn, ENNReal.tsum_mul_left]
        refine le_trans (mul_le_mul' (mul_le_mul' le_rfl (enorm_tsum_mul_phase_le _)) le_rfl)
          (le_of_eq ?_)
        ring
      · rw [← Finset.mul_sum, ← Finset.mul_sum]
        have hsum : ∑ ℓ, markedUVSourcePositionRowOf G (n + 1) κ s
            ((jetF54SamplingKernel G).kernel G.shell 0) (μ (n + 1 + 1) (σ ℓ)) =
            ∑ β, markedUVSourcePositionRowOf G (n + 1) κ s
            ((jetF54SamplingKernel G).kernel G.shell 0) (μ (n + 1 + 1) β) :=
          Fintype.sum_bijective σ hσ _ _ (fun _ => rfl)
        rw [hsum]
    · intro a ha
      by_contra hna
      apply ha
      have hz : ¬ ∀ i, (a i).2 = JetMultiIndex.zero := by
        intro hall
        exact hna ⟨fun i => (a i).1, funext fun i => Prod.ext rfl (hall i).symm⟩
      simp only [hz, ite_false, enorm_zero, zero_mul, tsum_zero]
  intro X Y h
  calc ((n + 2).factorial : ℝ≥0∞)⁻¹ * X ≤ ((n + 2).factorial : ℝ≥0∞)⁻¹ *
        (((n + 2).factorial : ℝ≥0∞) * Y) := mul_le_mul' le_rfl h
    _ = Y := by rw [← mul_assoc, ENNReal.inv_mul_cancel hfac0 hfact, one_mul]

end TiltedIsing.Impl.Reference.Packet7R1
