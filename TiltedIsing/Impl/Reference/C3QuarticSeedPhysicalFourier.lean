-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSeedFourierLimit
public import TiltedIsing.Impl.Reference.C3QuarticSeedVariationLimit
public import TiltedIsing.Impl.Reference.C3QuarticSampledSeed
public import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
import TiltedIsing.Impl.RG.ReferencePlanarEndpointSupport
import Mathlib.Tactic

/-! # The signed UV leaf limit in physical quasi-momentum coordinates -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem etvDist_map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : VectorMeasure X ℂ) (φ : X → Y) (hφ : Measurable φ) :
    VectorMeasure.etvDist (μ.map φ) (ν.map φ) ≤ VectorMeasure.etvDist μ ν := by
  have hsub : μ.map φ - ν.map φ = (μ - ν).map φ := by
    ext E hE
    simp only [sub_apply, VectorMeasure.map_apply _ hφ hE]
  rw [VectorMeasure.etvDist, VectorMeasure.etvDist, hsub]
  refine (VectorMeasure.variation_map_le univ).trans_eq ?_
  rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ]

/-- Uniform convergence of the signed UV leaf symbol after physical
length and chirality transport. The degree is arbitrary and the momentum
tuples need no fixed lower bound on their distance from zero. -/
theorem packet7C3PhysicalEndpointSymbol_tendstoUniformly_of_etvDist
    {ι : Type*} (l : Filter ι) (G : AdaptedInfraredCutoffData)
    (U : ι → ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (n : ℕ) (α : Fin (n+2) → Fin 4)
    (hU : ∀ᶠ i in l, ∀ b, IsFiniteMeasure (U i (n+2) b).variation)
    (hV : ∀ b, IsFiniteMeasure (V (n+2) b).variation)
    (hLim : ∀ b, Tendsto (fun i => VectorMeasure.etvDist (U i (n+2) b) (V (n+2) b)) l (𝓝 0)) :
    TendstoUniformly (fun i =>
      o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients G (U i)) (n+1) α)
      (o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients G V) (n+1) α) l := by
  classical
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  let φ (x : (Fin (n+2) ⊕ Fin 0) → ℝ × ℝ) := e ∘ x
  have hφ : Measurable φ :=
    Measurable.of_eval fun k => e.continuous.measurable.comp (measurable_pi_apply k)
  let ψ := referenceTorus_dropSources (n+2)
  have hψ : Measurable ψ := referenceTorus_dropSources_measurable _
  let β (b : Fin (n+2) → Fin 4) :=
    packet7C3SeedLabelEquiv G (n+2) (referenceTorus_jetToLabel ∘ b)
  have hform (N) (b : Fin (n+2) → Fin 4) :
      referencePlanar_endpointMarks (packet7C3OrdinaryPhysicalCoefficients G N) (n+1) b =
        if Even (n+2) then ((N (n+2) (β b)).map φ).map ψ else 0 := by
    simp only [referencePlanar_endpointMarks, referenceTorus_uvLimitMarkMeasure,
      packet7C3OrdinaryPhysicalCoefficients, φ, ψ, β, e]
  have hfinite (N) (hN : ∀ b, IsFiniteMeasure (N (n+2) b).variation)
      (b : Fin (n+2) → Fin 4) :
      IsFiniteMeasure
        (referencePlanar_endpointMarks (packet7C3OrdinaryPhysicalCoefficients G N) (n+1) b).variation := by
    rw [hform]
    split_ifs
    · let finiteSource := hN (β b)
      let finitePhysical : IsFiniteMeasure ((N (n+2) (β b)).map φ).variation :=
        isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
      exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    · rw [VectorMeasure.variation_zero]
      infer_instance
  apply packet7C3ContinuumEndpointSymbol_tendstoUniformly_of_etvDist l _ _ (n+1) α
    (hU.mono fun i hi => hfinite (U i) hi) (hfinite V hV)
  intro b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLim (β b)) (fun _ => zero_le) ?_
  intro i
  simp only [hform]
  split_ifs
  · exact (etvDist_map_le _ _ ψ hψ).trans (etvDist_map_le _ _ φ hφ)
  · simp

/-- Evaluating the coupling series and changing to the physical momentum
coordinates preserve the signed Fourier limit, with the native degree
factor kept at each leaf (§5.7.1 [`sec:sharp-source-flow`]). The dominating series is
required degree by degree, before the choice of retained momenta. -/
theorem packet7C3EvaluatedPhysicalEndpointSymbol_tendstoUniformly_of_orderMass
    {ι : Type*} (l : Filter ι) (G : AdaptedInfraredCutoffData) (u : ℂ)
    (U : ι → ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hU : ∀ i f β, (∑' r : ℕ, (u^(r+1) • U i f β (r+1)).variation univ) ≠ ⊤)
    (hV : ∀ f β, (∑' r : ℕ, (u^(r+1) • V f β (r+1)).variation univ) ≠ ⊤)
    (n : ℕ) (α : Fin (n+2) → Fin 4) (a : ℕ → ℝ≥0∞)
    (ha : (∑' r, a r) ≠ ⊤)
    (hdom : ∀ β, ∀ᶠ i in l, ∀ r : ℕ, ‖u^(r+1)‖ₑ * VectorMeasure.etvDist
      (U i (n+2) β (r+1)) (V (n+2) β (r+1)) ≤ a r)
    (hLim : ∀ β r, Tendsto (fun i =>
      VectorMeasure.etvDist (U i (n+2) β r) (V (n+2) β r)) l (𝓝 0)) :
    let ν i f β := (packet7C3SeedPhysicalFactor G f : ℂ) •
      referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • U i f β (r+1)) (hU i f β)
    let νPlane f β := (packet7C3SeedPhysicalFactor G f : ℂ) •
      referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • V f β (r+1)) (hV f β)
    TendstoUniformly (fun i =>
      o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients G (ν i)) (n+1) α)
      (o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients G νPlane) (n+1) α) l := by
  intro ν νPlane
  have hScale {X : Type} [MeasurableSpace X] (c : ℂ) (μ η : VectorMeasure X ℂ) :
      VectorMeasure.etvDist (c • μ) (c • η) = ‖c‖ₑ * VectorMeasure.etvDist μ η := by
    rw [VectorMeasure.etvDist, ← smul_sub, VectorMeasure.variation_smul]
    rfl
  have hScaleLim (c : ℂ) {d : ι → ℝ≥0∞} (hd : Tendsto d l (𝓝 0)) :
      Tendsto (fun i => ‖c‖ₑ * d i) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) hd (Or.inr enorm_ne_top)
  refine packet7C3PhysicalEndpointSymbol_tendstoUniformly_of_etvDist l G ν νPlane n α
    (Eventually.of_forall fun i β => ?_) (fun β => ?_) (fun β => ?_)
  · let finiteSum := referencePlanar_endpointSeries_finite _ (hU i (n+2) β)
    dsimp only [ν]
    infer_instance
  · let finiteSum := referencePlanar_endpointSeries_finite _ (hV (n+2) β)
    dsimp only [νPlane]
    infer_instance
  · simp only [ν, νPlane, hScale]
    apply hScaleLim
    exact packet7C3SeedSeries_etvDist_tendsto_of_dominated l
      (fun i r => u^(r+1) • U i (n+2) β (r+1)) (fun r => u^(r+1) • V (n+2) β (r+1))
      (fun i => hU i (n+2) β) (hV (n+2) β) a ha
      ((hdom β).mono fun i hi r => by rw [hScale]; exact hi r)
      (fun r => by simp only [hScale]; exact hScaleLim _ (hLim β (r+1)))

end TiltedIsing.Impl.Reference
