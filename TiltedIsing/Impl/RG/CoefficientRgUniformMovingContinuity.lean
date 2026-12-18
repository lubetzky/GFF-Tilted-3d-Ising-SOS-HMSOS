-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformMatchedEndpoint
import TiltedIsing.Impl.RG.CoefficientRgMatchedSourceProducer
import TiltedIsing.Impl.RG.CoefficientRgMovingPackingIndependence
import TiltedIsing.Impl.RG.MovingFirstIntegrationKernelEnvelope
import TiltedIsing.Impl.RG.MovingFirstIntegrationSignedKernel
import Mathlib.Tactic

/-! # Continuity of the signed first integration uniformly on the slice -/

public section

namespace TiltedIsing.Impl.RG

open Dimers Filter Grassmann Lozenge
open scoped ENNReal

/-- The numerical and spatial reserves for an anchored degree weight at
least one also serve the unit-weight coefficient of the physical action. -/
theorem CoefficientRgFirstStepSpatialUniformInputs.unitDegree
    {ι : Type*} {C : ι → FirstStepFamilyConstants} {P : ι → ℝ}
    {c P₀ d G E a₀ M R : ℝ} (h : CoefficientRgFirstStepSpatialUniformInputs C P c P₀ d G E a₀ M R)
    (hc : 1 ≤ c) : CoefficientRgFirstStepSpatialUniformInputs C P 1 P₀ d G E a₀ M R where
  numerical :=
    { h.numerical with
      degree_nonneg := by positivity
      external_cost := fun i =>
        ((firstStepFamilyExternalCostConstant_mono (C i))
          (mul_le_mul_of_nonneg_left hc (by positivity))).trans (h.numerical.external_cost i) }
  degree_nonneg := zero_le_one
  exponent_pos := h.exponent_pos
  row_exponent := h.row_exponent
  external_exponent := h.external_exponent
  external_mass := h.external_mass
  row_mass := h.row_mass

private theorem signedKernel_continuous_of_activity
    [LinearOrder FieldOccurrence] {X : Type*} {Ξ : Type} [TopologicalSpace X] [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData X C) (y₀ : X)
    (L₀ : ℕ+) (T₀ : Dimers.PlaneHoneycombMatching)
    {a u : ℝ} (ha : 0 ≤ a) (hab : 2 * a ≤ C.externalExponent) (ha₁ : 2 * a ≤ 1)
    (hfast : ∀ x, Continuous fun y => D.covariance.kernel y x)
    (hext : ∀ y, D.externalMultiplier y = D.externalMultiplier y₀)
    (A : FirstTreeCanonicalInput → ℝ≥0∞) (δ : ℝ≥0∞) (hδ : δ ≠ ⊤)
    (hA : ∀ x, firstTreePatternSeries
        (fun p : FirstTreeCanonicalInput =>
          (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
        A (firstStepFamilyEndpointEdges D (2 * a)) x ≤ δ)
    (hdet : ∀ p : FirstTreeCanonicalInput, firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L₀ T₀ p).2.2 D.weights).det ≠ 0)
    (hactivity : ∀ y, ∃ W B,
      FirstStepFamilyGramRepresentation D.covariance D.weights y (3 * C.ordinaryMass) u W B ∧
      ∀ p, firstStepFamilyCanonicalNodeActivity Q L₀ T₀ D y (fun _ => 1) a 1 W B p ≤ A p)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (U : Finset FieldOccurrence) :
    Continuous fun y => movingFirstStepSignedKernel Q D L T 1 sites y U := by
  have hcoeff : Continuous fun y => movingFirstStepSignedKernel Q D L₀ T₀ 1 sites y U := by
    apply movingFirstStepSignedKernel_continuous_of_coefficient_continuity Q D L₀ T₀ 1 sites _ U
    intro n site hinj V hV
    exact firstStepFamilyCanonicalSourceCoefficient_continuous_of_rootedEnvelope
      Q D y₀ L₀ T₀ (fun _ => 1) a 1 (3 * C.ordinaryMass) u ha hab ha₁ zero_le_one
      hfast hext hdet A δ hδ hactivity hA site hinj V hV
  exact hcoeff.congr fun y => congrFun
      (movingFirstStepSignedKernel_packing_independent Q D L₀ L T₀ T 1 sites y).symm U

private theorem signedKernel_continuous_of_sliceDomination
    [LinearOrder FieldOccurrence] {X : Type*} {Ξ : Type} [TopologicalSpace X] [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData X C) (y₀ : X)
    (L₀ : ℕ+) (T₀ : Dimers.PlaneHoneycombMatching)
    {a u : ℝ} (ha : 0 ≤ a) (hab : 2 * a ≤ C.externalExponent) (ha₁ : 2 * a ≤ 1) (hu : 0 < u)
    (hfast : ∀ x, Continuous fun y => D.covariance.kernel y x)
    (hext : ∀ y, D.externalMultiplier y = D.externalMultiplier y₀)
    (thin fat : RGPlanarPattern → ℝ≥0∞) (δ : ℝ≥0∞) (hδ : δ ≠ ⊤)
    (hA : ∀ x, firstTreePatternSeries
        (fun p : FirstTreeCanonicalInput =>
          (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
        (fun p => Bool.recOn p.2 (thin p.1) (fat p.1))
        (firstStepFamilyEndpointEdges D (2 * a)) x ≤ δ)
    (hdom : ∀ y W B, FirstStepFamilyGramRepresentation D.covariance D.weights y
        (3 * C.ordinaryMass) u W B →
      (∀ p : FirstTreeCanonicalInput, firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L₀ T₀ p).2.2 D.weights).det ≠ 0) ∧
      (∀ P, firstStepFamilyCanonicalNodeActivity Q L₀ T₀ D y (fun _ => 1) a 1 W B (P, false) ≤ thin P) ∧
      ∀ P, firstStepFamilyCanonicalNodeActivity Q L₀ T₀ D y (fun _ => 1) a 1 W B (P, true) ≤ fat P)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (U : Finset FieldOccurrence) :
    Continuous fun y => movingFirstStepSignedKernel Q D L T 1 sites y U := by
  obtain ⟨W, B, hgram, _⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu y₀
  have hdet (p : FirstTreeCanonicalInput)
      (hp : firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) p ≠ 0) :
      (selectedPatchMatrix (firstTreeCanonicalInputData L₀ T₀ p).2.2 D.weights).det ≠ 0 :=
    by with_reducible_and_instances exact (hdom y₀ W B hgram).1 p hp
  with_reducible_and_instances
    refine signedKernel_continuous_of_activity Q D y₀ L₀ T₀ (a := a) (u := u) ha hab ha₁ hfast hext
      (fun p => Bool.recOn p.2 (thin p.1) (fat p.1)) δ hδ hA hdet ?_ L T sites U
  intro y
  obtain ⟨W, B, hgram, _⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu y
  obtain ⟨_, hthin, hfat⟩ := hdom y W B hgram
  refine ⟨W, B, hgram, ?_⟩
  rintro ⟨p, tag⟩
  cases tag
  · simpa only using hthin p
  · simpa only using hfat p

/-- The actual signed coefficients are continuous on each moving chart.
The temperature threshold is selected once for all classes and sector
parameters. The same rooted series dominates the signed terms at every
point of an individual chart (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgMovingFirstStep_continuous_uniform_of_spatialInputs
    [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*} [∀ i, TopologicalSpace (α i)] {C : ι → FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    {c P₀ d G E a₀ M R : ℝ} (hc : 1 ≤ c)
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) c P₀ d G E a₀ M R)
    (y₀ : ∀ i, α i)
    (hfast : ∀ i x, Continuous fun y => (K i).covariance.kernel y x)
    (hext : ∀ i y, (K i).externalMultiplier y = (K i).externalMultiplier (y₀ i)) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
        ∀ (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ) i (L : ℕ+)
          (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (U : Finset FieldOccurrence),
          Continuous fun y => movingFirstStepSignedKernel Q (K i) L T 1 sites y U := by
  obtain ⟨u, a, H, hu, ha, hae, ha₁, _, L₀, T₀, _, hrow, hdom⟩ :=
    coefficientRgCanonicalDomination_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K F (h.unitDegree hc)
  let P := P₀ / 2
  have hP : 0 < P := half_pos h.numerical.pressure_pos
  obtain ⟨E', cd, _, _, hrate⟩ :=
    firstTreeAdmissiblePatternSeries_rate_uniform_of_row F.bulkDiagonal H P hP
      (8 * max 1 R) (by positivity)
  filter_upwards [hdom, hrate] with β hdom hrate
  intro hβ ξ hξ Q i L T sites U
  let k := firstStepFamilyEndpointEdges (K i) (2 * a)
  let δ := ENNReal.ofReal (E' * Real.exp (-cd * Real.rpow β (2 / 5)))
  let thin := firstTreeThinPatternActivity F.bulkDiagonal β H
  let fat := firstTreeFatPatternActivity F.bulkDiagonal β ξ P
  have hroot (x : HexVertex) :
      firstTreePatternSeries
        (fun p : FirstTreeCanonicalInput =>
          (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
        (fun p => Bool.recOn p.2 (thin p.1) (fat p.1)) k x ≤ δ := by
    have hrow' (z : HexVertex) : (∑' w, k z w) ≤ ENNReal.ofReal (8 * max 1 R) := by
      apply (hrow i z).trans
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    have hseries := firstTreeCanonicalPatternSeries_le
      (fun p => Bool.recOn p.2 (thin p.1) (fat p.1)) F.bulkDiagonal β H ξ P
      (fun _ => le_rfl) (fun _ => le_rfl) k x
    exact hseries.trans (hrate (F.bulkDiagonal_mem_betaRange hβ) ξ (F.mem_parameterRange_of_slice hξ)
      k hrow' x)
  with_reducible_and_instances
    exact signedKernel_continuous_of_sliceDomination Q (K i) (y₀ i) L₀ (T₀ i)
      (a := a) (u := u) ha.le (hae.trans (h.external_exponent i)) ha₁ hu (hfast i) (hext i)
      thin fat δ ENNReal.ofReal_ne_top hroot
      (fun y W B hgram => hdom hβ ξ hξ Q i y W B hgram (fun _ => 1) (fun _ => norm_one)) L T sites U

end TiltedIsing.Impl.RG
