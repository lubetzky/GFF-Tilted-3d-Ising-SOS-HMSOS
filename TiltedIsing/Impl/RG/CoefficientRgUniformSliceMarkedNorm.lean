-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceMixedSource
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialReadoutUniform
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceZeroRooted
import Mathlib.Tactic

/-! # One initial source readout bound across the moving first-step classes -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge Dimers
open scoped ENNReal

/-- The same initial marked norm controls all members of moving
classes with common spatial reserves. The source radius and norm bound
precede the temperature and class (Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem movingFirstStepBulkKernel_markedNorm_slice_uniform_of_inputs_and_externalInputs
    [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*}
    {C : ι → FirstStepFamilyConstants} {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    {P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) 1 P₀ d G E a₀ M R) :
    ∃ (a : {x : ℝ // 0 < x}) (ρ : NNReal) (B : ℝ≥0∞), 0 < ρ ∧ B < ⊤ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ, ∀ i (y : α i),
      ∀ (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
        firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (K i) L T sites y)
          a ⟨1, zero_lt_one⟩ ρ ≤ B := by
  obtain ⟨u, a, r, hu, ha, hae, ha₁, hr, _, L, T, M₀, hM₀, hcriterion⟩ :=
    coefficientRgSourceCombinedSpatial_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K F h
  let B₀ := 2 * (M₀ * (18 * ENNReal.ofReal (Real.exp (2 * a))))
  let B₁ := M₀ * (1 + 36 * ENNReal.ofReal (Real.exp (2 * a)))
  refine ⟨⟨a, ha⟩, ⟨r, hr.le⟩, B₀ + B₁, hr, lt_top_iff_ne_top.mpr ?_, ?_⟩
  · exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top hM₀
          (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)),
        ENNReal.mul_ne_top hM₀ (ENNReal.add_ne_top.mpr
          ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top⟩)⟩
  filter_upwards [hcriterion] with β hβcriterion
  intro hβ ξ hξ Q i y L' T' sites
  let D := K i
  let c : {x : ℝ // 0 < x} := ⟨1, zero_lt_one⟩
  have han := hae.trans (h.external_exponent i)
  obtain ⟨W, B, hgram, _⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu y
  obtain ⟨hdet, hseries⟩ := hβcriterion hβ ξ hξ Q i y W B hgram (fun _ => 1) (by simp)
  obtain ⟨hactive, hrooted⟩ := movingFirstStepRootedCriterion_of_finiteCarriers
    Q D L (T i) y a 1 hr W B hdet hseries
  have hsum (J : Finset FirstSourceEdge) :
      MovingFirstStepSourceDoubleSummable Q D L (T i) sites y r J :=
    movingFirstStepSourceDoubleSummable_of_finiteCarrierCriterion
      Q D L L (T i) (T i) sites y J ha.le hM₀ W B hgram hdet
      (hseries J
        (fun edge => ∑ e : J, if torusFirstStepSourceEdge e.val = edge then (r : ℂ) else 0)
        (fun e => if e ∈ J then (r : ℂ) else 0)
        (fun edge => movingSource_edgeSource_real_norm_le J hr.le edge)
        (fun e he => by simp [he, abs_of_pos hr]))
  have hzero := movingFirstStepSignedKernel_anchoredNorm_le_of_sourceRooted
    Q D L (T i) sites y ⟨a, ha⟩ c r hr.le han ha₁ _ _ W B hgram hactive hM₀ hrooted
  rw [movingFirstStepBulkKernel_packing_independent Q D L L' (T i) T' sites y]
  exact movingFirstStepBulkKernel_markedNorm_le_of_rooted
    Q D L (T i) sites y ⟨a, ha⟩ c ⟨r, hr.le⟩ han ha₁ hr hsum _ _ W B hgram
    hactive hzero hrooted

/-- The compact-uniform initial readout field follows from the uniform
moving-class norm at unit field weight (the proof of Proposition 5.31 [`prop:source-flow-bound`]).
The adapted dispersion and the choice of marked edge are both arbitrary. -/
theorem coefficientRgPhysicalSourceInitialReadout_slice_uniform_of_inputs_and_externalInputs
    [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*}
    {C : ι → FirstStepFamilyConstants} {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    {P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) 1 P₀ d G E a₀ M R) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange),
      ∀ (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ) (i : ι) (y : α i)
        (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
        (D : AdaptedInfraredCutoffData) (κ ρ : ℝ) (O : CoefficientRgMatchedBulkFlowOutput D κ ρ)
        (e : CoefficientRgEdge),
        ‖coefficientRgPhysicalSourceReadout D O
          (coefficientRgFirstStepSourceField (F := {e}) (movingFirstStepBulkKernel Q (K i) L T sites y)
            D.shell.p) (fun _ => 1) 0‖ ≤ B := by
  let c : {x : ℝ // 0 < x} := ⟨1, zero_lt_one⟩
  obtain ⟨a, ρ, B, hρ, hB, hnorm⟩ :=
    movingFirstStepBulkKernel_markedNorm_slice_uniform_of_inputs_and_externalInputs hexistence hparity K F h
  let f := (8 / c.val ^ 2) * (2 / (ρ : ℝ))
  refine ⟨max 1 (f * B.toReal), le_max_left _ _, ?_⟩
  filter_upwards [hnorm] with β hβnorm
  intro hβ ξ hξ Q i y L T sites D κ' ρ' O e
  have hb := hβnorm hβ ξ hξ Q i y L T sites
  have hf : 0 ≤ f := by dsimp [f]; positivity
  exact (coefficientRgPhysicalSourceReadout_zero_of_markedNorm D O _ a c ρ hρ
      (hb.trans_lt hB) e).trans
    ((mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hB.ne hb) hf).trans (le_max_right _ _))

end TiltedIsing.Impl.RG
