-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterMarkedEnvelope
public import TiltedIsing.Impl.RG.FirstStepFamilyKernelBounds
public import TiltedIsing.Impl.RG.GeneralFamilyCompactSpatialRates
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceRootedNorm
import TiltedIsing.Impl.RG.CoefficientRgMovingSliceMarkedNorm
import TiltedIsing.Impl.RG.CoefficientRgMovingPackingIndependence
import TiltedIsing.Impl.RG.CoefficientRgUniformBulkDefectRate
import TiltedIsing.Impl.RG.CoefficientRgUniformMovingContinuity
import Mathlib.Tactic

/-! # Absolute outer tuple budgets on a single moving class -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Filter Grassmann Lozenge Weak51
open scoped ENNReal

private theorem vacuumPlanar_markedOutput_le_of_rooted
    {ι : Type*} {C : FirstStepFamilyConstants} {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (y : ι) (a c : {x : ℝ // 0 < x}) (ρ : NNReal)
    (han : 2*a.val ≤ C.externalExponent) (ha₁ : 2*a.val ≤ 1)
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation K.covariance K.weights y Cg u₀ W B)
    (hdet : ∀ p, movingSourceVertexMajorant Q K.weights (fun _ => ((ρ : ℝ) : ℂ)) p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T p).2.2 K.weights).det ≠ 0)
    {M : ℝ≥0∞}
    (hrooted : ∀ root, firstTreePatternSeries
      (fun p : FirstSourceCombinedInput =>
        (rgPlanarPatternSupportFinset (firstSourceCombinedPattern p)).image firstTreePatchVertexEquiv)
      (firstStepFamilySourceCombinedSpatialActivity id L T K y a.val c.val
        (fun p => (movingSourceVertexMajorant Q K.weights (fun _ => ((ρ : ℝ) : ℂ)) p : ℂ)) W B)
      (firstStepFamilyEndpointEdges K (2*a.val)) root ≤ M)
    (L' : ℕ+) (T' : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (n : ℕ) (root : FieldOccurrence) :
    (∑' i : FirstTreeInputTupleIndex FirstSourceCombinedInput,
      ∑' m : FirstBulkSourceMultiIndex, ∑ U : Finset (Fin (2*n)),
        let S := U.image (firstTreeWindowOutput sites n)
        if root ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
          (‖(monomialBasis n).coord U (movingSourceTupleTaylor Q K.weights m i •
            movingFirstSourceUnitTerm L' T' K y (firstTreeWindowSite sites n) i)‖ *
            c.val ^ U.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
            Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m)))
        else 0) ≤ M * (1 + 36 * ENNReal.ofReal (Real.exp (2*a.val))) := by
  simp_rw [movingFirstSourceUnitTerm_packing_independent L L' T T' K y]
  let support := fun p : FirstSourceCombinedInput =>
    (rgPlanarPatternSupportFinset (firstSourceCombinedPattern p)).image firstTreePatchVertexEquiv
  let activity := firstStepFamilySourceCombinedSpatialActivity id L T K y a.val c.val
    (fun p => (movingSourceVertexMajorant Q K.weights (fun _ => ((ρ : ℝ) : ℂ)) p : ℂ)) W B
  let k := firstStepFamilyEndpointEdges K (2*a.val)
  let weight := fun {r : ℕ} (p : Fin (r+1) → FirstSourceCombinedInput) =>
    firstTreePatternTupleWeight support activity k p
  let inputMark := fun {r : ℕ} (p : Fin (r+1) → FirstSourceCombinedInput) =>
    if root ∈ firstBulkTupleLocations p then (1 : ℝ≥0∞) else 0
  let outputMark := fun {r : ℕ} (p : Fin (r+1) → FirstSourceCombinedInput) =>
    ∑ v, ∑ x ∈ support (p v),
      firstStepFamilyCommonRootLeg K.weights (K.externalKernel y) C.externalExponent (2*a.val) root x
  rw [ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' r : ℕ, (∑' p : Fin (r+1) → FirstSourceCombinedInput,
        weight p * (inputMark p + 2 * outputMark p)) / ((r+1).factorial : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro r
      rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      exact ENNReal.tsum_le_tsum fun p =>
        movingFirstStepTaylorTuple_spatial_bound Q K L T y a.val c.val ρ
          a.property.le c.property.le ρ.property han ha₁ sites n root Cg u₀ W B hgram hdet ⟨r,p⟩
    _ = (∑' r : ℕ, (∑' p : Fin (r+1) → FirstSourceCombinedInput, weight p * inputMark p) /
          ((r+1).factorial : ℝ≥0∞)) +
        2 * (∑' r : ℕ, (∑' p : Fin (r+1) → FirstSourceCombinedInput, weight p * outputMark p) /
          ((r+1).factorial : ℝ≥0∞)) := by
      have he (r : ℕ) (p : Fin (r+1) → FirstSourceCombinedInput) :
          weight p * (inputMark p + 2 * outputMark p) =
            weight p * inputMark p + 2 * (weight p * outputMark p) := by ring
      simp only [he, div_eq_mul_inv, add_mul, mul_assoc, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ ≤ M + 2 * (M * (18 * ENNReal.ofReal (Real.exp (2*a.val)))) := by
      apply add_le_add
      · exact firstBulkInputRootSeries_bound id activity k (firstStepFamilyEndpointEdges_symm K _)
          root M hrooted
      · exact mul_le_mul_of_nonneg_left
          (firstStepFamilyCommonOutputRootSeries_bound support activity k
            (firstStepFamilyEndpointEdges_symm K _) K.weights (K.externalKernel y)
            C.externalExponent (2*a.val) C.externalExponent_pos.le (K.external_summable y)
            root M hrooted) bot_le
    _ = _ := by ring

/-- The ordinary and marked absolute outer tuple estimates hold at the same
exponent and on every packing of the selected class. The ordinary budget
decays with temperature. The positive source radius and the marked budget
are fixed before temperature. -/
theorem vacuumPlanar_outerAbsoluteBudgets_of_spatialInputs
    [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*}
    {C : ι → FirstStepFamilyConstants} {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    (b : {x : ℝ // 0 < x}) (hb : 1 ≤ b.val) {P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) b.val P₀ d G E a₀ M R) :
    ∃ (a : {x : ℝ // 0 < x}) (ρ : NNReal) (B : ℝ≥0∞) (Rsrc : ℝ),
      0 < ρ ∧ B < ⊤ ∧ 0 < Rsrc ∧
      ∀ δ > (0 : ℝ), ∀ᶠ β : ℝ in atTop,
        ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
          (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
          (i : ι) (z : α i) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
          (∀ n (root : Fin (2*n)),
            (∑' j : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
              firstTreeMarkedPolynomialNorm (firstStepFamilyCanonicalSourceSeriesTerm Q L T (K i) z
                1 b.val (firstTreeWindowSite sites n) j) (firstTreeWindowOutput sites n)
                a.val root) ≤ ENNReal.ofReal δ) ∧
          firstBulkSourceMarkedAbsoluteSeries (movingFirstStepMarkedTuple Q (K i) L T sites z)
            a b ρ ≤ B ∧
          (∀ J, MovingFirstStepSourceDoubleSummable Q (K i) L T sites z Rsrc J) := by
  obtain ⟨u, a, r, hu, ha, hae, ha₁, hr, _, _, L₀, T₀, C₀, q, H, hC₀, hq, hH,
    row, hrow, hrow', _, hcriterion⟩ :=
    sourceCombinedSpatialRate_slice_uniform_of_inputs_and_externalInputs hexistence hparity K F h
  obtain ⟨Rsrc, hRsrc, hdouble⟩ := coefficientRgMovingSourceDoubleSummable_uniform_of_inputs_and_externalInputs
    hexistence hparity K F (h.unitDegree hb)
  let A : {x : ℝ // 0 < x} := ⟨a, ha⟩
  let ρ : NNReal := ⟨r, hr.le⟩
  let B₀ := ENNReal.ofReal (2*(1+H*r))
  let B := B₀ * (1 + 36 * ENNReal.ofReal (Real.exp (2*a)))
  refine ⟨A, ρ, B, Rsrc, hr, ?_, hRsrc, ?_⟩
  · dsimp [B,B₀]
    finiteness
  intro δ hδ
  let c₀ := 72 * Real.exp (2*a)
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hcap : 0 < min 1 (δ/c₀) := lt_min one_pos (div_pos hδ hc₀)
  have hsmall := (tendsto_order.1 (firstBulkRate_tendsto_zero C₀ q hq)).2 _ hcap
  filter_upwards [hcriterion, hdouble, hsmall] with β hβcrit hβdouble hβsmall
  intro hβ ξ hξ Q i z L T sites
  let D := K i
  let t := C₀ * Real.exp (-q * Real.rpow β (2/5))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := hβsmall.le.trans (min_le_left _ _)
  have htδ : t * c₀ ≤ δ := (le_div_iff₀ hc₀).mp (hβsmall.le.trans (min_le_right _ _))
  have han := hae.trans (h.external_exponent i)
  obtain ⟨W, V, hGram, _⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu z
  obtain ⟨hdet, hinter, hseries⟩ := hβcrit hβ ξ hξ Q i z W V hGram 1 (by simp)
  have hord (root : HexVertex) : firstTreePatternSeries
      (fun p : FirstTreeCanonicalInput =>
        (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
      (firstStepFamilyCanonicalNodeActivity Q L₀ (T₀ i) D z 1 a b.val W V)
      (firstStepFamilyEndpointEdges D (2*a)) root ≤ ENNReal.ofReal (2*t) := by
    have hcrit := (hseries 0 le_rfl hr.le).1
    simp only [mul_zero, add_zero] at hcrit
    apply firstSourcePatternSeries_le_twice_budget _ _ _ (P₀/32) row t
      (by positivity [h.numerical.pressure_pos]) hrow.le ht.le (hrow' i) _ hcrit root
    intro x
    rw [← firstTreeSupportActivity_rooted_sum]
    have hzero := hinter 0 (by intro e; simp [ha.le]) x
    have hact : firstStepFamilySourceCombinedSpatialActivity (fun p => Sum.inl p)
        L₀ (T₀ i) (K i) z a b.val (fun p => rgPlanarPatternSourceMultiplier p.1 0 *
          firstTreeCanonicalInputCoefficient Q (K i).weights 1 p) W V =
        firstStepFamilyCanonicalNodeActivity Q L₀ (T₀ i) (K i) z 1 a b.val W V := by
      funext p
      simp only [firstStepFamilySourceCombinedSpatialActivity, firstStepFamilyCanonicalNodeActivity,
        firstSourceCombinedData, firstSourceCombinedPattern, rgPlanarPatternSourceMultiplier,
        Pi.zero_apply, Complex.exp_zero, Finset.prod_const_one, one_mul]
    simpa only [D, t, firstTreeCanonicalInputData_support, firstSourceCombinedData, hact] using hzero
  refine ⟨?_, ?_, hβdouble hβ ξ hξ Q i z L T sites⟩
  · intro n root
    let site := firstTreeWindowSite sites n
    let colour := fun j => (firstTreeWindowOutput sites n j).1
    have hmarked := firstStepFamilyCanonicalSeries_marked_bound_of_rooted_bound Q L₀ (T₀ i) D z
      1 a b.val ha.le (C i).externalExponent_pos.le han ha₁ b.property.le
      (D.external_summable z) site (sites.injective.comp Fin.val_injective) colour root
      _ u W V hGram _ hord
    have he : (fun j => (colour j, firstTreeOutputCoordinate site j)) = firstTreeWindowOutput sites n := by
      funext j
      exact Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
    rw [he] at hmarked
    refine (le_of_eq (tsum_congr fun j => ?_)).trans (hmarked.trans ?_)
    · rw [firstStepFamilyCanonicalSourceSeriesTerm_packing_independent Q L₀ L (T₀ i) T]
      exact firstStepFamilySourceSeries_markedNorm_eq Q L₀ (T₀ i) D z 1 a b.val site
        (firstTreeWindowOutput sites n) root hdet j
    calc
      _ = ENNReal.ofReal (t * c₀) := by
        dsimp [c₀]
        rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 72)]
        simp only [ENNReal.ofReal_ofNat]
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal htδ
  · obtain ⟨hdet', hrooted⟩ := movingFirstStepRootedCriterion_of_finiteCarriers
      Q D L₀ (T₀ i) z a b.val hr W V hdet (hseries r hr.le le_rfl).2
    apply vacuumPlanar_outerMarkedAbsoluteSeries_le_of_outputBounds Q D L T sites z A b ρ B
    intro n root
    exact (vacuumPlanar_markedOutput_le_of_rooted Q D L₀ (T₀ i) z A b ρ han ha₁
      _ u W V hGram hdet' hrooted L T sites n root).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith : 2*(t+H*r) ≤ 2*(1+H*r))) _)

end TiltedIsing.Impl.RG.Packet3

