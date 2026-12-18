-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedOuter
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedOuter
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalExplicitMarkedRate
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceRootedNorm
import TiltedIsing.Impl.RG.CoefficientRgMovingPackingIndependence
import TiltedIsing.Impl.RG.CoefficientRgUniformBulkDefectRate
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Filter Grassmann Lozenge Weak51
open scoped ENNReal

/-- Absolute outer tuple budgets at the explicit rate of the marked selector. -/
theorem vacuumPlanar_outerAbsoluteBudgets_at_explicitRate
    [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*}
    {C : ι → FirstStepFamilyConstants} {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    (b : {x : ℝ // 0 < x}) (hb : 1 ≤ b.val) {P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) b.val P₀ d G E a₀ M R) :
    ∃ (a : {x : ℝ // 0 < x}) (ρ : NNReal) (B : ℝ≥0∞) (Rsrc : ℝ),
      a.val = min (min a₀ 1 / 2) (P₀ / 48) / 2 ∧ 0 < ρ ∧ B < ⊤ ∧ 0 < Rsrc ∧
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
  obtain ⟨u, a, r, hu, ha, hae, ha₁, hr, _, _, haEq, L₀, T₀, C₀, q, H, hC₀, hq, hH,
    row, hrow, hrow', _, hcriterion⟩ :=
    physicalItem4_sourceCombined_at_explicitRate hexistence hparity K F h
  obtain ⟨Rsrc, hRsrc, hdouble⟩ := coefficientRgMovingSourceDoubleSummable_uniform_of_inputs_and_externalInputs
    hexistence hparity K F (h.unitDegree hb)
  let A : {x : ℝ // 0 < x} := ⟨a, ha⟩
  let ρ : NNReal := ⟨r, hr.le⟩
  let B₀ := ENNReal.ofReal (2*(1+H*r))
  let B := B₀ * (1 + 36 * ENNReal.ofReal (Real.exp (2*a)))
  refine ⟨A, ρ, B, Rsrc, haEq, hr, ?_, hRsrc, ?_⟩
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
