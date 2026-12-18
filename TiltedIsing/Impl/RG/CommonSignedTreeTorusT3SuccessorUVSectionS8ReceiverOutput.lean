-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceDomination
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberOuter
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalExplicitMarkedRate
import Mathlib.Tactic

/-! # Absolute ordinary output at the explicit marked spatial exponent -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Weak51
open scoped Classical ENNReal Topology

/-- Cold absolute ordinary output bounds at or below the explicit marked exponent.
The same rooted criterion and packing independence used in the marked estimates
control the sum of the individual absolute polynomial norms. -/
theorem s8Receiver_outputBounds_of_explicitSpatialRate
    [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*}
    {Ξ : Type} [TopologicalSpace Ξ] {C : ι → FirstStepFamilyConstants}
    (F : TemperatureIndexedFamily Ξ) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput) (K : ∀ i, FirstStepFamilyData (α i) (C i))
    (c : {x : ℝ // 0 < x}) {p d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) c.val p d G E a₀ M R)
    (a : {x : ℝ // 0 < x}) (ha : a.val ≤ min (min a₀ 1 / 2) (p / 48) / 2)
    (dOrd : ℝ) (hdOrd : 0 < dOrd) :
    ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        (i : ι) (z : α i) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
      ∀ n (root : Fin (2*n)),
        (∑' j : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
          firstTreeMarkedPolynomialNorm (firstStepFamilyCanonicalSourceSeriesTerm Q L T (K i) z
            1 c.val (firstTreeWindowSite sites n) j) (firstTreeWindowOutput sites n)
            a.val root) ≤ ENNReal.ofReal dOrd := by
  obtain ⟨u, a', r, hu, ha', hae, ha₁, hr, _, _, haEq, L₀, T₀, C₀, q, H,
    hC₀, hq, _, row, hrow, hrow', _, hcriterion⟩ :=
    physicalItem4_sourceCombined_at_explicitRate hexistence hparity K F h
  have haa : a.val ≤ a' := ha.trans_eq haEq.symm
  let cost := 72 * Real.exp (2*a')
  have hcost : 0 < cost := by dsimp only [cost]; positivity
  have hSmall := (firstBulkRate_tendsto_zero C₀ q hq).eventually_le_const
    (lt_min one_pos (div_pos hdOrd hcost))
  filter_upwards [hcriterion, hSmall] with β hcriterion hSmall
  intro hβ ξ hξ Q i z L T sites n root
  let D := K i
  let t := C₀ * Real.exp (-q * Real.rpow β (2/5))
  have ht : 0 < t := by dsimp only [t]; positivity
  have htOrd : t * cost ≤ dOrd := (le_div_iff₀ hcost).mp (hSmall.trans (min_le_right ..))
  obtain ⟨Wg, Bg, hGram, _⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu z
  obtain ⟨hdet, hinter, hseries⟩ := hcriterion hβ ξ hξ Q i z Wg Bg hGram 1 (by simp)
  have hord (x : HexVertex) : firstTreePatternSeries
      (fun p : FirstTreeCanonicalInput =>
        (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
      (firstStepFamilyCanonicalNodeActivity Q L₀ (T₀ i) D z 1 a' c.val Wg Bg)
      (firstStepFamilyEndpointEdges D (2*a')) x ≤ ENNReal.ofReal (2*t) := by
    have hcrit := (hseries 0 le_rfl hr.le).1
    simp only [mul_zero, add_zero] at hcrit
    apply firstSourcePatternSeries_le_twice_budget _ _ _ (p/32) row t
      (by positivity [h.numerical.pressure_pos]) hrow.le ht.le (hrow' i) _ hcrit x
    intro v
    rw [← firstTreeSupportActivity_rooted_sum]
    have hzero := hinter 0 (by intro e; simp [ha'.le]) v
    have hact : firstStepFamilySourceCombinedSpatialActivity (fun p => Sum.inl p)
        L₀ (T₀ i) (K i) z a' c.val (fun p => rgPlanarPatternSourceMultiplier p.1 0 *
          firstTreeCanonicalInputCoefficient Q (K i).weights 1 p) Wg Bg =
        firstStepFamilyCanonicalNodeActivity Q L₀ (T₀ i) (K i) z 1 a' c.val Wg Bg := by
      funext p
      simp only [firstStepFamilySourceCombinedSpatialActivity, firstStepFamilyCanonicalNodeActivity,
        firstSourceCombinedData, firstSourceCombinedPattern, rgPlanarPatternSourceMultiplier,
        Pi.zero_apply, Complex.exp_zero, Finset.prod_const_one, one_mul]
    simpa only [D, t, firstTreeCanonicalInputData_support, firstSourceCombinedData, hact] using hzero
  let site := firstTreeWindowSite sites n
  let colour := fun j => (firstTreeWindowOutput sites n j).1
  have hmarked := firstStepFamilyCanonicalSeries_marked_bound_of_rooted_bound Q L₀ (T₀ i) D z
    1 a' c.val ha'.le (C i).externalExponent_pos.le (hae.trans (h.external_exponent i)) ha₁
    c.property.le (D.external_summable z) site (sites.injective.comp Fin.val_injective) colour root
    _ u Wg Bg hGram _ hord
  have he : (fun j => (colour j, firstTreeOutputCoordinate site j)) = firstTreeWindowOutput sites n := by
    funext j
    exact Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
  rw [he] at hmarked
  refine (ENNReal.tsum_le_tsum fun j => ?_).trans (hmarked.trans ?_)
  · rw [firstStepFamilyCanonicalSourceSeriesTerm_packing_independent Q L₀ L (T₀ i) T,
      ← firstStepFamilySourceSeries_markedNorm_eq Q L₀ (T₀ i) D z 1 a' c.val site
        (firstTreeWindowOutput sites n) root hdet j]
    exact memberMarkedPolynomialNorm_mono _ _ haa root
  calc
    _ = ENNReal.ofReal (t * cost) := by
      dsimp [cost]
      rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 72)]
      simp only [ENNReal.ofReal_ofNat]
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal htOrd

end TiltedIsing.Impl.RG.Packet3
