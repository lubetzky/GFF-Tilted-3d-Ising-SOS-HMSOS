-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryChartEvents
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryShiftLimit
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelSequence
import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocalityProof

/-! # Stationarity of the common SOS reference and complete-history limit -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical NNReal
noncomputable section

local instance sosStationaryLimitTriangleEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- The actual winding-independent limit inherits stationarity from the
periodic Gibbs action and the annealed chart-failure bound. -/
theorem sosHistoryJoint_stationary_of_source
    (hlocal : SosConditionalLocalityStatement)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (hβ : 0 < β)
      (L : StationaryErgodicLozengeLaw) (o : DiagonalPoint)
      (Q : ProbabilityMeasure SosHistoryJointRecord),
      SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q →
        ∀ u : HexCoord, MeasurePreserving (sosHistoryJointSpatialShift u)
          (Q : Measure SosHistoryJointRecord) Q := by
  obtain ⟨K, hK, _, hwK⟩ := hmsosWindings_eventually_mem_compactPositiveSlopes hθ₁ hθ₂
  obtain ⟨C₀, c, βa, hC₀, hc, ha⟩ := hlocal.annealedTV K hK
  obtain ⟨βs, hs⟩ := eventually_atTop.mp hlocal.scalesAvailable
  let β₀ := max (max βa βs) sosPlanarKernelThreshold
  refine ⟨β₀, ?_⟩
  intro β hβ₀ hβ L o Q hQ u
  have hβp : sosPlanarKernelThreshold ≤ β := (le_max_right _ _).trans hβ₀
  obtain ⟨N, hN⟩ := hs β ((le_max_of_le_left (le_max_right _ _)).trans hβ₀)
  obtain ⟨hβk, N', ha'⟩ := ha β ((le_max_of_le_left (le_max_left _ _)).trans hβ₀)
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  apply sosHistoryJoint_stationary_of_windowDifference hβ o n a b Q (hQ.localTV n a b hw) u
  intro I y
  let E : Set SosHistoryJointRecord := I.restrict ⁻¹' {y}
  let τ := sosHistoryJointSpatialShift u
  let U : Finset HexVertex := I.toRight.biUnion id
  let W := U.image (translateHex u)
  let p := o + realHex (-u)
  have hE : MeasurableSet E := (Finset.measurable_restrict I) (measurableSet_singleton y)
  have hτ := (sosHistoryJointSpatialShift_continuous u).measurable
  have he : SosHistoryEventSupportedOn E U := by
    intro x z htil hhist
    have h : I.restrict x = I.restrict z := by
      funext i
      obtain ⟨i, hi⟩ := i
      cases i with
      | inl a => exact htil a
      | inr A =>
        exact hhist A (fun t ht => Finset.mem_biUnion.mpr ⟨A, Finset.mem_toRight.mpr hi, ht⟩)
    change I.restrict x ∈ ({y} : Set _) ↔ I.restrict z ∈ ({y} : Set _)
    rw [h]
  have he' : SosHistoryEventSupportedOn (τ ⁻¹' E) W := by
    intro x z htil hhist
    apply he (τ x) (τ z)
    · exact fun e => htil (translatedEdge u e)
    · intro A hA
      change Option.map _ (x (Sum.inr (A.image (translateHex u)))) =
        Option.map _ (z (Sum.inr (A.image (translateHex u))))
      rw [hhist _ (Finset.image_subset_image hA)]
  obtain ⟨R₁, hR₁⟩ := sosHistoryQuery_eventually_in_halfBall W o
  obtain ⟨R₂, hR₂⟩ := sosHistoryQuery_eventually_in_halfBall U p
  obtain ⟨R₃, hR₃⟩ := sosHistoryQuery_eventually_in_halfBall U o
  let R := max R₁ R₂
  let δ (A : Finset HexVertex) (r : ℕ) :=
    2 * (C₀ * A.card * (Real.exp (-c * β ^ (3/10 : ℝ) * (r+R : ℕ)) +
      Real.exp (-c * historyRadius β * (r+R : ℕ))))
  have hs δA := sosHistoryRadiusError_tendsto β C₀ c hβ hc δA R
  have hδ : Tendsto (fun r => δ W r + δ U r) atTop (𝓝 0) := by
    simpa only [add_zero] using (hs W).add (hs U)
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨r, hr⟩ := (hδ.eventually (Iio_mem_nhds hε)).exists
  let t := r + R
  have ht₁ : R₁ ≤ t := (le_max_left _ _).trans (Nat.le_add_left _ _)
  have ht₂ : R₂ ≤ t := (le_max_right _ _).trans (Nat.le_add_left _ _)
  obtain ⟨m, hm⟩ := exists_nat_ge ((t : ℝ) + max 0 (periodDistance true p o))
  let M := max m R₃
  obtain ⟨Nvol, hvol⟩ := sosPhysicalHistoryVolumeRadius_eventually K hK β M o
  obtain ⟨Nsmall, hsmall⟩ := sosPhysicalRadiusHistoryChart_eventually K hK β t (Nat.cast_nonneg t)
  filter_upwards [hwK n a b hw, hw.1.eventually_ge_atTop N, hw.1.eventually_ge_atTop N',
    hw.1.eventually_ge_atTop Nvol, hw.1.eventually_ge_atTop Nsmall]
    with k hk hks hka hkv hkf
  let B := hN (n k) (a k) (b k) hks
  let chart (z : DiagonalPoint) : SosPhysicalHistoryChartSystem (n k) (a k) (b k) β t z :=
    fun m => (hsmall (n k) (a k) (b k) hkf hk (sosPhysicalImageReference m)
      (sosPhysicalImageReference_monotone m) z).some
  obtain ⟨hR, hC⟩ := hvol (n k) (a k) (b k) hkv hk
  let Rvol := sosPhysicalHistoryVolumeRadius (n k) (a k) (b k) β o
  have hV : (M : ℝ) ≤ (Rvol : ℝ) := by exact_mod_cast hR
  have hmV : (m : ℝ) ≤ (Rvol : ℝ) :=
    (show (m : ℝ) ≤ (M : ℝ) by exact_mod_cast le_max_left m R₃).trans hV
  have hrad : (t : ℝ) ≤ (Rvol : ℝ) := by linarith [le_max_left 0 (periodDistance true p o)]
  have hrad' : (t : ℝ) + periodDistance true p o ≤ (Rvol : ℝ) := by
    linarith [le_max_right 0 (periodDistance true p o)]
  have hUbig := (hR₃ Rvol ((le_max_right _ _).trans hR)).1
  have hWbig : ∀ x ∈ W, periodDistance true (triangleCenter x) o ≤ (Rvol : ℝ) + 1 :=
    fun x hx => ((hR₁ t ht₁).1 x hx).trans (by linarith)
  have hWsmall := (hR₁ t ht₁).1
  have hUsmall := (hR₂ t ht₂).1
  let P : Measure SosHistoryJointRecord :=
    sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o
  let C : Measure SosHistoryJointRecord := sosHistoryChartRecordLaw hβ B.some (chart o)
  let D : Measure SosHistoryJointRecord := sosHistoryChartRecordLaw hβ B.some (chart p)
  have hcross : C.real (τ ⁻¹' E) = D.real E := by
    rw [← map_measureReal_apply hτ hE, sosHistoryChartRecordLaw_map_shift hβ B.some u (chart o) (chart p)]
  have hCF := sosHistoryChartRecordLaw_eventError hβ B hC (chart o)
    (by simpa [periodDistance_eq_orthonormal_dist] using hrad) W hWbig hWsmall (τ ⁻¹' E) (hτ hE) he'
  have hDF := sosHistoryChartRecordLaw_eventError hβ B hC (chart p)
    hrad' U hUbig hUsmall E hE he
  dsimp only at hCF hDF
  have hτC := sosHistoryChartRecordLaw_failure hβ hβp hβk B.some (chart o) W hWsmall
  have hτD := sosHistoryChartRecordLaw_failure hβ hβp hβk B.some (chart p) U hUsmall
  have hbound (A : Finset HexVertex) (z : DiagonalPoint)
      (hz : A.image (quotientHex (diagonalLattice (n k) (a k) (b k))) ⊆
        sosTriangleBall (n k) (a k) (b k) (flatTorusProjection (n k) (a k) (b k) z) (t / (2 : ℝ))) :
      sosImageExpectation β (sosPhysicalImageLocalTV B.some hβk
        (A.image (quotientHex (diagonalLattice (n k) (a k) (b k))))
        (flatTorusProjection (n k) (a k) (b k) z) t) ≤ δ A r := by
    have hb := ha' (n k) (a k) (b k) hka hk B.some
      (A.image (quotientHex (diagonalLattice (n k) (a k) (b k))))
      (flatTorusProjection (n k) (a k) (b k) z) (t : ℝ≥0) hz
    rw [NNReal.coe_natCast] at hb
    have hcard : ((A.image (quotientHex (diagonalLattice (n k) (a k) (b k)))).card : ℝ) ≤ A.card := by
      exact_mod_cast Finset.card_image_le
    apply hb.trans
    change _ ≤ 2 * (C₀ * A.card * (Real.exp (-c * β ^ (3/10 : ℝ) * (t : ℝ)) +
      Real.exp (-c * historyRadius β * (t : ℝ))))
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC₀.le)
      (show 0 ≤ Real.exp (-c * β ^ (3/10 : ℝ) * (t : ℝ)) +
         Real.exp (-c * historyRadius β * (t : ℝ)) by positivity)
    have hn : 0 ≤ C₀ * A.card * (Real.exp (-c * β ^ (3/10 : ℝ) * (t : ℝ)) +
        Real.exp (-c * historyRadius β * (t : ℝ))) := by positivity
    linarith
  have hCW := hCF.trans (hτC.trans (hbound W o ((hR₁ t ht₁).2 _ _ _)))
  have hDU := hDF.trans (hτD.trans (hbound U p ((hR₂ t ht₂).2 _ _ _)))
  change |C.real (τ ⁻¹' E) - P.real (τ ⁻¹' E)| ≤ δ W r at hCW
  change |D.real E - P.real E| ≤ δ U r at hDU
  change dist |P.real (τ ⁻¹' E) - P.real E| 0 < ε
  rw [Real.dist_eq, sub_zero, abs_abs]
  rw [abs_sub_comm] at hCW
  rw [hcross] at hCW
  exact (abs_sub_le (P.real (τ ⁻¹' E)) (D.real E) (P.real E)).trans_lt
    ((add_le_add hCW hDU).trans_lt hr)

/-- The winding-independent SOS joint limit and its Palm section
come from the same stationary probability law, at the source large
temperature threshold. -/
theorem sosHistoryJointPalmStationaryLimit_of_interactingWitnessTail
    (htail : SosInteractingWitnessTailStatement)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ≥ β₀, ∀ (hβ : 0 < β)
      (L : StationaryErgodicLozengeLaw), SosDiagonalReferenceLimit β θ₁ θ₂ L →
      ∀ o : DiagonalPoint, ∃! Q : ProbabilityMeasure SosHistoryJointRecord,
        SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q ∧
          ∀ u : HexCoord, MeasurePreserving (sosHistoryJointSpatialShift u)
            (Q : Measure SosHistoryJointRecord) Q := by
  obtain ⟨β₁, hβ₁, hl⟩ := sosHistoryJointPalmLimit_of_interactingWitnessTail htail hθ₁ hθ₂
  obtain ⟨β₂, hs⟩ := sosHistoryJoint_stationary_of_source
    (sosConditionalLocality_of_mixedEnvelopes sosMixedEnvelopes_statement_node htail) hθ₁ hθ₂
  refine ⟨max β₁ β₂, hβ₁.trans_le (le_max_left _ _), ?_⟩
  intro β hβ₀ hβ L hL o
  obtain ⟨Q, hQ, huniq⟩ := hl β ((le_max_left _ _).trans hβ₀) hβ L hL o
  exact ⟨Q, ⟨hQ, hs β ((le_max_right _ _).trans hβ₀) hβ L o Q hQ⟩,
    fun Q' hQ' => huniq Q' hQ'.1⟩

end
end TiltedIsing.Impl.Transfer
end
