-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryMixingLimit
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelSequence
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance
import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocalityProof

/-! # The SOS joint history limit is independent of the auxiliary chart center -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical NNReal
noncomputable section

local instance {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- A fixed successful chart reads every finite cylinder in both growing
volume charts. The annealed failure probability goes to zero when the
fixed chart is enlarged. -/
theorem sosHistoryJointLimit_eq_of_chartCenters
    (hlocal : SosConditionalLocalityStatement)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (hβ : 0 < β)
      (L : StationaryErgodicLozengeLaw) (o p : DiagonalPoint)
      (Q R : ProbabilityMeasure SosHistoryJointRecord),
      SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q →
      SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L p R → Q = R := by
  obtain ⟨K,hK,_,hwK⟩ := hmsosWindings_eventually_mem_compactPositiveSlopes hθ₁ hθ₂
  obtain ⟨C,c,βa,hC,hc,ha⟩ := hlocal.annealedTV K hK
  obtain ⟨βs,hs⟩ := eventually_atTop.mp hlocal.scalesAvailable
  refine ⟨max (max βa βs) sosPlanarKernelThreshold,?_⟩
  intro β hβ₀ hβ L o p Q R hQ hR
  have hβp : sosPlanarKernelThreshold ≤ β := (le_max_right _ _).trans hβ₀
  obtain ⟨N,hN⟩ := hs β ((le_max_of_le_left (le_max_right _ _)).trans hβ₀)
  obtain ⟨hβk,N',ha'⟩ := ha β ((le_max_of_le_left (le_max_left _ _)).trans hβ₀)
  obtain ⟨n,a,b,hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  let P (z : DiagonalPoint) (k : ℕ) :=
    sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ z
  have hWeakQ : Tendsto (P o) atTop (𝓝 Q) := sosHistoryCode_tendsto_of_cylinderTV (hQ.localTV n a b hw)
  have hWeakR : Tendsto (P p) atTop (𝓝 R) := sosHistoryCode_tendsto_of_cylinderTV (hR.localTV n a b hw)
  have hreal (z : DiagonalPoint) (D : ProbabilityMeasure SosHistoryJointRecord)
      (hD : Tendsto (P z) atTop (𝓝 D)) (E : Set SosHistoryJointRecord) (hE : IsClopen E) :
      Tendsto (fun k => (P z k : Measure SosHistoryJointRecord).real E)
        atTop (𝓝 ((D : Measure SosHistoryJointRecord).real E)) := by
    have h := ENNReal.tendsto_coe.mpr (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hD hE)
    simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at h
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h
  apply Subtype.ext
  let proj (I : Finset SosHistoryJointIndex) := (Q : Measure SosHistoryJointRecord).map I.restrict
  let : ∀ I, IsFiniteMeasure (proj I) := fun _ => inferInstanceAs (IsFiniteMeasure (Measure.map _ _))
  refine IsProjectiveLimit.unique (P := proj) (fun _ => rfl) ?_
  intro I
  apply Measure.ext_of_singleton
  intro y
  let E : Set SosHistoryJointRecord := I.restrict ⁻¹' {y}
  let W : Finset HexVertex := I.toRight.biUnion id
  have hE : IsClopen E := (isClopen_discrete _).preimage (continuous_pi fun i : I => continuous_apply i.val)
  have hEW : SosHistoryEventSupportedOn E W := by
    intro x z htil hhist
    have heq : I.restrict x = I.restrict z := by
      funext i
      obtain ⟨i,hi⟩ := i
      cases i with
      | inl e => exact htil e
      | inr A =>
        exact hhist A (fun t ht => Finset.mem_biUnion.mpr ⟨A,Finset.mem_toRight.mpr hi,ht⟩)
    change I.restrict x ∈ ({y} : Set _) ↔ I.restrict z ∈ ({y} : Set _)
    rw [heq]
  obtain ⟨r₀,hr₀⟩ := sosHistoryQuery_eventually_in_halfBall W o
  obtain ⟨r₁,hr₁⟩ := sosHistoryQuery_eventually_in_halfBall W p
  have herr : Tendsto (fun k => |(P p k : Measure _).real E - (P o k : Measure _).real E|)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨r,hr⟩ := ((sosHistoryRadiusError_tendsto β C c hβ hc W r₀).eventually (Iio_mem_nhds hε)).exists
    let t := r+r₀
    have ht : r₀ ≤ t := Nat.le_add_left _ _
    obtain ⟨m,hm⟩ := exists_nat_ge ((t : ℝ) + max 0 (periodDistance true o p))
    obtain ⟨No,ho⟩ := sosPhysicalHistoryVolumeRadius_eventually K hK β t o
    obtain ⟨Np,hp⟩ := sosPhysicalHistoryVolumeRadius_eventually K hK β (max m r₁) p
    obtain ⟨Nt,hchart⟩ := sosPhysicalRadiusHistoryChart_eventually K hK β t (Nat.cast_nonneg t)
    filter_upwards [hwK n a b hw, hw.1.eventually_ge_atTop N, hw.1.eventually_ge_atTop N',
      hw.1.eventually_ge_atTop No, hw.1.eventually_ge_atTop Np, hw.1.eventually_ge_atTop Nt]
      with k hk hks hka hko hkp hkt
    let B := hN (n k) (a k) (b k) hks
    let D : SosPhysicalHistoryChartSystem (n k) (a k) (b k) β t o :=
      fun M => (hchart (n k) (a k) (b k) hkt hk
        (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) o).some
    obtain ⟨hro,hCo⟩ := ho (n k) (a k) (b k) hko hk
    obtain ⟨hrp,hCp⟩ := hp (n k) (a k) (b k) hkp hk
    have hto : (t : ℝ) ≤ sosPhysicalHistoryVolumeRadius (n k) (a k) (b k) β o := by exact_mod_cast hro
    have htp : (t : ℝ) + periodDistance true o p ≤ sosPhysicalHistoryVolumeRadius (n k) (a k) (b k) β p := by
      have hm' : (m : ℝ) ≤ sosPhysicalHistoryVolumeRadius (n k) (a k) (b k) β p := by
        exact_mod_cast (le_max_left m r₁).trans hrp
      linarith [le_max_right (0 : ℝ) (periodDistance true o p)]
    have ho' := sosHistoryChartRecordLaw_eventError hβ B hCo D
      (by simpa [periodDistance_eq_orthonormal_dist] using hto) W
      (hr₀ _ (ht.trans hro)).1 (hr₀ t ht).1 E hE.2.measurableSet hEW
    have hp' := sosHistoryChartRecordLaw_eventError hβ B hCp D htp W
      (hr₁ _ ((le_max_right m r₁).trans hrp)).1 (hr₀ t ht).1 E hE.2.measurableSet hEW
    have hfail := sosHistoryChartRecordLaw_failure hβ hβp hβk B.some D W (hr₀ t ht).1
    have htail := ha' (n k) (a k) (b k) hka hk B.some
      (W.image (quotientHex (diagonalLattice (n k) (a k) (b k))))
      (flatTorusProjection (n k) (a k) (b k) o) (t : ℝ≥0) ((hr₀ t ht).2 _ _ _)
    rw [NNReal.coe_natCast] at htail
    let d := (sosHistoryChartRecordLaw hβ B.some D : Measure SosHistoryJointRecord).real E
    change |d - (P o k : Measure SosHistoryJointRecord).real E| ≤ _ at ho'
    change |d - (P p k : Measure SosHistoryJointRecord).real E| ≤ _ at hp'
    have hcard : ((W.image (quotientHex (diagonalLattice (n k) (a k) (b k)))).card : ℝ) ≤ W.card := by
      exact_mod_cast Finset.card_image_le
    have hmax : _ ≤ C * W.card * (Real.exp (-c * β ^ (3/10 : ℝ) * (t : ℝ)) +
        Real.exp (-c * historyRadius β * (t : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC.le) (by positivity)
    change dist |(P p k : Measure SosHistoryJointRecord).real E -
      (P o k : Measure SosHistoryJointRecord).real E| 0 < ε
    rw [Real.dist_eq, sub_zero, abs_abs]
    rw [abs_sub_comm] at hp'
    have hle := (abs_sub_le ((P p k : Measure SosHistoryJointRecord).real E) d
      ((P o k : Measure SosHistoryJointRecord).real E)).trans
      (add_le_add (hp'.trans (hfail.trans (htail.trans hmax))) (ho'.trans (hfail.trans (htail.trans hmax))))
    change 2 * (C * W.card * (Real.exp (-c * β ^ (3/10 : ℝ) * (t : ℝ)) +
      Real.exp (-c * historyRadius β * (t : ℝ)))) < ε at hr
    linarith
  have heq := tendsto_nhds_unique (((hreal p R hWeakR E hE).sub (hreal o Q hWeakQ E hE)).abs) herr
  have he : (R : Measure SosHistoryJointRecord).real E = (Q : Measure SosHistoryJointRecord).real E :=
    sub_eq_zero.mp (abs_eq_zero.mp heq)
  dsimp only [proj]
  rw [Measure.map_apply (Finset.measurable_restrict I) (measurableSet_singleton y),
    Measure.map_apply (Finset.measurable_restrict I) (measurableSet_singleton y)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (R : Measure SosHistoryJointRecord) E)
    (measure_ne_top (Q : Measure SosHistoryJointRecord) E)).mp he

/-- One unique stationary mixing law gives the actual periodic window
limits and the horizontal-face Palm limits for every chart center. -/
theorem sosHistoryJointDiagonal_allChartCenters_of_interactingWitnessTail
    (htail : SosInteractingWitnessTailStatement)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ≥ β₀, ∀ (hβ : 0 < β)
      (L : StationaryErgodicLozengeLaw), SosDiagonalReferenceLimit β θ₁ θ₂ L →
      HmsosMixingLozengeLaw L →
      ∃! Q : ProbabilityMeasure SosHistoryJointRecord,
        (∀ o : DiagonalPoint, SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q) ∧
          (∀ u : HexCoord, MeasurePreserving (sosHistoryJointSpatialShift u)
            (Q : Measure SosHistoryJointRecord) Q) ∧ SosHistoryJointMixing Q := by
  obtain ⟨β₁,hβ₁,hdiag⟩ := sosHistoryJointDiagonal_of_interactingWitnessTail htail hθ₁ hθ₂
  obtain ⟨β₂,hcenter⟩ := sosHistoryJointLimit_eq_of_chartCenters
    (sosConditionalLocality_of_mixedEnvelopes sosMixedEnvelopes_statement_node htail) hθ₁ hθ₂
  refine ⟨max β₁ β₂,hβ₁.trans_le (le_max_left _ _),?_⟩
  intro β hβ₀ hβ L hL hmix
  have hb := (le_max_left β₁ β₂).trans hβ₀
  obtain ⟨Q,⟨hQ,hs,hm⟩,hu⟩ := hdiag β hb hβ L hL hmix 0
  refine ⟨Q,⟨?_,hs,hm⟩,?_⟩
  · intro o
    obtain ⟨R,⟨hR,_,_⟩,_⟩ := hdiag β hb hβ L hL hmix o
    have h := hcenter β ((le_max_right _ _).trans hβ₀) hβ L 0 o Q R hQ hR
    rwa [h]
  · exact fun R hR => hu R ⟨hR.1 0,hR.2⟩

end
end TiltedIsing.Impl.Transfer
end
