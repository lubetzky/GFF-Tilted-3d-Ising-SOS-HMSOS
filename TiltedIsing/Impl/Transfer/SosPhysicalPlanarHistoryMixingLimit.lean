-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryShiftedMean
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryStationaryLimit
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryEventMixing
import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistorySeparation
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelSequence
import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocalityProof

/-! # Mixing of the complete, winding-independent SOS history limit -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical NNReal
noncomputable section

local notation "Edge" => HexVertex × HexVertex
local notation "Data" => PhysicalPalmDiagonalData SosPlanarHistoryObservation

local instance sosHistoryMixingTriangleEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) :=
  Classical.decEq _

private def radiusError (β C c : ℝ) (A : Finset HexVertex) (r : ℕ) : ℝ :=
  2 * (C * A.card * (Real.exp (-c * β ^ (3/10 : ℝ) * (r : ℝ)) +
    Real.exp (-c * historyRadius β * (r : ℝ))))

private theorem radiusError_tendsto (β C c : ℝ) (hβ : 0 < β) (hc : 0 < c)
    (A : Finset HexVertex) (R : ℕ) :
    Tendsto (fun r : ℕ => radiusError β C c A (r + R)) atTop (𝓝 0) :=
  sosHistoryRadiusError_tendsto β C c hβ hc A R

private theorem windowEvent_clopen (A : Finset HexVertex) (C : Finset Edge)
    (S : Set ((C → Bool) × SosPlanarHistoryObservation)) :
    IsClopen ((sosHistoryRecordQuery A) ⁻¹'
      ((fun p : Data => (C.restrict p.1,p.2)) ⁻¹' S)) := by
  have hf : Continuous (fun p : Data => (C.restrict p.1,p.2)) :=
    (continuous_pi fun e : C => (continuous_apply e.val).comp continuous_fst).prodMk continuous_snd
  exact ((isClopen_discrete S).preimage hf).preimage (sosHistoryRecordQuery_continuous A)

private theorem eventReal_tendsto
    {Q : ProbabilityMeasure SosHistoryJointRecord} {P : ℕ → ProbabilityMeasure SosHistoryJointRecord}
    (h : Tendsto P atTop (𝓝 Q)) (E : Set SosHistoryJointRecord) (hE : IsClopen E) :
    Tendsto (fun j => (P j : Measure SosHistoryJointRecord).real E) atTop
      (𝓝 ((Q : Measure SosHistoryJointRecord).real E)) := by
  have he := ENNReal.tendsto_coe.mpr
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h hE)
  simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at he
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp he

/-- The complete joint trace is mixing when its reference tiling has
the source mixing limit. The two conditional means are first localized
at a fixed cutoff. The source conditional covariance is then sent to
zero by spatial separation. -/
theorem sosHistoryJoint_mixing_of_source
    (hlocal : SosConditionalLocalityStatement)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (hβ : 0 < β)
      (L : StationaryErgodicLozengeLaw) (o : DiagonalPoint)
      (Q : ProbabilityMeasure SosHistoryJointRecord),
      SosDiagonalReferenceLimit β θ₁ θ₂ L → HmsosMixingLozengeLaw L →
      SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q →
      (∀ u : HexCoord, MeasurePreserving (sosHistoryJointSpatialShift u)
        (Q : Measure SosHistoryJointRecord) Q) →
      SosHistoryJointMixing Q := by
  obtain ⟨K, hK, _, hwK⟩ := hmsosWindings_eventually_mem_compactPositiveSlopes hθ₁ hθ₂
  obtain ⟨C, c, βa, hC, hc, ha⟩ := hlocal.annealedTV K hK
  obtain ⟨C', c', βc, hC', hc', hcov⟩ := sosHistoryVolumeJoint_covariance_of_source hlocal K hK
  obtain ⟨βs, hs⟩ := eventually_atTop.mp hlocal.scalesAvailable
  let β₀ := max (max βa βc) (max βs sosPlanarKernelThreshold)
  refine ⟨β₀, ?_⟩
  intro β hβ₀ hβ L o Q hL hmix hQ hstat
  have hβp : sosPlanarKernelThreshold ≤ β :=
    ((le_max_right βs sosPlanarKernelThreshold).trans (le_max_right _ _)).trans hβ₀
  obtain ⟨Nscale, hscale⟩ := hs β (((le_max_left βs sosPlanarKernelThreshold).trans
    (le_max_right _ _)).trans hβ₀)
  obtain ⟨hβk, Na, ha'⟩ := ha β (((le_max_left βa βc).trans (le_max_left _ _)).trans hβ₀)
  obtain ⟨hβk', Nc, hcov'⟩ := hcov β (((le_max_right βa βc).trans
    (le_max_left _ _)).trans hβ₀) hβ
  obtain ⟨n,a,b,hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  have hsc : ∀ᶠ j in atTop, Nonempty (SosEnlargedCoefficientScales (n j) (a j) (b j) β) :=
    (hw.1.eventually_ge_atTop Nscale).mono fun j hj => hscale _ _ _ hj
  obtain ⟨j₀, hB₀⟩ := hsc.exists
  let B₀ := hB₀.some
  apply sosHistoryJointMixing_of_completeWindow_events β Q hQ.coherent hstat
  intro A W I J S T
  dsimp only
  let E : Set Data := (fun p : Data => (I.restrict p.1,p.2)) ⁻¹' S
  let F : Set Data := (fun p : Data => (J.restrict p.1,p.2)) ⁻¹' T
  let E' := sosHistoryRecordQuery A ⁻¹' E
  let F' := sosHistoryRecordQuery W ⁻¹' F
  have hE : MeasurableSet E :=
    ((Finset.measurable_restrict I).comp measurable_fst |>.prodMk measurable_snd) MeasurableSet.of_discrete
  have hF : MeasurableSet F :=
    ((Finset.measurable_restrict J).comp measurable_fst |>.prodMk measurable_snd) MeasurableSet.of_discrete
  let μQ : Measure SosHistoryJointRecord := Q
  let μ := μQ.map sosHistoryRecordEdgeField
  let P (j : ℕ) := sosHistoryVolumeJointLaw (n := n j) (a := a j) (b := b j) β hβ o
  have hweak : Tendsto P atTop (𝓝 Q) := sosHistoryCode_tendsto_of_cylinderTV (hQ.localTV n a b hw)
  have hEc : IsClopen E' := windowEvent_clopen A I S
  have hFc : IsClopen F' := windowEvent_clopen W J T
  change Tendsto (fun u : HexCoord => μQ.real (E' ∩ sosHistoryJointSpatialShift u ⁻¹' F'))
    cofinite (𝓝 (μQ.real E' * μQ.real F'))
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε / 8
  have hδ : 0 < δ := by positivity
  obtain ⟨RA,hRA⟩ := sosHistoryQuery_eventually_in_halfBall A o
  obtain ⟨RW,hRW⟩ := sosHistoryQuery_eventually_in_halfBall W o
  let R := max RA RW
  have hd := (radiusError_tendsto β C c hβ hc A R).add
    (radiusError_tendsto β C c hβ hc W R)
  rw [add_zero] at hd
  obtain ⟨r, hr⟩ := (hd.eventually (Iio_mem_nhds hδ)).exists
  let t := r + R
  have hAt := hRA t ((le_max_left _ _).trans (Nat.le_add_left _ _))
  have hWt := hRW t ((le_max_right _ _).trans (Nat.le_add_left _ _))
  obtain ⟨s, hs⟩ := ((radiusError_tendsto β C' c' hβ hc' A 0).eventually (Iio_mem_nhds hδ)).exists
  rw [Nat.add_zero] at hs
  let f := sosHistoryCutoffEventMean hβp B₀ o t A I S
  let g := sosHistoryCutoffEventMean hβp B₀ o t W J T
  have hm := sosHistoryCutoffEventMean_mixing_of_source hθ₁ hθ₂ L hL hmix hQ
    hβp B₀ o o t t A W I J S T
  change Tendsto (fun u : HexCoord => jointLimitCovariance μ f.eval
    (fun x => g.eval (x ∘ translatedEdge u))) cofinite (𝓝 0) at hm
  filter_upwards [(Metric.tendsto_nhds.1 hm) δ hδ, sosWindows_eventually_separated A W s] with u hu hsep
  let X := W.image (translateHex u)
  let G := sosHistoryWindowSpatialShift u ⁻¹' F
  let G' := sosHistoryRecordQuery X ⁻¹' G
  let p := o - realHex (-u)
  have hp : p + realHex (-u) = o := sub_add_cancel _ _
  have hG : MeasurableSet G := (sosHistoryWindowSpatialShift_continuous u).measurable hF
  have hpre : G' = sosHistoryJointSpatialShift u ⁻¹' F' := rfl
  have hGc : IsClopen G' := by
    rw [hpre]
    exact hFc.preimage (sosHistoryJointSpatialShift_continuous u)
  have hpres : μQ.real G' = μQ.real F' := by
    rw [hpre, ← map_measureReal_apply (hstat u).measurable hFc.2.measurableSet, (hstat u).map_eq]
  let g₁ := g.reindex (translatedEdge u)
  let avg (k : JointLimitCylinder Edge Bool) (j : ℕ) :=
    sosImageExpectation β (fun M : RootingVolumeTorusTiling (n j) (a j) (b j) =>
      k.eval (hmsosPhysicalReferenceEdgeField M))
  have hv (f' : JointLimitCylinder Edge Bool) :=
    sosHistoryReferenceCylinder_average_tendsto hβ L hL hQ n a b hw f' hsc hβk
  have href : Tendsto (fun j => |avg (f.mul g₁) j - avg f j * avg g₁ j|) atTop
      (𝓝 |jointLimitCovariance μ f.eval (fun x => g.eval (x ∘ translatedEdge u))|) := by
    simpa only [avg, g₁, μ, μQ, jointLimitCovariance, JointLimitCylinder.mul_eval,
      JointLimitCylinder.reindex_eval] using ((hv (f.mul g₁)).sub ((hv f).mul (hv g₁))).abs
  have hprob := ((eventReal_tendsto hweak (E' ∩ G') (hEc.inter hGc)).sub
    ((eventReal_tendsto hweak E' hEc).mul (eventReal_tendsto hweak G' hGc))).abs
  have hsep' := sosProjectedWindows_eventually_separated A X s n a b hw.1 hsep
  obtain ⟨NX, hNX⟩ := sosHistoryQuery_eventually_in_halfBall X o
  obtain ⟨m,hm⟩ := exists_nat_ge ((t : ℝ) + max 0 (periodDistance true p o))
  let M₀ := max (max t NX) m
  obtain ⟨Nvol,hvol⟩ := sosPhysicalHistoryVolumeRadius_eventually K hK β M₀ o
  obtain ⟨Nchart,hchart⟩ := sosPhysicalRadiusHistoryChart_eventually K hK β t (Nat.cast_nonneg _)
  have hbound : ∀ᶠ j in atTop,
      |(P j : Measure SosHistoryJointRecord).real (E' ∩ G') - (P j : Measure SosHistoryJointRecord).real E' *
        (P j : Measure SosHistoryJointRecord).real G'| ≤
      radiusError β C' c' A s + 2 * (radiusError β C c A t + radiusError β C c W t) +
        |avg (f.mul g₁) j - avg f j * avg g₁ j| := by
    filter_upwards [hsc, hwK n a b hw, hw.1.eventually_ge_atTop Na, hw.1.eventually_ge_atTop Nc,
      hw.1.eventually_ge_atTop Nvol, hw.1.eventually_ge_atTop Nchart, hsep'] with j hB hj hja hjc hjv hjchart hsepj
    obtain ⟨hR,hV⟩ := hvol (n j) (a j) (b j) hjv hj
    let B := hB.some
    let chart (q : DiagonalPoint) : SosPhysicalHistoryChartSystem (n j) (a j) (b j) β t q :=
      fun m => (hchart (n j) (a j) (b j) hjchart hj (sosPhysicalImageReference m)
        (sosPhysicalImageReference_monotone m) q).some
    let v := sosPhysicalHistoryVolumeRadius (n j) (a j) (b j) β o
    have htv : t ≤ v := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
    have hXv : NX ≤ v := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
    have hmv : (m : ℝ) ≤ (v : ℝ) := by
      exact_mod_cast (le_max_right (max t NX) m).trans hR
    have hpv : (t : ℝ) + periodDistance true p o ≤ (v : ℝ) := by
      linarith [le_max_right (0 : ℝ) (periodDistance true p o)]
    have hov : (t : ℝ) + periodDistance true o o ≤ (v : ℝ) := by
      simpa [periodDistance_eq_orthonormal_dist] using (show (t : ℝ) ≤ (v : ℝ) by exact_mod_cast htv)
    have hAv := (hRA v (((le_max_left _ _).trans (Nat.le_add_left _ _)).trans htv)).1
    have hX := (hNX v hXv).1
    let D : SosPhysicalHistoryChartSystem (n j) (a j) (b j) β t (p + realHex (-u)) :=
      hp.symm ▸ chart o
    have hD : ∀ x ∈ W, periodDistance true (triangleCenter x) (p + realHex (-u)) ≤ (t : ℝ) + 1 :=
      hp.symm ▸ hWt.1
    let mean (U : Finset HexVertex) (V : Set Data) (M : RootingVolumeTorusTiling (n j) (a j) (b j)) :=
      ((sosCompleteHistoryPMF B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)
        hβk).map (fun h => sosPhysicalHistoryVolumeObservation β o ⟨M,h⟩ U)).toMeasure.real
        {d | (hmsosPhysicalReferenceEdgeField M,d) ∈ V}
    let a₁ (M : RootingVolumeTorusTiling (n j) (a j) (b j)) := f.eval (hmsosPhysicalReferenceEdgeField M)
    let b₁ (M : RootingVolumeTorusTiling (n j) (a j) (b j)) := g₁.eval (hmsosPhysicalReferenceEdgeField M)
    have hfa := sosPhysicalHistoryVolumeKernel_annealedMeanError hB hV (chart o) hβ hβp hβk
      A hAt.1 hov hAv (fun M => {d | (hmsosPhysicalReferenceEdgeField M,d) ∈ E})
    have hgb := sosHistoryVolumeShiftedMean_error_le hβ hβp hβk B₀ hB hV u (chart p) D W J T hpv hD hX
    have hta (U : Finset HexVertex)
        (hU : U.image (quotientHex (diagonalLattice (n j) (a j) (b j))) ⊆
          sosTriangleBall (n j) (a j) (b j) (flatTorusProjection (n j) (a j) (b j) o) (t / (2 : ℝ))) :
        2 * sosImageExpectation β (sosPhysicalImageLocalTV B hβk
          (U.image (quotientHex (diagonalLattice (n j) (a j) (b j))))
          (flatTorusProjection (n j) (a j) (b j) o) t) ≤ radiusError β C c U t := by
      have he := ha' (n j) (a j) (b j) hja hj B
        (U.image (quotientHex (diagonalLattice (n j) (a j) (b j))))
        (flatTorusProjection (n j) (a j) (b j) o) (t : ℝ≥0) hU
      rw [NNReal.coe_natCast] at he
      unfold radiusError
      refine (mul_le_mul_of_nonneg_left he (by norm_num)).trans ?_
      gcongr
      exact_mod_cast Finset.card_image_le
    have hf' : sosImageExpectation β (fun M => |mean A E M - a₁ M|) ≤ radiusError β C c A t := by
      have he (M : RootingVolumeTorusTiling (n j) (a j) (b j)) :=
        sosHistoryCutoffEventMean_eval_on_reference hβp B₀ B M (chart o M) A I S
      simp only [a₁, f, he]
      exact hfa.trans (hta A (hAt.2 _ _ _))
    have hg' : sosImageExpectation β (fun M => |mean X G M - b₁ M|) ≤ radiusError β C c W t := by
      dsimp only at hgb
      rw [hp] at hgb
      exact hgb.trans (hta W (hWt.2 _ _ _))
    have hmeanB (M : RootingVolumeTorusTiling (n j) (a j) (b j)) : |mean A E M| ≤ 1 := by
      unfold mean
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hb₁ (M : RootingVolumeTorusTiling (n j) (a j) (b j)) : |b₁ M| ≤ 1 :=
      g.eval_bound (hmsosPhysicalReferenceEdgeField M ∘ translatedEdge u)
    have hErr := sosImageCovariance_error_le hβ (mean A E) (mean X G) a₁ b₁ hmeanB hb₁
    dsimp only at hErr
    have he := hcov' (n j) (a j) (b j) hjc hj hB o hV A X (s : ℝ≥0) hAv hX hsepj E G hE hG
    dsimp only at he
    rw [NNReal.coe_natCast] at he
    change |(P j : Measure SosHistoryJointRecord).real (E' ∩ G') -
      (P j : Measure SosHistoryJointRecord).real E' * (P j : Measure SosHistoryJointRecord).real G'| ≤
      _ + |sosImageExpectation β (fun M => mean A E M * mean X G M) -
        sosImageExpectation β (mean A E) * sosImageExpectation β (mean X G)| at he
    have htri := abs_sub_le
      (sosImageExpectation β (fun M => mean A E M * mean X G M) -
        sosImageExpectation β (mean A E) * sosImageExpectation β (mean X G))
      (avg (f.mul g₁) j - avg f j * avg g₁ j) 0
    rw [sub_zero, sub_zero] at htri
    have hfin := htri.trans (add_le_add
      (hErr.trans (mul_le_mul_of_nonneg_left (add_le_add hf' hg') (by norm_num))) le_rfl)
    have hsepBound :
        C' * A.card * (Real.exp (-c' * β ^ (3/10 : ℝ) * (s : ℝ)) +
          Real.exp (-c' * historyRadius β * (s : ℝ))) ≤ radiusError β C' c' A s := by
      unfold radiusError
      have hh : 0 ≤ C' * A.card * (Real.exp (-c' * β ^ (3/10 : ℝ) * (s : ℝ)) +
        Real.exp (-c' * historyRadius β * (s : ℝ))) := by positivity
      linarith
    exact (he.trans (add_le_add hsepBound hfin)).trans_eq (by ring)
  have hlim : |μQ.real (E' ∩ G') - μQ.real E' * μQ.real G'| ≤
      radiusError β C' c' A s + 2 * (radiusError β C c A t + radiusError β C c W t) +
        |jointLimitCovariance μ f.eval (fun x => g.eval (x ∘ translatedEdge u))| :=
    le_of_tendsto_of_tendsto hprob (tendsto_const_nhds.add href) hbound
  rw [Real.dist_eq, sub_zero] at hu
  change radiusError β C c A t + radiusError β C c W t < δ at hr
  change radiusError β C' c' A s < δ at hs
  rw [hpres] at hlim
  rw [Real.dist_eq, ← hpre]
  dsimp only [δ] at *
  linarith

/-- The SOS diagonal history limit has the joint, stationary and mixing
conclusions of Corollary 6.14 [`cor:history-joint-diagonal`], conditional on the exact
interacting witness tail and the reference limit and mixing clauses of
Theorem 5.1 [`thm:coefficient-rg`]. -/
theorem sosHistoryJointDiagonal_of_interactingWitnessTail
    (htail : SosInteractingWitnessTailStatement)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ≥ β₀, ∀ (hβ : 0 < β)
      (L : StationaryErgodicLozengeLaw), SosDiagonalReferenceLimit β θ₁ θ₂ L →
      HmsosMixingLozengeLaw L →
      ∀ o : DiagonalPoint, ∃! Q : ProbabilityMeasure SosHistoryJointRecord,
        SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q ∧
          (∀ u : HexCoord, MeasurePreserving (sosHistoryJointSpatialShift u)
            (Q : Measure SosHistoryJointRecord) Q) ∧ SosHistoryJointMixing Q := by
  obtain ⟨β₁, hβ₁, hstat⟩ := sosHistoryJointPalmStationaryLimit_of_interactingWitnessTail htail hθ₁ hθ₂
  obtain ⟨β₂, hmix⟩ := sosHistoryJoint_mixing_of_source
    (sosConditionalLocality_of_mixedEnvelopes sosMixedEnvelopes_statement_node htail) hθ₁ hθ₂
  refine ⟨max β₁ β₂, hβ₁.trans_le (le_max_left _ _), ?_⟩
  intro β hβ₀ hβ L hL hLmix o
  obtain ⟨Q, ⟨hQ, hsta⟩, hu⟩ := hstat β ((le_max_left _ _).trans hβ₀) hβ L hL o
  refine ⟨Q, ⟨hQ, hsta, hmix β ((le_max_right _ _).trans hβ₀) hβ L o Q hL hLmix hQ hsta⟩, ?_⟩
  exact fun R hR => hu R ⟨hR.1,hR.2.1⟩

end
end TiltedIsing.Impl.Transfer
end
