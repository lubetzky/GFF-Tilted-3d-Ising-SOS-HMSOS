-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryTotalCovariance
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryJointLaw

/-! # The source covariance estimate for actual paired SOS chart events -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos.Overlap.TypeGas
open scoped Classical NNReal
noncomputable section

local instance sosWindowCovarianceTriangleEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- The complete code at a fixed cutoff, read from the full finite
history family at its actual reference. -/
def sosHistoryRadiusCode {n a b : ℕ+} {β ρ : ℝ} {o : DiagonalPoint}
    (B : SosEnlargedCoefficientScales n a b β)
    (C : SosPhysicalHistoryChartSystem n a b β ρ o) (A : Finset HexVertex)
    (M : RootingVolumeTorusTiling n a b) (X : Finset (SosPhysicalImageComponent B M)) :
    SosPlanarHistoryObservation :=
  let φ := sosPhysicalImageReference M
  let hφ := sosPhysicalImageReference_monotone M
  (C M).normalizedObservation hφ B
    (localTypeList (sosObservedComponentTypes B φ hφ
      (A.image (quotientHex (diagonalLattice n a b)))) X)

/-- The paired window events of the actual Gibbs law have only two
covariance terms. The source annealed locality bound controls the
conditional contribution at every period for which the windows have
the prescribed flat separation. -/
theorem sosPhysicalHistoryTwoWindow_covariance_of_source
    (hlocal : SosConditionalLocalityStatement) (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) :
    ∃ C₀ c β₀ : ℝ, 0 < C₀ ∧ 0 < c ∧ ∀ β ≥ β₀, ∀ hpos : 0 < β,
      ∃ hβ : sosKernelTemperatureThreshold ≤ β, ∃ N : ℕ,
      ∀ n a b : ℕ+, N ≤ (n : ℕ) →
        ((a : ℝ) / (n : ℝ), (b : ℝ) / (n : ℝ)) ∈ K →
        ∀ (B : SosEnlargedCoefficientScales n a b β)
          (ρ σ : ℝ) (o p : DiagonalPoint)
          (C : SosPhysicalHistoryChartSystem n a b β ρ o)
          (D : SosPhysicalHistoryChartSystem n a b β σ p)
          (A W : Finset HexVertex) (r : ℝ≥0),
        SosTriangleSetsSeparated
          (A.image (quotientHex (diagonalLattice n a b)))
          (W.image (quotientHex (diagonalLattice n a b))) r →
        ∀ (E F : Set (PhysicalPalmDiagonalData SosPlanarHistoryObservation)),
          MeasurableSet E → MeasurableSet F →
        let decode (M : RootingVolumeTorusTiling n a b) (X : Finset (SosPhysicalImageComponent B M)) :=
          (sosHistoryRadiusCode B C A M X, sosHistoryRadiusCode B D W M X)
        let decorate (x : SosPhysicalDiagonalHistory n a b) := decode x.1
          (sosHistory_overlapGasEquiv B (sosPhysicalImageReference x.1)
            (sosPhysicalImageReference_monotone x.1) x.2).val
        let P := sosPhysicalDiagonalMeasure β (decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm)
        let E' := (fun x : PhysicalPalmDiagonalData (SosPlanarHistoryObservation × SosPlanarHistoryObservation) =>
            (x.1,x.2.1)) ⁻¹' E
        let F' := (fun x : PhysicalPalmDiagonalData (SosPlanarHistoryObservation × SosPlanarHistoryObservation) =>
            (x.1,x.2.2)) ⁻¹' F
        let f := sosHistoryRadiusCodeObservable B C A
          (fun M d => if (hmsosPhysicalReferenceEdgeField M,d) ∈ E then 1 else 0)
        let g := sosHistoryRadiusCodeObservable B D W
          (fun M d => if (hmsosPhysicalReferenceEdgeField M,d) ∈ F then 1 else 0)
        let π (M : RootingVolumeTorusTiling n a b) :=
          sosOverlapFullLaw B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) hβ
        let fmean := fun M => expectation (π M) (f M)
        let gmean := fun M => expectation (π M) (g M)
        |P.real (E' ∩ F') - P.real E' * P.real F'| ≤
          C₀ * A.card * (Real.exp (-c * β ^ (3/10 : ℝ) * r) +
            Real.exp (-c * historyRadius β * r)) +
          |sosImageExpectation β (fun M => fmean M * gmean M) -
            sosImageExpectation β fmean * sosImageExpectation β gmean| := by
  obtain ⟨C₀,c,β₀,hC,hc,h⟩ := sosHistoryRadiusCode_annealedCovariance_of_source hlocal K hK
  refine ⟨C₀,c,β₀,hC,hc,fun β hβ₀ hβpos => ?_⟩
  obtain ⟨hβ,N,h⟩ := h β hβ₀
  refine ⟨hβ,N,fun n a b hn hK' B ρ σ o p C D A W r hsep E F hE hF => ?_⟩
  intro decode decorate P E' F' f g π fmean gmean
  have hE' : MeasurableSet E' := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hE
  have hF' : MeasurableSet F' := (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hF
  have h₁ := sosPhysicalDiagonalMeasure_eventCovariance_le B hβpos hβ decode E' F' hE' hF'
  have h₂ := h n a b hn hK' B ρ σ o p C D A W r hsep
    (fun M d => if (hmsosPhysicalReferenceEdgeField M,d) ∈ E then 1 else 0)
    (fun M d => if (hmsosPhysicalReferenceEdgeField M,d) ∈ F then 1 else 0)
    1 1 zero_le_one zero_le_one
    (fun M d => by split <;> norm_num) (fun M d => by split <;> norm_num)
  have hE'' :
      (fun M X => if (hmsosPhysicalReferenceEdgeField M, decode M X) ∈ E' then (1 : ℝ) else 0) = f := by
    funext M X
    rfl
  have hF'' :
      (fun M X => if (hmsosPhysicalReferenceEdgeField M, decode M X) ∈ F' then (1 : ℝ) else 0) = g := by
    funext M X
    rfl
  dsimp only at h₁
  rw [hE'', hF''] at h₁
  refine h₁.trans (add_le_add ?_ le_rfl)
  simpa only [mul_one] using h₂

/-- Read one whole history query together with the full reference field. -/
def sosHistoryRecordQuery (A : Finset HexVertex) (x : SosHistoryJointRecord) :
    PhysicalPalmDiagonalData SosPlanarHistoryObservation :=
  (fun e => x (Sum.inl e), x (Sum.inr A))

theorem sosHistoryRecordQuery_continuous (A : Finset HexVertex) :
    Continuous (sosHistoryRecordQuery A) :=
  (continuous_pi fun _ => continuous_apply _).prodMk (continuous_apply _)

/-- The separated covariance bound directly on the growing-chart Gibbs
record, with the reference term written as covariance of the actual
conditional probabilities in its complete two-step fibers. -/
theorem sosHistoryVolumeJoint_covariance_of_source
    (hlocal : SosConditionalLocalityStatement) (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) :
    ∃ C₀ c β₀ : ℝ, 0 < C₀ ∧ 0 < c ∧ ∀ β ≥ β₀, ∀ hpos : 0 < β,
      ∃ hβ : sosKernelTemperatureThreshold ≤ β, ∃ N : ℕ,
      ∀ n a b : ℕ+, N ≤ (n : ℕ) →
        ((a : ℝ) / (n : ℝ), (b : ℝ) / (n : ℝ)) ∈ K →
        ∀ (hB : Nonempty (SosEnlargedCoefficientScales n a b β)) (o : DiagonalPoint)
          (hC : Nonempty (SosPhysicalHistoryChartSystem n a b β
            (sosPhysicalHistoryVolumeRadius n a b β o) o))
          (A W : Finset HexVertex) (r : ℝ≥0),
        (∀ t ∈ A, periodDistance true (triangleCenter t) o ≤
          (sosPhysicalHistoryVolumeRadius n a b β o : ℝ) + 1) →
        (∀ t ∈ W, periodDistance true (triangleCenter t) o ≤
          (sosPhysicalHistoryVolumeRadius n a b β o : ℝ) + 1) →
        SosTriangleSetsSeparated
          (A.image (quotientHex (diagonalLattice n a b)))
          (W.image (quotientHex (diagonalLattice n a b))) r →
        ∀ (E F : Set (PhysicalPalmDiagonalData SosPlanarHistoryObservation)),
          MeasurableSet E → MeasurableSet F →
        let B := hB.some
        let P := (sosHistoryVolumeJointLaw (n := n) (a := a) (b := b) β hpos o :
          Measure SosHistoryJointRecord)
        let E' := sosHistoryRecordQuery A ⁻¹' E
        let F' := sosHistoryRecordQuery W ⁻¹' F
        let mean (U : Finset HexVertex) (S : Set (PhysicalPalmDiagonalData SosPlanarHistoryObservation))
            (M : RootingVolumeTorusTiling n a b) :=
          ((sosCompleteHistoryPMF B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)
            hβ).map (fun h => sosPhysicalHistoryVolumeObservation β o ⟨M,h⟩ U)).toMeasure.real
              {d | (hmsosPhysicalReferenceEdgeField M,d) ∈ S}
        let fmean := mean A E
        let gmean := mean W F
        |P.real (E' ∩ F') - P.real E' * P.real F'| ≤
          C₀ * A.card * (Real.exp (-c * β ^ (3/10 : ℝ) * r) + Real.exp (-c * historyRadius β * r)) +
          |sosImageExpectation β (fun M => fmean M * gmean M) -
            sosImageExpectation β fmean * sosImageExpectation β gmean| := by
  obtain ⟨C₀,c,β₀,hC₀,hc,h⟩ := sosHistoryRadiusCode_annealedCovariance_of_source hlocal K hK
  refine ⟨C₀,c,β₀,hC₀,hc,fun β hβ₀ hpos => ?_⟩
  obtain ⟨hβ,N,h⟩ := h β hβ₀
  refine ⟨hβ,N,fun n a b hn hK' hB o hC A W r hA hW hsep E F hE hF => ?_⟩
  intro B P E' F' mean fmean gmean
  let Q := sosPhysicalDiagonalHistoryEquiv n a b
  let R := sosPhysicalHistoryVolumeRadius n a b β o
  let D := Finset HexVertex → SosPlanarHistoryObservation
  let chart := hC.some
  let decode (M : RootingVolumeTorusTiling n a b) (X : Finset (SosPhysicalImageComponent B M))
      (U : Finset HexVertex) : SosPlanarHistoryObservation :=
    if ∀ t ∈ U, periodDistance true (triangleCenter t) o ≤ (R : ℝ) + 1
      then sosHistoryRadiusCode B chart U M X else SosPlanarHistoryObservation.failed
  let ed (x : PhysicalPalmDiagonalData D) := (x.1,x.2 A)
  let fd (x : PhysicalPalmDiagonalData D) := (x.1,x.2 W)
  let T := sosHistoryJointRecordEquiv
  have hd (q : SosPhysicalDiagonalHistory n a b) :
      decode q.1 (sosHistory_overlapGasEquiv B (sosPhysicalImageReference q.1)
        (sosPhysicalImageReference_monotone q.1) q.2).val =
          sosPhysicalHistoryVolumeObservation β o q := by
    funext U
    unfold sosPhysicalHistoryVolumeObservation
    dsimp only
    rw [dite_eq_left hB, dite_eq_left hC]
    rfl
  let dec (q : SosPhysicalDiagonalHistory n a b) :=
    decode q.1 (sosHistory_overlapGasEquiv B (sosPhysicalImageReference q.1)
      (sosPhysicalImageReference_monotone q.1) q.2).val
  let μ := sosPhysicalDiagonalMeasure β (dec ∘ Q.symm)
  have hP : P = μ.map T := by
    change ((sosPhysicalDiagonalMeasure β
      (fun q => sosPhysicalHistoryVolumeObservation β o (Q.symm q))).map T) = _
    rw [show (fun q => sosPhysicalHistoryVolumeObservation β o (Q.symm q)) = dec ∘ Q.symm
      from funext (fun q => (hd (Q.symm q)).symm)]
  have hE₀ : MeasurableSet (ed ⁻¹' E) :=
    (measurable_fst.prodMk ((measurable_pi_apply A).comp measurable_snd)) hE
  have hF₀ : MeasurableSet (fd ⁻¹' F) :=
    (measurable_fst.prodMk ((measurable_pi_apply W).comp measurable_snd)) hF
  have hE' : MeasurableSet E' := (sosHistoryRecordQuery_continuous A).measurable hE
  have hF' : MeasurableSet F' := (sosHistoryRecordQuery_continuous W).measurable hF
  have hcov := sosPhysicalDiagonalMeasure_eventCovariance_le B hpos hβ decode
    (ed ⁻¹' E) (fd ⁻¹' F) hE₀ hF₀
  dsimp only at hcov
  rw [hP, map_measureReal_apply T.measurable (hE'.inter hF'),
    map_measureReal_apply T.measurable hE', map_measureReal_apply T.measurable hF']
  change |μ.real (ed ⁻¹' E ∩ fd ⁻¹' F) - μ.real (ed ⁻¹' E) * μ.real (fd ⁻¹' F)| ≤ _
  refine hcov.trans (add_le_add ?_ ?_)
  · have hf :
        (fun M X => if (hmsosPhysicalReferenceEdgeField M, decode M X) ∈ ed ⁻¹' E
          then (1 : ℝ) else 0) =
        sosHistoryRadiusCodeObservable B chart A
          (fun M d => if (hmsosPhysicalReferenceEdgeField M,d) ∈ E then 1 else 0) := by
      funext M X
      change (if (hmsosPhysicalReferenceEdgeField M,decode M X A) ∈ E then (1 : ℝ) else 0) = _
      rw [show decode M X A = sosHistoryRadiusCode B chart A M X from ite_eq_left hA]
      rfl
    have hg :
        (fun M X => if (hmsosPhysicalReferenceEdgeField M, decode M X) ∈ fd ⁻¹' F
          then (1 : ℝ) else 0) =
        sosHistoryRadiusCodeObservable B chart W
          (fun M d => if (hmsosPhysicalReferenceEdgeField M,d) ∈ F then 1 else 0) := by
      funext M X
      change (if (hmsosPhysicalReferenceEdgeField M,decode M X W) ∈ F then (1 : ℝ) else 0) = _
      rw [show decode M X W = sosHistoryRadiusCode B chart W M X from ite_eq_left hW]
      rfl
    rw [hf,hg]
    have he := h n a b hn hK' B R R o o chart chart A W r hsep
      (fun M d => if (hmsosPhysicalReferenceEdgeField M,d) ∈ E then 1 else 0)
      (fun M d => if (hmsosPhysicalReferenceEdgeField M,d) ∈ F then 1 else 0)
      1 1 zero_le_one zero_le_one (fun M d => by split <;> norm_num)
      (fun M d => by split <;> norm_num)
    simpa only [mul_one] using he
  · have hm (U : Finset HexVertex) (S : Set (PhysicalPalmDiagonalData SosPlanarHistoryObservation))
        (hS : MeasurableSet S) (M : RootingVolumeTorusTiling n a b) :
        expectation (sosOverlapFullLaw B (sosPhysicalImageReference M)
          (sosPhysicalImageReference_monotone M) hβ) (fun X =>
            if (hmsosPhysicalReferenceEdgeField M, decode M X U) ∈ S then 1 else 0) =
              mean U S M := by
      let V := {d | (hmsosPhysicalReferenceEdgeField M,d) ∈ S}
      have hV : MeasurableSet V := (measurable_const.prodMk measurable_id) hS
      change expectation (sosOverlapFullLaw B (sosPhysicalImageReference M)
        (sosPhysicalImageReference_monotone M) hβ)
          (fun X => if decode M X U ∈ V then 1 else 0) = _
      rw [← sosCompleteHistoryPMF_event_eq_gasExpectation B (sosPhysicalImageReference M)
        (sosPhysicalImageReference_monotone M) hβ (fun X => decode M X U) V hV]
      have he (s : twoStepHistory n a b (sosPhysicalImageReference M)
          (sosPhysicalImageReference_monotone M)) := congrFun (hd ⟨M,s⟩) U
      simp only [he, mean, V]
    let π (M : RootingVolumeTorusTiling n a b) :=
      sosOverlapFullLaw B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) hβ
    let f (M : RootingVolumeTorusTiling n a b) :=
      expectation (π M) (fun X => if (hmsosPhysicalReferenceEdgeField M, decode M X A) ∈ E then 1 else 0)
    let g (M : RootingVolumeTorusTiling n a b) :=
      expectation (π M) (fun X => if (hmsosPhysicalReferenceEdgeField M, decode M X W) ∈ F then 1 else 0)
    change |sosImageExpectation β (fun M => f M * g M) -
      sosImageExpectation β f * sosImageExpectation β g| ≤ _
    rw [show f = fmean from funext (hm A E hE), show g = gmean from funext (hm W F hF)]

end
end TiltedIsing.Impl.Transfer
end
