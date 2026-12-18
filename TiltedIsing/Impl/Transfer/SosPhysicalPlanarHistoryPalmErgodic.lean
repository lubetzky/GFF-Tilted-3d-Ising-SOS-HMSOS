-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryPalmShift
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitErgodicity
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitMatchingAction

/-! # Ergodicity of the reconstructed SOS physical triple -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
noncomputable section

/-- On two horizontal roots of the same joint sample, the physical
triple laws use the same decorated configuration up to rerooting,
§6.4 [`sec:sos-physical-limit`]. -/
theorem sosHistoryPalmTripleLaw_ergodic_of_mixing
    {β θ₁ θ₂ : ℝ} {hβ : 0 < β} (hR : 2 ≤ historyRadius β)
    {L : StationaryErgodicLozengeLaw} (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    {o : DiagonalPoint} {Q : ProbabilityMeasure SosHistoryJointRecord}
    (hQ : SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q)
    (hs : ∀ u, MeasurePreserving (sosHistoryJointSpatialShift u) (Q : Measure _) Q)
    (hmix : SosHistoryJointMixing Q)
    (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂)
    (E : Set SosPhysicalTriple) (hE : MeasurableSet E)
    (hinv : ∀ v, sosPhysicalTripleShift v ⁻¹' E = E) :
    (sosHistoryPalmTripleLaw Q : Measure SosPhysicalTriple) E = 0 ∨
      (sosHistoryPalmTripleLaw Q : Measure SosPhysicalTriple) Eᶜ = 0 := by
  let S := sosHistoryRecordPalmEvent
  let q : Measure SosHistoryJointRecord := Q
  let P := conditionProbabilityMeasure Q S
  have hS : MeasurableSet S := sosHistoryRecordPalmEvent_isClopen.2.measurableSet
  have hpos : 0 < Q S := sosHistoryRecordPalmEvent_positive_of_source hβ L hL o n a b hw Q
    (sosHistoryCode_tendsto_of_cylinderTV (hQ.localTV n a b hw))
  have hP : (P : Measure _) = (q S)⁻¹ • q.restrict S := hmsosConditionMeasure_eq Q S hpos
  have hl := sosHistoryPalmMarkedProject_completeLists_ae hR hL hQ n a b hw
  have hn := sosHistoryJointPalmLimit_nativeReference_of_source hR hL hQ n a b hw
  have hdata :
      ∀ᵐ x ∂(P : Measure SosHistoryJointRecord),
        x.HasCoherentLists β ∧
        ∃ (M : PlaneHoneycombMatching) (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)),
          hmsosRawMatchingObservation M = (fun e => x (Sum.inl e)) ∧
          (∀ (A : Finset HexVertex) (F : Finset SosPlanarHistoryCode),
            x (Sum.inr A) = SosPlanarHistoryObservation.ofCodes F →
            ∀ d ∈ F, ∃ h : SosFinitePlanarHistory (sosPalmPlanarReference M hM),
              (d.pattern : Set _) ⊆ (sosPalmPlanarReference M hM).tiling ∧
              (sosPlanarHistoryCode d.pattern h).normalize (sosPalmPlanarReference M hM) = d) ∧
          (∀ c, ∃ j, x ∈ sosPalmCubeCell c j) ∧
          ∃ p, (sosHistoryPalmMarkedProject x).2 = sosMarkedColumnReadoutOfTriple p := by
    filter_upwards [hn,hl] with x ⟨hcoh,hcompat,M,hM,hraw,hfield,hreal⟩ hx
    obtain ⟨N,hN,hraw',lists,hlist,_,_,hc⟩ := hx
    have he : N = M := hmsosRawMatchingObservation_injective (hraw'.trans hraw.symm)
    subst N
    refine ⟨hcoh,M,hM,hraw,?_,hc,?_⟩
    · intro A F hF d hd
      obtain ⟨s,hs⟩ := (hreal A F hF d hd).exists
      refine ⟨s.val,?_,hs⟩
      intro e he
      apply (hfield e).mp (hcompat A e ?_)
      rw [hF]
      exact Finset.mem_biUnion.mpr ⟨d,hd,he⟩
    · rw [hlist]
      exact sosMarkedReadoutOfCompleteLists_isGraph _ lists
  have hnonzero : (q S)⁻¹ ≠ 0 := by simp [measure_ne_top]
  rw [hP, Measure.ae_ennreal_smul_measure_eq hnonzero] at hdata
  have hdata' := (ae_restrict_iff' hS).mp hdata
  let A := S ∩ sosDecodeHistoryPalm ⁻¹' E
  let B := S ∩ sosDecodeHistoryPalm ⁻¹' Eᶜ
  have hA : MeasurableSet A := hS.inter (sosDecodeHistoryPalm_measurable hE)
  have hB : MeasurableSet B := hS.inter (sosDecodeHistoryPalm_measurable hE.compl)
  have hzero (u : HexCoord) : q (A ∩ sosHistoryJointSpatialShift u ⁻¹' B) = 0 := by
    apply compl_mem_ae_iff.mp
    change ∀ᵐ x ∂q, x ∉ A ∩ sosHistoryJointSpatialShift u ⁻¹' B
    filter_upwards [hdata', (hs u).quasiMeasurePreserving.ae hdata'] with x hx hy
    rintro ⟨⟨hp,hEx⟩,hq,hEy⟩
    obtain ⟨hcoh,M,hM,hraw,hreal,hcx,hg⟩ := hx hp
    obtain ⟨_,N,hN,hraw',_,hcy,_⟩ := hy hq
    obtain ⟨v,hv⟩ := sosDecodeHistoryPalm_spatialShift x u M N hM hN hraw hraw' hp hq hcoh hreal hcx hcy hg
    apply hEy
    rw [hv]
    change sosDecodeHistoryPalm x ∈ sosPhysicalTripleShift v ⁻¹' E
    rwa [hinv v]
  have hm := hmix A B hA hB
  change Tendsto (fun u : HexCoord => (q (A ∩ sosHistoryJointSpatialShift u ⁻¹' B)).toReal)
    cofinite (𝓝 ((q A).toReal * (q B).toReal)) at hm
  simp only [hzero, ENNReal.toReal_zero] at hm
  have hprod : (q A).toReal * (q B).toReal = 0 := tendsto_nhds_unique hm tendsto_const_nhds
  have hmap (F : Set SosPhysicalTriple) (hF : MeasurableSet F)
      (hz : q (S ∩ sosDecodeHistoryPalm ⁻¹' F) = 0) :
      (sosHistoryPalmTripleLaw Q : Measure SosPhysicalTriple) F = 0 := by
    change ((P.map sosDecodeHistoryPalm : ProbabilityMeasure SosPhysicalTriple) : Measure SosPhysicalTriple) F = 0
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply sosDecodeHistoryPalm_measurable hF,
      hP, Measure.smul_apply, Measure.restrict_apply (sosDecodeHistoryPalm_measurable hF),
      Set.inter_comm, hz, smul_zero]
  rcases mul_eq_zero.mp hprod with ha|hb
  · exact Or.inl (hmap E hE ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top q A) (by simp)).mp (by simpa using ha)))
  · exact Or.inr (hmap Eᶜ hE.compl ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top q B) (by simp)).mp (by simpa using hb)))

end
end TiltedIsing.Impl.Transfer
end
