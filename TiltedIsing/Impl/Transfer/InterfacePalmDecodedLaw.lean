-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfacePalmErgodicity
public import TiltedIsing.Impl.Transfer.InterfaceDecoderMeasurable
import Mathlib.Tactic

/-! # Stationarity and ergodicity of the decoded physical law -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical ENNReal

/-- On the proper Palm section, decoder covariance is pointwise for the
physical action that moves all the diagonal records. -/
theorem interfaceDecode_palmShift (v : HexCoord) (x : InterfaceJointPalmSample) :
    interfaceDecode (interfaceJointPalmShift v x).1 =
      interfacePhysicalHistoryShift v (interfaceDecode x.1) := by
  let M := interfaceInv x.1.2
  have hgraph := x.2.2.1
  have hends := (matchingSurface_graph_iff_vertical_ends M).mp hgraph
  have hbase : interfaceBlackOrientationField M = x.1.2 :=
    interfaceBlackOrientationField_interfaceInv x.2.1
  have hcov := interfaceDecode_shift_history M hgraph hends x.1.1 v
  rw [hbase] at hcov
  change interfaceDecode (interfaceJointLimitShift (interfaceJointPalmAnchor v x) x.1) =
    interfacePhysicalHistoryShift v (interfaceDecode x.1)
  rw [← interfaceJointPalmAnchor_eq]
  exact hcov

/-- Horizontal conditioning on the actual joint limit agrees almost
surely with the proper horizontal section. -/
theorem interfaceJointPalmSection_ae_eq (Q : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (hv : ∀ᵐ x ∂(Q : Measure InterfaceJointLimitConfiguration), InterfaceBaseValid x.2)
    (hm : InterfaceJointStationaryMixing Q)
    (hpos : ∀ i : Fin 3, 0 < (Q : Measure _).real (interfaceBaseEvent 0 i)) :
    interfaceJointPalmSection =ᵐ[(Q : Measure _)] interfaceJointHorizontalFace := by
  filter_upwards [hv, interfaceBase_proper_ae Q hv hm hpos] with x hx hg
  have h := congrFun (interfaceBlackOrientationField_interfaceInv hx) 0
  change (InterfaceBaseValid x.2 ∧
    (IsGraphConfiguration (matchingSurface (interfaceInv x.2)) ∧
      (interfaceInv x.2).val (blackVertex 0) = 2)) = (x.2 0 = 2)
  change (interfaceInv x.2).val (blackVertex 0) = x.2 0 at h
  rw [h]
  simp [hx, hg.1]

/-- The decoded conditional law is the stationary ergodic physical
factor of the complete joint limit (the proof of Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Theorem 6.3 [`thm:interface-gff-complete`]). -/
theorem interfaceDecodedPalmLaw_of_mixing (Q : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (hv : ∀ᵐ x ∂(Q : Measure InterfaceJointLimitConfiguration), InterfaceBaseValid x.2)
    (hm : InterfaceJointStationaryMixing Q)
    (hpos : ∀ i : Fin 3, 0 < (Q : Measure _).real (interfaceBaseEvent 0 i)) :
    ∃ μ : ProbabilityMeasure InterfacePhysicalHistory,
      (μ : Measure _) = (ProbabilityTheory.cond (Q : Measure _) interfaceJointHorizontalFace).map
        interfaceDecode ∧ InterfacePhysicalHistoryStationaryErgodic μ := by
  let ρ := (Q : Measure InterfaceJointLimitConfiguration)
  let F := interfaceJointHorizontalFace
  let coe : InterfaceJointPalmSample → InterfaceJointLimitConfiguration := Subtype.val
  let raw := ρ.comap coe
  let c := (ρ F)⁻¹
  let read : InterfaceJointPalmSample → InterfacePhysicalHistory := interfaceDecode ∘ coe
  have hread : Measurable read := measurable_interfaceDecode.comp measurable_subtype_coe
  have hcond : (c • raw).map coe = ProbabilityTheory.cond ρ F := by
    rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable]
    change c • ((ρ.comap coe).map coe) = _
    rw [map_comap_subtype_coe measurableSet_interfaceJointPalmSection,
      Measure.restrict_congr_set (interfaceJointPalmSection_ae_eq Q hv hm hpos)]
    rfl
  have hpush : (c • raw).map read = (ProbabilityTheory.cond ρ F).map interfaceDecode := by
    rw [← hcond, Measure.map_map measurable_interfaceDecode measurable_subtype_coe]
  have hmass : ρ F ≠ 0 := by
    have h := hpos 2
    change 0 < (ρ F).toReal at h
    exact fun hzero => by simp [hzero] at h
  letI := ProbabilityTheory.cond_isProbabilityMeasure hmass
  letI : IsProbabilityMeasure ((ProbabilityTheory.cond ρ F).map interfaceDecode) :=
    (Measure.isProbabilityMeasure_map_iff measurable_interfaceDecode.aemeasurable).2 inferInstance
  let μ : ProbabilityMeasure InterfacePhysicalHistory :=
    ⟨(ProbabilityTheory.cond ρ F).map interfaceDecode, inferInstance⟩
  refine ⟨μ, rfl, ?_, ?_⟩
  · intro v
    let T := interfaceJointPalmShift v
    let S := interfacePhysicalHistoryShift v
    have hT := interfaceJointPalmShift_measurePreserving ρ hm.1 v
    have hS : Measurable S := measurable_interfacePhysicalHistoryShift v
    have hscale : (c • raw).map T = c • raw := by
      rw [Measure.map_smul _ hT.measurable.aemeasurable, hT.map_eq]
    have hcommute : S ∘ read = read ∘ T := funext fun x => (interfaceDecode_palmShift v x).symm
    refine ⟨hS, ?_⟩
    change Measure.map S ((ProbabilityTheory.cond ρ F).map interfaceDecode) = _
    rw [← hpush, Measure.map_map hS hread, hcommute,
      ← Measure.map_map hread hT.measurable, hscale]
    exact hpush
  · intro E hE hInv
    let A := read ⁻¹' E
    have hA : MeasurableSet A := hread hE
    have hAi (v : HexCoord) : (interfaceJointPalmShift v ⁻¹' A) =ᵐ[raw] A := by
      exact Filter.Eventually.of_forall fun x => by
        change ((interfaceDecode (interfaceJointPalmShift v x).1 ∈ E) =
          (interfaceDecode x.1 ∈ E))
        rw [interfaceDecode_palmShift]
        exact propext (Set.ext_iff.mp (hInv v) (read x))
    rcases interfaceJointPalm_ergodic_of_mixing Q hm A hA hAi with hz | hz
    · left
      change ((ProbabilityTheory.cond ρ F).map interfaceDecode) E = 0
      rw [← hpush, Measure.map_apply hread hE, Measure.smul_apply, smul_eq_mul]
      change c * raw A = 0
      rw [hz, mul_zero]
    · right
      apply (prob_compl_eq_zero_iff hE).mp
      change ((ProbabilityTheory.cond ρ F).map interfaceDecode) Eᶜ = 0
      rw [← hpush, Measure.map_apply hread hE.compl, Measure.smul_apply, smul_eq_mul]
      change c * raw Aᶜ = 0
      rw [hz, mul_zero]

end TiltedIsing.Impl.Transfer
end
