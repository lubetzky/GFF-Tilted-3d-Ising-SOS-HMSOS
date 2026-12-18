-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTaylorMultiplicity
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAnalytic
import Mathlib.Tactic

/-! # Transport the outer site coefficient limits to the ordered raw words -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge
open scoped ENNReal Topology

/-- An ordered marked child uses one support and the multi-index of
the original labelled marks. The Fermi phase and the alternating
sign act on the actual retained positions. -/
theorem vacuumPlanar_orderedSourceEndpoint_eq_multiplicity
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (e : PosWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let word := e.1 :: e.2
    let F := coefficientRgSourceTupleSupport word.get
    let label (i : Fin word.length) : F := ⟨word.get i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let occ := initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)
    let phase := initialEndpoint_orderingSign occ * infraredFermiPhase p (fun i => (α i).1) x
    firstStepOrderedSourceEndpoint w p e n α x =
      if 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero then
        phase * (w (Finset.univ.image occ) (coefficientRgSourceTupleMultiIndex label) *
          vacuumPlanarTaylorMultiplicity label)
      else 0 := by
  classical
  intro word F label occ phase
  let S := Finset.univ.image occ
  by_cases hn : 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero
  · have hS : S.Nonempty := by
      let i : Fin n := ⟨0, by omega⟩
      exact ⟨occ i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let v : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ := fun _ m => w S m
    have hs := coefficientRgFirstStepSourcePart_summable_of_markedNorm w a c ρ hw S hS F
    have hpos : (0 : ℝ) < ρ := by exact_mod_cast hρ
    obtain ⟨P,hP⟩ := coefficientRgFirstStepUltravioletSource_hasFPowerSeriesOnBall_of_weightedCoefficients
      v F hpos hs
    have he : (fun A : CoefficientRgFiniteSource F => coefficientRgFirstStepSourceField w p A n α x) =
        fun A => phase • coefficientRgFirstStepUltravioletSource v F A := by
      funext A
      unfold coefficientRgFirstStepSourceField coefficientRgZeroJetRaw
      rw [ite_eq_left hn]
      have hsupport : coefficientRgFirstStepSourcePart v A ∅ = coefficientRgFirstStepSourcePart w A S := rfl
      change initialEndpoint_orderedSupport (coefficientRgFirstStepSourcePart w A) occ *
        infraredFermiPhase p (fun i => (α i).1) x = phase * coefficientRgFirstStepSourcePart v A ∅
      rw [hsupport]
      have hocc : @Finset.image (Fin n) FieldOccurrence LinearOrder.toDecidableEq occ Finset.univ = S := by
        ext u
        simp only [S, Finset.mem_image]
      unfold initialEndpoint_orderedSupport phase
      rw [hocc]
      ring
    have hread : coefficientRgSourceTaylorReadout
          (fun A => phase • coefficientRgFirstStepUltravioletSource v F A) label =
        phase * coefficientRgSourceTaylorReadout (coefficientRgFirstStepUltravioletSource v F) label := by
      unfold coefficientRgSourceTaylorReadout
      rw [iteratedFDeriv_const_smul_apply' hP.analyticAt.contDiffAt]
      rw [smul_apply, smul_eq_mul]
      exact mul_left_comm _ _ _
    unfold firstStepOrderedSourceEndpoint coefficientRgSourceTupleReadout
    rw [ite_eq_left hn]
    change coefficientRgSourceTaylorReadout
      (fun A : CoefficientRgFiniteSource F => coefficientRgFirstStepSourceField w p A n α x) label = _
    rw [he, hread, vacuumPlanar_ultravioletReadout_eq_multiplicity v F hpos hs label]
  · unfold firstStepOrderedSourceEndpoint coefficientRgSourceTupleReadout
    rw [ite_eq_right hn]
    simp [coefficientRgSourceTaylorReadout, coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, hn]

/-- A support-level majorant for the positive ordered endpoint keeps
the same multiplicity factor as the actual child. The pointwise limit
uses the identical Fermi phase, including on the contact sector. -/
theorem vacuumPlanar_orderedMarkedWindow_limits_of_support
    [LinearOrder FieldOccurrence] {I : Type*} {l : Filter I}
    (w : I → Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (v E : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (hw : ∀ t, firstBulkSourceMarkedNorm (w t) a c ρ < ⊤)
    (hv : firstBulkSourceMarkedNorm v a c ρ < ⊤)
    (hE : firstBulkSourceMarkedNorm E a c ρ < ⊤)
    (hdom : ∀ t S m, ‖w t S m‖ ≤ ‖E S m‖)
    (hlim : ∀ S m, m ≠ 0 → Tendsto (fun t => w t S m) l (𝓝 (v S m)))
    (p : Fin 2 → ℝ × ℝ) (e : PosWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    (∀ t, ‖firstStepOrderedSourceEndpoint (w t) p e n α x‖ ≤
      ‖firstStepOrderedSourceEndpoint E p e n α x‖) ∧
    Tendsto (fun t => firstStepOrderedSourceEndpoint (w t) p e n α x) l
      (𝓝 (firstStepOrderedSourceEndpoint v p e n α x)) := by
  classical
  simp only [vacuumPlanar_orderedSourceEndpoint_eq_multiplicity _ a c ρ hρ
    (hw _), vacuumPlanar_orderedSourceEndpoint_eq_multiplicity _ a c ρ hρ hv,
    vacuumPlanar_orderedSourceEndpoint_eq_multiplicity _ a c ρ hρ hE]
  by_cases hn : 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero
  · simp only [ite_eq_left hn, norm_mul]
    refine ⟨fun t => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hdom t _ _) (norm_nonneg _)) (by positivity), ?_⟩
    apply Tendsto.const_mul
    apply Tendsto.mul_const
    apply hlim
    intro hz
    have hdeg := congrArg (fun m : FirstBulkSourceMultiIndex => m.toMultiset.card) hz
    simp [coefficientRgSourceTupleMultiIndex, Multiset.toFinsupp_toMultiset] at hdeg
  · simp only [ite_eq_right hn, norm_zero, le_refl, implies_true, true_and, tendsto_const_nhds]

/-- The ordinary zero-jet child uses the same reflected support
coefficient as the uncompensated physical interaction. Adding the
local compensator preserves pointwise convergence and costs its
coefficient norm in the absolute envelope. -/
theorem vacuumPlanar_orderedOrdinaryWindow_limits_of_support
    [LinearOrder FieldOccurrence] {I : Type*} {l : Filter I}
    (w : I → Finset FieldOccurrence → ℂ) (v E : Finset FieldOccurrence → ℂ)
    (hdom : ∀ t S, ‖w t S‖ ≤ ‖E S‖) (hlim : ∀ S, Tendsto (fun t => w t S) l (𝓝 (v S)))
    (p : Fin 2 → ℝ × ℝ) (J : Raw) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let lift (K : Finset FieldOccurrence → ℂ) :=
      coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p) n α x
    (∀ t, ‖lift (w t) + J n α x‖ ≤ ‖lift E‖ + ‖J n α x‖) ∧
    Tendsto (fun t => lift (w t) + J n α x) l (𝓝 (lift v + J n α x)) := by
  intro lift
  let occ := initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)
  let phase := infraredFermiPhase p (fun i => (α i).1) x
  have he (K : Finset FieldOccurrence → ℂ) : lift K =
      if 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero then
        initialEndpoint_orderedSupport K occ * phase else 0 := rfl
  constructor
  · intro t
    apply (norm_add_le _ _).trans
    apply add_le_add_left _ _
    simp only [he]
    split_ifs
    · simp only [norm_mul, initialEndpoint_orderedSupport_norm]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      split_ifs
      · exact hdom t _
      · exact le_rfl
    · exact le_rfl
  · apply Tendsto.add_const
    simp only [he]
    split_ifs
    · unfold initialEndpoint_orderedSupport
      exact ((hlim _).const_mul _).mul_const _
    · exact tendsto_const_nhds

end TiltedIsing.Impl.RG.Packet3

