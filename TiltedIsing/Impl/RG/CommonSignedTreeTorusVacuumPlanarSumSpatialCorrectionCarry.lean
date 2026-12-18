-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionUnary
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterMarkedLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialHistoryMask
import Mathlib.Tactic

/-! # The correction carry on the original restricted outer input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem vacuumPlanarSpatial_zeroJetInput_reindex
    [LinearOrder FieldOccurrence] (K : Finset FieldOccurrence → ℂ)
    (p : Fin 2 → ℝ × ℝ) {n : ℕ} (α : Fin n → JetLeg) (x : Fin n → Pt)
    (σ : Equiv.Perm (Fin n)) :
    let U := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    U n (α ∘ σ) (x ∘ σ) = (Equiv.Perm.sign σ : ℂ) * U n α x := by
  intro U
  have hperm :
      (∀ i, ((α ∘ σ) i).2 = JetMultiIndex.zero) ↔
        (∀ i, (α i).2 = JetMultiIndex.zero) := by
    constructor
    · intro h i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm i)
    · intro h i
      exact h (σ i)
  unfold U coefficientRgZeroJetRaw
  by_cases h : 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero
  · rw [ite_eq_left (show 2 ≤ n ∧ ∀ i, ((α ∘ σ) i).2 = JetMultiIndex.zero from
      ⟨h.1, hperm.mpr h.2⟩), ite_eq_left h]
    let a : Fin n → Fin 4 := fun i => (α i).1
    let occ := initialEndpoint_originalTuple a (fun i => -x i)
    change initialEndpoint_orderedSupport K (occ ∘ σ) *
        infraredFermiPhase p (fun i => a (σ i)) (fun i => x (σ i)) =
      (Equiv.Perm.sign σ : ℂ) * (initialEndpoint_orderedSupport K occ * infraredFermiPhase p a x)
    rw [initialEndpoint_orderedSupport_reindex, infraredFermiPhase_reindex, mul_assoc]
  · have h' : ¬ (2 ≤ n ∧ ∀ i, ((α ∘ σ) i).2 = JetMultiIndex.zero) :=
      fun ht => h ⟨ht.1, hperm.mp ht.2⟩
    rw [ite_eq_right h', ite_eq_right h, mul_zero]

/-- The finite carry of each outer subword is its own restricted ordered
coefficient. The empty subword includes the localized compensator and
every positive subword uses the signed marked coefficient. -/
theorem vacuumPlanarSpatial_correctionCarry_outerInput
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ}
    (ordinary : Finset FieldOccurrence → ℂ)
    (marked : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm marked a c ρ < ⊤)
    (J : JetKernel p) (V : Finset Pt) (e : SourceWord)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let U : SourceWord → Raw := fun w => match w with
      | [] => sourceRGRawAdd
        (coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel ordinary p)) J.value
      | f :: fs => firstStepOrderedSourceEndpoint marked p (f,fs)
    let K := vacuumPlanarSpatialRestrict V U
    jetKernelOneStepAlternating (K e n) α x = K e n α x := by
  intro U K
  apply vacuumPlanarSpatial_correctionCarry_eq
  intro σ
  have hperm : (∀ i, (x ∘ σ) i ∈ V) ↔ (∀ i, x i ∈ V) := by
    constructor
    · intro h i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm i)
    · intro h i
      exact h (σ i)
  unfold K vacuumPlanarSpatialRestrict
  by_cases h : ∀ i, x i ∈ V
  · simp only [ite_eq_left (hperm.mpr h), ite_eq_left h]
    cases e with
    | nil =>
      let U₀ := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel ordinary p)
      change U₀ n (α ∘ σ) (x ∘ σ) + J.value n (α ∘ σ) (x ∘ σ) =
        (Equiv.Perm.sign σ : ℂ) * (U₀ n α x + J.value n α x)
      have h₀ : U₀ n (α ∘ σ) (x ∘ σ) = (Equiv.Perm.sign σ : ℂ) * U₀ n α x :=
        vacuumPlanarSpatial_zeroJetInput_reindex ordinary p α x σ
      rw [h₀, J.antisymmetric, mul_add]
    | cons e es =>
      change firstStepOrderedSourceEndpoint marked p (e,es) n (α ∘ σ) (x ∘ σ) =
        (Equiv.Perm.sign σ : ℂ) * firstStepOrderedSourceEndpoint marked p (e,es) n α x
      rw [vacuumPlanarSpatial_markedEndpoint_eq_zeroJet marked a c ρ hρ hw p (e,es)]
      exact vacuumPlanarSpatial_zeroJetInput_reindex _ p α x σ
  · simp only [ite_eq_right (mt hperm.mp h), ite_eq_right h, mul_zero]

end TiltedIsing.Impl.RG.Packet3

