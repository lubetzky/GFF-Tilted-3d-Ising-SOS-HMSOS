-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionSectorSum
import Mathlib.Tactic

/-! # Absolute relative mass of the full corrected marked kernel -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51

/-- Absolute summation on the entire corrected kernel follows from the
joint rooted sum over degrees, relative coordinates, and recursion roots. -/
theorem orderedField_sectorRows_summable_of_rootMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U : SourceWord → Raw) {m : ℕ} (typ : Fin m → Fin 3)
    (κ : ℝ) {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) :
    let Z := Σ n, CorrectionPositiveWord n m
    let K (i : OrderedFieldRoot) (e : SourceWord) := orderedFieldRoot g U e i
    Summable (fun u : Z × OrderedFieldRoot => correctionSectorRow (K u.2) typ κ ρ s u.1) →
    Summable (correctionSectorRow (orderedField g U) typ κ ρ s) := by
  intro Z K hMass
  let weight (z : Z) :=
    (ρ ^ (z.1+2) * s ^ (((z.1+2 : ℕ) : ℝ)/2 - 2)) * correctionRetainedWordWeight κ s z.2
  let word (z : Z) := List.ofFn (fun j => (selectedPatchFourierCoord (z.2.2 j), typ j))
  let F (z : Z) (i : OrderedFieldRoot) :=
    K i (word z) (z.1+2) (Prod.fst ∘ z.2.1.val) (Prod.snd ∘ z.2.1.val)
  have hw (z : Z) : 0 < weight z := by unfold weight correctionRetainedWordWeight; positivity
  have hMass' : Summable (fun u : Z × OrderedFieldRoot => weight u.1 * ‖F u.1 u.2‖) := by
    refine hMass.congr ?_
    intro u
    exact (mul_assoc _ _ _).symm
  have hM := (summable_prod_of_nonneg (fun u : Z × OrderedFieldRoot =>
    mul_nonneg (hw u.1).le (norm_nonneg (F u.1 u.2)))).mp hMass'
  apply hM.2.of_nonneg_of_le
  · intro z
    unfold correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  · intro z
    have hf : Summable (fun i => ‖F z i‖) :=
      (summable_mul_left_iff (hw z).ne').mp (hM.1 z)
    have he := orderedField_eq_tsum_roots_of_summable g U (word z) (z.1+2)
      (Prod.fst ∘ z.2.1.val) (Prod.snd ∘ z.2.1.val) hf
    unfold correctionSectorRow correctionRelativeSourceMass
    dsimp only
    rw [← mul_assoc, he, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hf) (hw z).le

/-- The carried term and the absolute degree sums of the unary and
branching contractions control the full corrected source input on the
relative word carrier. The scalar sibling factor is handled within
each datum before the sum of roots. -/
theorem physicalNativeUVBulkSource_sectorMass_summable_of_datumSums
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ) (κ : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (typ : Fin m → Fin 3) :
    let s := infraredScale O.shell 0
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    Summable (correctionSectorRow U typ κ ρ (s/2)) →
    (∀ r (d : JetKernelOneStepColorDatum (r+1)),
      Summable (physicalUVCorrectionAllocatedDatumRow O V w κ d typ)) →
    Summable (fun i : JetKernelOneStepCanonicalSelfIndex =>
      physicalUVCorrectionAllocatedDatumMass O V w κ ρ i.datum typ) →
    Summable (fun i : Σ k : ℕ, JetKernelOneStepColorDatum (k+2) =>
      physicalUVCorrectionAllocatedDatumMass O V w κ ρ i.2 typ) →
    Summable (correctionSectorRow (physicalNativeUVBulkSource O U) typ κ ρ (s/2)) := by
  intro s U hCarry hDatum hSelf hBranch
  let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
  let Z := Σ n, CorrectionPositiveWord n m
  let K (i : OrderedFieldRoot) (e : SourceWord) := orderedFieldRoot g U e i
  let row (i : OrderedFieldRoot) := correctionSectorRow (K i) typ κ ρ (s/2)
  have hs : 0 < s/2 := div_pos (div_pos O.shell.dStar.property (by positivity)) (by positivity)
  have h₀ (i : OrderedFieldRoot) (z : Z) : 0 ≤ row i z := by
    unfold row correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  have hUnary (i : JetKernelOneStepCanonicalSelfIndex) :
      Summable (row (.inr (.inl i))) ∧ (∑' z, row (.inr (.inl i)) z) =
        physicalUVCorrectionAllocatedDatumMass O V w κ ρ i.datum typ := by
    have h := correctionSectorRow_summable_eq_datumMass_of_summable O V w κ hρ.le i.datum typ (hDatum 0 i.datum)
    let C (e : SourceWord) : Raw := fun n α x =>
      ((0+1 : ℕ).factorial : ℂ)⁻¹ * allocate e U
        (fun W => sourceRGRawColorContraction g 1 i.datum W n α x)
    have hC : C = K (.inr (.inl i)) := by
      funext e n α x
      change ((0+1 : ℕ).factorial : ℂ)⁻¹ * allocate e U
        (fun W => sourceRGRawColorContraction g 1 i.datum W n α x) = _
      rw [correctionAllocate_one]
      norm_num [K, orderedFieldRoot]
    change Summable (correctionSectorRow C typ κ ρ (s/2)) ∧
      (∑' u, correctionSectorRow C typ κ ρ (s/2) u) = _ at h
    rw [hC] at h
    exact h
  have hBranch' (i : Σ k : ℕ, JetKernelOneStepColorDatum (k+2)) :
      Summable (row (.inr (.inr i))) ∧ (∑' z, row (.inr (.inr i)) z) =
        physicalUVCorrectionAllocatedDatumMass O V w κ ρ i.2 typ := by
    rcases i with ⟨k,d⟩
    exact correctionSectorRow_summable_eq_datumMass_of_summable O V w κ hρ.le d typ (hDatum (k+1) d)
  have hS (i : OrderedFieldRoot) : Summable (row i) := by
    rcases i with u | (i | i)
    · cases u
      exact hCarry
    · exact (hUnary i).1
    · exact (hBranch' i).1
  let total (i : OrderedFieldRoot) := ∑' z, row i z
  have hTotal : Summable total := by
    apply Summable.sum
    · exact Summable.of_finite
    · apply Summable.sum
      · exact hSelf.congr (fun i => (hUnary i).2.symm)
      · exact hBranch.congr (fun i => (hBranch' i).2.symm)
  have hp : Summable (fun u : OrderedFieldRoot × Z => row u.1 u.2) :=
    (summable_prod_of_nonneg (fun u : OrderedFieldRoot × Z => h₀ u.1 u.2)).mpr ⟨hS,hTotal⟩
  exact orderedField_sectorRows_summable_of_rootMass g U typ κ hρ hs
    ((Equiv.prodComm Z OrderedFieldRoot).summable_iff.mpr hp)

end TiltedIsing.Impl.RG.Packet3

