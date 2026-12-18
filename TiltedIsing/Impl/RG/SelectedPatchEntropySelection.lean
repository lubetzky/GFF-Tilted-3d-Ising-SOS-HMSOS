-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchPartitionLink
public import TiltedIsing.Impl.RG.SelectedPatchLogWeight
public import TiltedIsing.Impl.Dimers.EntropyNodes
public import TiltedIsing.External.FreeLiquidEntropyPressure
import Mathlib.Tactic

/-! # Select an actual boundary-deleted dimer patch

See the proof of Lemma 5.3 [`lem:entropy-patch`]. This conditional consumer takes precisely the
entropy–pressure input, rather than assuming any patch gain. Its constant
precedes the weights, the probability law, and the square size.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Every sampled boundary admits at least its sampled internal
matching, with strictly positive record partition weight. -/
theorem selectedPatchRecordPartition_pos (L : ℕ) (w : LiquidHoneycombWeights)
    (T : Dimers.PlaneHoneycombMatching) :
    0 < selectedPatchRecordPartition L w (entropyBoundaryRecord L T) := by
  have h : selectedPatchRecordWeight L w (entropyInteriorRecord L T, entropyBoundaryRecord L T) ≤
      selectedPatchRecordPartition L w (entropyBoundaryRecord L T) :=
    Finset.single_le_sum (fun a _ => selectedPatchRecordWeight_nonneg L w (a,_))
      (Finset.mem_univ (entropyInteriorRecord L T))
  rw [selectedPatchRecordWeight_sample] at h
  exact (selectedPatchInteriorWeight_pos L w _).trans_le h

/-- Node `lem:entropy-patch#selected-partition-function`, the proof of Lemma 5.3 [`lem:entropy-patch`],
conditional exactly on the entropy–pressure input. The
selected boundary has positive probability, the partition function is
that of the actual selected region, and its determinant has the same
magnitude. The constant is absolute and independent of the weights. -/
theorem entropyPatchSelectedPartition_of_entropyPressureInput
    (hinput : FreeLiquidEntropyPressureInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : LiquidHoneycombWeights)
      (μ : Measure Dimers.PlaneHoneycombMatching) [IsProbabilityMeasure μ],
      IsFreeTorusLocalLimit w μ → IsTranslationInvariant μ → ∀ L : ℕ,
      ∃ T : Dimers.PlaneHoneycombMatching,
        0 < μ.real {U | entropyBoundaryRecord L U = entropyBoundaryRecord L T} ∧
        let Z := entropyRegionPartition (entropyInteriorEnumeration L T) (entropyInteriorKernel L T w)
        freeDimerPressure w * (L : ℝ)^2 - C * L ≤ Real.log Z ∧
        ‖(bipartiteSourceKernel (entropyInteriorEnumeration L T).graph
          (fun e => (entropyInteriorKernel L T w e : ℂ)) 0).det‖ = Z ∧
        ∀ δ : ℝ, 0 < δ → C / δ ≤ L →
          Real.exp ((freeDimerPressure w - δ) * (L : ℝ)^2) ≤ Z := by
  obtain ⟨C,hC,hentropy⟩ := entropyPatch_boundary_conditioned_entropy
  refine ⟨C,hC,?_⟩
  intro w μ _ hlim hμ L
  obtain ⟨T,hT,hbound⟩ := selectedPatch_record_boundary_selection L w μ
  have hweight := selectedPatch_meanLogRecordWeight_ge L w μ hμ
  have hcond := ((hentropy L).2.2.2 μ hμ).2
  have hpressure := hinput w μ inferInstance hlim hμ
  let Z := entropyRegionPartition (entropyInteriorEnumeration L T) (entropyInteriorKernel L T w)
  have hpart := selectedPatchRecordPartition_le_regionPartition L w T
  have hpos := selectedPatchRecordPartition_pos L w T
  have hZpos : 0 < Z := hpos.trans_le hpart
  have hlog : Real.log (selectedPatchRecordPartition L w (entropyBoundaryRecord L T)) ≤ Real.log Z :=
    Real.log_le_log hpos hpart
  have hlower : freeDimerPressure w * (L : ℝ)^2 - C * L ≤ Real.log Z := by
    rw [hpressure]
    nlinarith
  refine ⟨T,hT,hlower,(entropyPatch_determinant_phase L T w).2,?_⟩
  intro δ hδ hL
  have hCL : C ≤ δ * L := by
    have h := (div_le_iff₀ hδ).mp hL
    nlinarith
  have hCLL := mul_le_mul_of_nonneg_right hCL (Nat.cast_nonneg L)
  calc
    Real.exp ((freeDimerPressure w - δ) * (L : ℝ)^2) ≤ Real.exp (Real.log Z) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = Z := Real.exp_log hZpos

end TiltedIsing.Impl.RG

/-!
## EntropyPatchSelectedPartition_of_entropyPressureInput

Lean statement, verbatim:

```lean
theorem entropyPatchSelectedPartition_of_entropyPressureInput
    (hinput : FreeLiquidEntropyPressureInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : LiquidHoneycombWeights)
      (μ : Measure Dimers.PlaneHoneycombMatching) [IsProbabilityMeasure μ],
      IsFreeTorusLocalLimit w μ → IsTranslationInvariant μ → ∀ L : ℕ,
      ∃ T : Dimers.PlaneHoneycombMatching,
        0 < μ.real {U | entropyBoundaryRecord L U = entropyBoundaryRecord L T} ∧
        let Z := entropyRegionPartition (entropyInteriorEnumeration L T) (entropyInteriorKernel L T w)
        freeDimerPressure w * (L : ℝ)^2 - C * L ≤ Real.log Z ∧
        ‖(bipartiteSourceKernel (entropyInteriorEnumeration L T).graph
          (fun e => (entropyInteriorKernel L T w e : ℂ)) 0).det‖ = Z ∧
        ∀ δ : ℝ, 0 < δ → C / δ ≤ L →
          Real.exp ((freeDimerPressure w - δ) * (L : ℝ)^2) ≤ Z
```

* Source weights (§5.1 [`sec:fat-determinant`]): `w : LiquidHoneycombWeights` carries positive weights, strict triangle inequalities and maximum one.
* Source law: `μ`, its probability instance, `IsFreeTorusLocalLimit w μ` and `IsTranslationInvariant μ`; the proof works without a conditional Gibbs assumption.
* Premise: `hinput : FreeLiquidEntropyPressureInput` is exactly the entropy–pressure input, consumed only by `hinput w μ inferInstance hlim hμ`.
* Absolute constant: `∃ C, 0 < C` precedes `w`, `μ` and `L`.
* Averaging and selection (the proof of Lemma 5.3 [`lem:entropy-patch`]): the proof uses the actual finite joint record law and Gibbs' variational inequality; zero-mass boundary values and incompatible fillings are retained and dealt with explicitly.
* Positive probability (the proof of Lemma 5.3 [`lem:entropy-patch`]): the first conjunct is the real measure of the actual crossing-record cylinder, strictly positive.
* Actual filling partition function: `Z` is `entropyRegionPartition` for `entropyInteriorEnumeration L T` with frozen `planeEdgeWeight` through `entropyInteriorKernel`.
* Pressure bound (the proof of Lemma 5.3 [`lem:entropy-patch`]): `freeDimerPressure w * (L : ℝ)^2 - C * L ≤ Real.log Z`.
* Kasteleyn phase (the proof of Lemma 5.3 [`lem:entropy-patch`]): determinant norm equals `Z` via the unconditional `entropyPatch_determinant_phase`.
* Threshold (the proof of Lemma 5.3 [`lem:entropy-patch`]): for every positive `δ`, `C / δ ≤ L` implies the printed exponential lower bound.
* No extra patch-gain or coverage premise is assumed. The fixed-boundary injection into actual finite perfect matchings proves the record partition sum is no greater than the actual partition function; equality is unnecessary for the source inequality.
-/
