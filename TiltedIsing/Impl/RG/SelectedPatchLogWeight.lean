-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchRecordMean
public import TiltedIsing.Impl.Dimers.EntropyBlocks
import Mathlib.Tactic

/-! # Removing crossings increases the internal logarithmic weight

See the proof of Lemma 5.3 [`lem:entropy-patch`]. Positive normalized weights are at most one, so
removing crossing edges can only increase the log-weight. Translation
invariance identifies the mean weight per fundamental cell.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Weight of all sampled edges at black vertices of the square,
including edges that leave the square (the proof of Lemma 5.3 [`lem:entropy-patch`]). -/
@[expose] noncomputable def selectedPatchFullWeight (L : ℕ)
    (w : LiquidHoneycombWeights) (a : entropySquare L → Fin 3) : ℝ :=
  ∏ v : entropySquare L, if v.val.2 = true then planeOrientationWeight w (a v) else 1

theorem selectedPatchFullWeight_pos (L : ℕ) (w : LiquidHoneycombWeights)
    (a : entropySquare L → Fin 3) : 0 < selectedPatchFullWeight L w a := by
  apply Finset.prod_pos
  intro v _
  split_ifs
  · exact selectedPatchOrientationWeight_pos w _
  · exact zero_lt_one

/-- Crossing edges carry factors in `(0,1]`. Deleting them increases
the actual internal edge product. -/
theorem selectedPatchFullWeight_le_interior (L : ℕ) (w : LiquidHoneycombWeights)
    (T : Dimers.PlaneHoneycombMatching) :
    selectedPatchFullWeight L w (fun v => T.val v.val) ≤
      selectedPatchInteriorWeight L w (entropyInteriorRecord L T) := by
  apply Finset.prod_le_prod₀
  · intro v _
    split_ifs
    · exact (selectedPatchOrientationWeight_pos w _).le
    · exact zero_le_one
  · intro v _
    by_cases hc : v.val.2 = true
    · by_cases hi : T.mate v.val ∈ entropySquare L
      · simp [entropyInteriorRecord, hc, hi]
      · simpa [entropyInteriorRecord, hc, hi] using selectedPatchOrientationWeight_le_one w (T.val v.val)
    · simp [hc]

theorem selectedPatch_logFullWeight_le_logInterior (L : ℕ)
    (w : LiquidHoneycombWeights) (T : Dimers.PlaneHoneycombMatching) :
    Real.log (selectedPatchFullWeight L w (fun v => T.val v.val)) ≤
      Real.log (selectedPatchInteriorWeight L w (entropyInteriorRecord L T)) :=
  Real.log_le_log (selectedPatchFullWeight_pos L w _)
    (selectedPatchFullWeight_le_interior L w T)

/-- Translation invariance gives the same one-site orientation law at
every black vertex, in the frozen coordinate convention. -/
theorem selectedPatch_orientation_law_stationary
    (μ : Measure Dimers.PlaneHoneycombMatching) (hμ : IsTranslationInvariant μ)
    (p : HexCoord) (i : Fin 3) :
    μ.real {T | T.val (blackVertex p) = i} =
      μ.real {T | T.val (blackVertex (0,0)) = i} := by
  have h := hμ (-p) {blackVertex (0,0)} (fun _ => i)
  have he (t : HexCoord) :
      {T : Dimers.PlaneHoneycombMatching |
        ∀ v : ({blackVertex (0,0)} : Finset HexVertex),
          (translatePlaneMatching t T).val v.val = i} =
      {T | T.val (blackVertex (-t)) = i} := by
    ext T
    simp [translatePlaneMatching, translateHex, blackVertex,
      show ((0,0) : HexCoord) = 0 from rfl]
  have he0 : {T : Dimers.PlaneHoneycombMatching |
      ∀ v : ({blackVertex (0,0)} : Finset HexVertex), T.val v.val = i} =
      {T | T.val (blackVertex (0,0)) = i} := by
    ext T
    simp
  rw [he, he0, neg_neg] at h
  exact congrArg ENNReal.toReal h

/-- Realized record weights are positive and have the same internal
log-weight as the sampled matching. -/
theorem selectedPatch_logRecordWeight_sample (L : ℕ) (w : LiquidHoneycombWeights)
    (T : Dimers.PlaneHoneycombMatching) :
    Real.log (selectedPatchRecordWeight L w
      (entropyInteriorRecord L T, entropyBoundaryRecord L T)) =
      Real.log (selectedPatchInteriorWeight L w (entropyInteriorRecord L T)) := by
  rw [selectedPatchRecordWeight_sample]

/-- Logarithm of the sampled black-edge product as a sum over the
fundamental cells, including the crossing edges. -/
theorem selectedPatch_logFullWeight_eq_sum (L : ℕ) (w : LiquidHoneycombWeights)
    (a : entropySquare L → Fin 3) :
    Real.log (selectedPatchFullWeight L w a) =
      ∑ v : entropySquare L, if v.val.2 = true then Real.log (planeOrientationWeight w (a v)) else 0 := by
  rw [selectedPatchFullWeight, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp
  · intro v _
    split_ifs
    · exact (selectedPatchOrientationWeight_pos w _).ne'
    · exact one_ne_zero

/-- The black vertices of the square are in bijection with its cells. -/
@[expose] noncomputable def selectedPatchSquareBlackEquiv (L : ℕ) :
    {v : entropySquare L // v.val.2 = true} ≃ entropyCells L where
  toFun v := ⟨v.val.val.1, (Finset.mem_product.mp v.val.property).1⟩
  invFun p := ⟨⟨blackVertex p.val, Finset.mem_product.mpr ⟨p.property, Finset.mem_univ _⟩⟩,rfl⟩
  left_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl v.property.symm
  right_inv p := rfl

theorem selectedPatchSquare_black_card (L : ℕ) :
    Fintype.card {v : entropySquare L // v.val.2 = true} = L^2 := by
  rw [Fintype.card_congr (selectedPatchSquareBlackEquiv L), Fintype.card_coe]
  simp [entropyCells, Finset.card_product, Int.card_Ico, pow_two]

/-- Stationarity identifies the complete-square mean logarithmic edge
weight exactly with the orientation-density expression in the source. -/
theorem selectedPatch_meanLogFullWeight (L : ℕ) (w : LiquidHoneycombWeights)
    (μ : Measure Dimers.PlaneHoneycombMatching) [IsProbabilityMeasure μ]
    (hμ : IsTranslationInvariant μ) :
    selectedPatchRecordMean μ (matchingRecord (entropySquare L))
      (fun a => Real.log (selectedPatchFullWeight L w a)) =
    (L : ℝ)^2 * ∑ i : Fin 3,
      μ.real {T | T.val (blackVertex (0,0)) = i} * Real.log (planeOrientationWeight w i) := by
  classical
  let d := ∑ i : Fin 3,
    μ.real {T | T.val (blackVertex (0,0)) = i} * Real.log (planeOrientationWeight w i)
  let X := matchingRecord (entropySquare L)
  have hX := measurable_matchingRecord (entropySquare L)
  have he (v : entropySquare L) :
      selectedPatchRecordMean μ X (fun a => if v.val.2 = true then
        Real.log (planeOrientationWeight w (a v)) else 0) =
      if v.val.2 = true then d else 0 := by
    by_cases hc : v.val.2 = true
    · simp only [hc, if_true]
      have hcomp := selectedPatchRecordMean_comp μ X hX (fun a => a v)
        (fun i => Real.log (planeOrientationWeight w i))
      dsimp only [Function.comp_def] at hcomp
      rw [← hcomp]
      have hv : v.val = blackVertex v.val.1 := Prod.ext rfl hc
      unfold selectedPatchRecordMean
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      change μ.real ((fun T => T.val v.val) ⁻¹' {i}) =
        μ.real {T | T.val (blackVertex (0,0)) = i}
      have hset : ((fun T : Dimers.PlaneHoneycombMatching => T.val v.val) ⁻¹' {i}) =
          {T | T.val (blackVertex v.val.1) = i} := by rw [hv]; rfl
      rw [hset]
      exact selectedPatch_orientation_law_stationary μ hμ _ i
    · simp [hc, selectedPatchRecordMean]
  have hf : (fun a => Real.log (selectedPatchFullWeight L w a)) =
      fun a => ∑ v : entropySquare L, if v.val.2 = true then
        Real.log (planeOrientationWeight w (a v)) else 0 :=
    funext (selectedPatch_logFullWeight_eq_sum L w)
  rw [hf, selectedPatchRecordMean_sum]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun v _ => he v)
  dsimp only [X] at hsum
  rw [hsum]
  rw [← Finset.sum_filter]
  have hcard : (Finset.univ.filter (fun v : entropySquare L => v.val.2 = true)).card = L^2 := by
    rw [← Fintype.card_subtype]
    exact selectedPatchSquare_black_card L
  rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow]

/-- The source lower bound on the mean log weight of the interior
matching, with no Gibbs law or extra integrability premise. -/
theorem selectedPatch_meanLogRecordWeight_ge (L : ℕ) (w : LiquidHoneycombWeights)
    (μ : Measure Dimers.PlaneHoneycombMatching) [IsProbabilityMeasure μ]
    (hμ : IsTranslationInvariant μ) :
    (L : ℝ)^2 * (∑ i : Fin 3,
      μ.real {T | T.val (blackVertex (0,0)) = i} * Real.log (planeOrientationWeight w i)) ≤
    ∑ z, entropyJointLaw μ L z * Real.log (selectedPatchRecordWeight L w z) := by
  rw [← selectedPatch_meanLogFullWeight L w μ hμ]
  change selectedPatchRecordMean μ (matchingRecord (entropySquare L))
    (fun a => Real.log (selectedPatchFullWeight L w a)) ≤
    selectedPatchRecordMean μ
      (fun T => (entropyInteriorRecord L T, entropyBoundaryRecord L T))
      (fun z => Real.log (selectedPatchRecordWeight L w z))
  apply selectedPatchRecordMean_mono μ _ _ (measurable_matchingRecord (entropySquare L))
    ((measurable_entropyInteriorRecord L).prodMk (measurable_entropyBoundaryRecord L))
  intro T
  rw [selectedPatch_logRecordWeight_sample]
  exact selectedPatch_logFullWeight_le_logInterior L w T

end TiltedIsing.Impl.RG
