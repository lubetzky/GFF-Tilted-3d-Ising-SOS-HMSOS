-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.V2.Defs.LocalFieldBorel
public import TiltedIsing.Frozen.V2.Defs.LocalFieldCoord
public import Mathlib.MeasureTheory.Measure.Tight
public import TiltedIsing.Impl.V2.LocalFieldTightBall
import Mathlib.MeasureTheory.Measure.Prokhorov

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TiltedIsing.V2

/-- Uniform expected weighted energy bounds for each window give tight local field laws. -/
theorem isTightMeasureSet_localField {s : ℝ} {χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : ℝ} (hr : 0 < r) (S : Set (ProbabilityMeasure (LocalField s χ)))
    (hE : ∀ j : ℕ, ∃ C : ℝ, ∀ P ∈ S,
      ∫⁻ z, ∑' i, ENNReal.ofReal ((z.coord j i / modeWeight r i.1) ^ 2)
        ∂(P : Measure (LocalField s χ)) ≤ ENNReal.ofReal C) :
    IsTightMeasureSet
      {((P : ProbabilityMeasure (LocalField s χ)) : Measure (LocalField s χ)) | P ∈ S} := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  choose C hC using hE
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  let R (j : ℕ) := max 1 (C j) / (δ j : ℝ)
  let B (j : ℕ) := {x : lp (fun _ : (ℤ × ℤ) × Bool => ℝ) 2 |
    ∑' i, ENNReal.ofReal ((x i / modeWeight r i.1) ^ 2) ≤ ENNReal.ofReal (R j)}
  let E (j : ℕ) (z : LocalField s χ) :=
    ∑' i, ENNReal.ofReal ((z.coord j i / modeWeight r i.1) ^ 2)
  have hEmeas (j : ℕ) : Measurable (E j) := by
    apply Measurable.tsum
    intro i
    have hcoord : Continuous (fun z : LocalField s χ => z.coord j i) :=
      (lp.evalCLM ℝ (fun _ : (ℤ × ℤ) × Bool => ℝ) 2 i).continuous.comp
        ((continuous_apply j).comp continuous_subtype_val)
    exact (ENNReal.continuous_ofReal.comp ((hcoord.div_const _).pow 2)).measurable
  let K : Set (LocalField s χ) := Subtype.val ⁻¹' Set.univ.pi B
  have hK : IsCompact K := by
    exact IsClosed.isClosedEmbedding_subtypeVal isClosed_closure |>.isCompact_preimage
      (isCompact_univ_pi fun j => isCompact_weightedBall hr (R j))
  refine ⟨K, hK, ?_⟩
  rintro μ ⟨P, hP, rfl⟩
  have hcompl : Kᶜ = ⋃ j : ℕ, {z | ENNReal.ofReal (R j) < E j z} := by
    ext z
    have hmem : z ∈ K ↔ ∀ j, E j z ≤ ENNReal.ofReal (R j) := by
      change (Subtype.val z : WindowArrays) ∈ Set.univ.pi B ↔ _
      exact Set.mem_univ_pi
    rw [Set.mem_compl_iff, hmem]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_forall, not_le]
  rw [hcompl]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun j => ?_).trans hsum.le)
  have hδreal : 0 < (δ j : ℝ) := by exact_mod_cast hδ j
  have hR : 0 < R j := div_pos (zero_lt_one.trans_le (le_max_left _ _)) hδreal
  have hthreshold : ENNReal.ofReal (R j) ≠ 0 := (ENNReal.ofReal_pos.mpr hR).ne'
  calc
    (P : Measure (LocalField s χ)) {z | ENNReal.ofReal (R j) < E j z} ≤
        (P : Measure (LocalField s χ)) {z | ENNReal.ofReal (R j) ≤ E j z} :=
      measure_mono fun z hz => by
        change ENNReal.ofReal (R j) ≤ E j z
        exact le_of_lt (show ENNReal.ofReal (R j) < E j z from hz)
    _ ≤ (∫⁻ z, E j z ∂(P : Measure (LocalField s χ))) / ENNReal.ofReal (R j) :=
      meas_ge_le_lintegral_div (hEmeas j).aemeasurable hthreshold ENNReal.ofReal_ne_top
    _ ≤ (δ j : ℝ≥0∞) := by
      apply (ENNReal.div_le_iff hthreshold ENNReal.ofReal_ne_top).2
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hδreal.le,
        mul_comm (δ j : ℝ), show R j * (δ j : ℝ) = max 1 (C j) from
          div_mul_cancel₀ _ hδreal.ne']
      exact (hC j P hP).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

example {s : ℝ} {χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : ℝ} (hr : 0 < r) (S : Set (ProbabilityMeasure (LocalField s χ)))
    (hE : ∀ j : ℕ, ∃ C : ℝ, ∀ P ∈ S,
      ∫⁻ z, ∑' i, ENNReal.ofReal ((z.coord j i / modeWeight r i.1) ^ 2)
        ∂(P : Measure (LocalField s χ)) ≤ ENNReal.ofReal C) : IsCompact (closure S) := by
  let : T2Space (LocalField s χ) := inferInstanceAs (T2Space (Subtype _))
  exact isCompact_closure_of_isTightMeasureSet (isTightMeasureSet_localField hr S hE)

end TiltedIsing.V2
