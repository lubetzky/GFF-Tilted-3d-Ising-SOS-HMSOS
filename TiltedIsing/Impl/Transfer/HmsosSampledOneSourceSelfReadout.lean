-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredCarry
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! # Single-child local readout on the one-source coefficient space -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Extend uniformly bounded signed columns to the weighted source
space, keeping the series action on every input. -/
theorem sourceRGRawSourceSpace_exists_operator_of_columns
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (column : SourceRGRawSourceIndex → Y) {B : ℝ} (hB : 0 ≤ B)
    (hcol : ∀ i, ‖column i‖ ≤ B) :
    ∃ L : SourceRGRawSourceSpace →L[ℂ] Y, ‖L‖ ≤ B ∧
      ∀ v, HasSum (fun i => v i • column i) (L v) := by
  let row (v : SourceRGRawSourceSpace) (i : SourceRGRawSourceIndex) := v i • column i
  have hnormSum (v : SourceRGRawSourceSpace) : Summable fun i => ‖v i‖ := by
    simpa using v.2.summable
  have hdom (v : SourceRGRawSourceSpace) (i : SourceRGRawSourceIndex) :
      ‖row v i‖ ≤ B * ‖v i‖ := by
    change ‖v i • column i‖ ≤ B * ‖v i‖
    rw [norm_smul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hcol i) (norm_nonneg _)
  have habs v : Summable fun i => ‖row v i‖ :=
    ((hnormSum v).mul_left B).of_nonneg_of_le (fun _ => norm_nonneg _) (hdom v)
  have hs v : Summable (row v) := (habs v).of_norm
  let L : SourceRGRawSourceSpace →ₗ[ℂ] Y :=
    { toFun := fun v => ∑' i, row v i
      map_add' := by
        intro v w
        change (∑' i, row (v + w) i) = (∑' i, row v i) + ∑' i, row w i
        rw [← (hs v).tsum_add (hs w)]
        apply tsum_congr
        intro i
        simp only [row, lp.coeFn_add, Pi.add_apply, add_smul]
      map_smul' := by
        intro c v
        change (∑' i, row (c • v) i) = c • ∑' i, row v i
        rw [← (hs v).tsum_const_smul c]
        apply tsum_congr
        intro i
        simp only [row, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul] }
  have hL v : ‖L v‖ ≤ B * ‖v‖ := by
    change ‖∑' i, row v i‖ ≤ B * ‖v‖
    refine (norm_tsum_le_tsum_norm (habs v)).trans ?_
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    rw [← tsum_mul_left]
    exact (habs v).tsum_le_tsum (hdom v) ((hnormSum v).mul_left B)
  exact ⟨L.mkContinuous B hL, L.mkContinuous_norm_le hB hL, fun v => (hs v).hasSum⟩

/-- The raw reconstruction of a unit weighted coordinate of the
outgoing source chart. A coordinate with zero weight contributes
zero. Those are precisely the omitted contacts when the parameters
are positive. -/
@[expose] noncomputable def sourceRGRawWeightedCoordinateKernel (κ ρ s : ℝ)
    (i : SourceRGRawSourceIndex) : SourceRGRawKernel :=
  sourceRGRawSector fun α x =>
    if α = i.2.1 ∧ x = i.2.2 then
      (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ)⁻¹ else 0

/-- Positive single-child contraction of one weighted input coordinate
with the actual shell pairing (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] noncomputable def sourceRGRawSelfColumn {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (κ ρ s : ℝ) (i : SourceRGRawSourceIndex) :
    SourceRGRawKernel :=
  fun n α x => ∑' z : JetKernelOneStepCanonicalSelfIndex,
    sourceRGRawColorContraction g 1 z.datum
      (fun _ => sourceRGRawWeightedCoordinateKernel κ ρ s i) n α x

/-- A quadratic input coordinate contributes only to the extracted
scalar under a positive single-child contraction (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawSelfColumn_eq_zero_of_quadratic {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (κ ρ s : ℝ)
    (i : SourceRGRawSourceIndex) (hi : i.1 = 0)
    (n : ℕ) (hn : 0 < n) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGRawSelfColumn g κ ρ s i n α x = 0 := by
  have hquad (m : ℕ) (hm : m ≠ 2) (α' : Fin m → JetLeg) (x' : Fin m → ℤ × ℤ) :
      sourceRGRawWeightedCoordinateKernel κ ρ s i m α' x' = 0 := by
    unfold sourceRGRawWeightedCoordinateKernel sourceRGRawSector
    exact dite_eq_right (by simpa only [hi, mul_zero, zero_add] using hm)
  simp only [sourceRGRawSelfColumn,
    sourceRGRawColorContraction_self_eq_zero_of_quadratic g _ _ hquad hn, tsum_zero]

/-- Column of the local readout obtained by applying the inverse field
normalization to the signed single-child contraction
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] noncomputable def sourceRGRawSelfLocalColumn {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (ζ : ℂ) (κ ρ s : ℝ) (i : SourceRGRawSourceIndex) :
    Fin 2 → Fin 2 → ℂ :=
  ζ⁻¹ • sourceRGRawBilinearReadout (sourceRGRawSelfColumn g κ ρ s i)

/-- A physical single-child readout column of quadratic degree is
identically zero (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawSelfLocalColumn_eq_zero_of_quadratic {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (ζ : ℂ) (κ ρ s : ℝ)
    (i : SourceRGRawSourceIndex) (hi : i.1 = 0) :
    sourceRGRawSelfLocalColumn g ζ κ ρ s i = 0 := by
  funext w w'
  simp only [sourceRGRawSelfLocalColumn, Pi.smul_apply, Pi.zero_apply, sourceRGRawBilinearReadout,
    sourceRGRawSelfColumn_eq_zero_of_quadratic g κ ρ s i hi 2 (by norm_num : 0 < 2), tsum_zero,
    smul_zero]

/-- A uniform mass bound for the exact signed readout columns produces
the bounded single-child map used in the one-source recursion. Its local
readout vanishes on every quadratic free state. The series identity
records the map on the whole remainder space (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawSelfLocalOperator_of_columnBound {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (ζ : ℂ) (κ ρ s : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hcol : ∀ i, ‖sourceRGRawSelfLocalColumn g ζ κ ρ s i‖ ≤ C) :
    ∃ L : SourceRGRawSourceSpace →L[ℂ] (Fin 2 → Fin 2 → ℂ),
      ‖L‖ ≤ C ∧ (∀ v, HasSum (fun i => v i • sourceRGRawSelfLocalColumn g ζ κ ρ s i) (L v)) ∧
      ∀ v, (∀ i, i.1 ≠ 0 → v i = 0) → L v = 0 := by
  obtain ⟨L, hL, hsum⟩ := sourceRGRawSourceSpace_exists_operator_of_columns _ hC hcol
  refine ⟨L, hL, hsum, fun v hv => ?_⟩
  rw [← (hsum v).tsum_eq]
  have hz (i : SourceRGRawSourceIndex) : v i • sourceRGRawSelfLocalColumn g ζ κ ρ s i = 0 := by
    by_cases hi : i.1 = 0
    · rw [sourceRGRawSelfLocalColumn_eq_zero_of_quadratic g ζ κ ρ s i hi, smul_zero]
    · rw [hv i hi, zero_smul]
  simp only [hz, tsum_zero]

/-- The outgoing reweighted coordinate of the normalized single-child
remainder column. The outgoing scale is one half the incoming scale
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] noncomputable def sourceRGRawSelfRemainderColumn {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (ζ : ℂ) (κ ρ s : ℝ)
    (i k : SourceRGRawSourceIndex) : ℂ :=
  (sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) k : ℂ) *
    sourceRGRawNormalize ζ (sourceRGRawSelfColumn g κ ρ s i) (2 * k.1 + 2) k.2.1 k.2.2

/-- A uniform absolute mass bound for the exact signed single-child
remainder columns produces the outgoing operator. Its application
to every quadratic free state is zero (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawSelfRemainderOperator_of_columnBound {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (ζ : ℂ) (κ ρ s : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ i, Summable (fun k => ‖sourceRGRawSelfRemainderColumn g ζ κ ρ s i k‖))
    (hcol : ∀ i, (∑' k, ‖sourceRGRawSelfRemainderColumn g ζ κ ρ s i k‖) ≤ B) :
    ∃ L : SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace,
      ‖L‖ ≤ B ∧
      (∀ v k, HasSum (fun i => v i * sourceRGRawSelfRemainderColumn g ζ κ ρ s i k) (L v k)) ∧
      ∀ v, (∀ i, i.1 ≠ 0 → v i = 0) → L v = 0 := by
  letI fact_one_le : Fact (1 ≤ (1 : ENNReal)) := ⟨le_rfl⟩
  let column (i : SourceRGRawSourceIndex) : SourceRGRawSourceSpace :=
    ⟨sourceRGRawSelfRemainderColumn g ζ κ ρ s i, memℓp_gen (by
      simpa only [ENNReal.toReal_one, Real.rpow_one] using hs i)⟩
  have hcolumn (i : SourceRGRawSourceIndex) : ‖column i‖ ≤ B := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
    simpa only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, column] using hcol i
  obtain ⟨L, hL, hsum⟩ := sourceRGRawSourceSpace_exists_operator_of_columns column hB hcolumn
  refine ⟨L, hL, ?_, ?_⟩
  · intro v k
    let eval : SourceRGRawSourceSpace →L[ℂ] ℂ :=
      (lp.evalCLM ℂ (fun _ : SourceRGRawSourceIndex => ℂ) 1 k)
    exact eval.hasSum (hsum v)
  · intro v hv
    rw [← (hsum v).tsum_eq]
    have hz (i : SourceRGRawSourceIndex) : v i • column i = 0 := by
      by_cases hi : i.1 = 0
      · have he : column i = 0 := by
          apply Subtype.ext
          funext k
          change sourceRGRawSelfRemainderColumn g ζ κ ρ s i k = 0
          simp only [sourceRGRawSelfRemainderColumn, sourceRGRawNormalize,
            sourceRGRawSelfColumn_eq_zero_of_quadratic g κ ρ s i hi (2 * k.1 + 2) (by omega), mul_zero]
        rw [he, smul_zero]
      · rw [hv i hi, zero_smul]
    simp only [hz, tsum_zero]

end TiltedIsing.Impl.RG
