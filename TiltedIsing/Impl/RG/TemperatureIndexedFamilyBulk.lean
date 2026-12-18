-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TemperatureIndexedFamily
import Mathlib.Tactic

/-! # The bulk diagonal of a temperature-indexed admissible family

Definition 4.3 [`def:rg-admissible`]. For a `TemperatureIndexedFamily`, the planar (bulk) data at
temperature `β` are those of the slice `F.slice β`, and the constants `c₀`, `C₀` are the family's
uniform ones. `TemperatureIndexedFamily.bulkDiagonal` packages these as one `RGAdmissible`
with no admitted torus. It is used only for the bulk rate estimates, whose constants then do not
depend on the slice: every planar envelope of a slice at its own temperature is dominated by the
corresponding envelope of the bulk diagonal (`F.c₀ ≤ (F.slice β).c₀`,
`(F.slice β).C₀ ≤ F.C₀ ≤ max F.C₀ 1`), and the fat data agree.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter Topology

namespace TemperatureIndexedFamily

variable {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)

theorem mem_slice_parameterRange {β : ℝ} {ξ : Ξ} (hξ : ξ ∈ F.parameterRange) :
    ξ ∈ (F.slice β).parameterRange := by
  rw [F.parameterRange_eq β]; exact hξ

theorem mem_parameterRange_of_slice {β : ℝ} {ξ : Ξ} (hξ : ξ ∈ (F.slice β).parameterRange) :
    ξ ∈ F.parameterRange := by
  rw [← F.parameterRange_eq β]; exact hξ

/-- The bulk diagonal: at temperature `β` the planar data of `F.slice β`, with the family's
uniform constants and no admitted torus. -/
noncomputable def bulkDiagonal : RGAdmissible Ξ where
  parameterRange := F.parameterRange
  parameterRange_compact := by
    rw [← F.parameterRange_eq 0]; exact (F.slice 0).parameterRange_compact
  betaRange := {β | β ∈ (F.slice β).betaRange}
  beta_positive β hβ := (F.slice β).beta_positive β hβ
  tori := ∅
  shapeConstant := 1
  shapeConstant_pos := one_pos
  bounded_shape T hT := by simp at hT
  diagonalTori := ∅
  contains_diagonal nΘ h := by simp at h
  planarCoefficient β := (F.slice β).planarCoefficient β
  torusCoefficient _ _ _ hT _ := (by simp at hT : False).elim
  planar_translation_invariant β hβ ξ hξ P Q h :=
    (F.slice β).planar_translation_invariant β hβ ξ (F.mem_slice_parameterRange hξ) P Q h
  torus_translation_invariant _ _ _ _ _ hT := by simp at hT
  torusWeight_positive _ _ _ _ _ hT := by simp at hT
  c₀ := F.c₀
  C₀ := max F.C₀ 1
  c₀_pos := F.c₀_pos
  C₀_pos := lt_of_lt_of_le one_pos (le_max_right _ _)
  epsilon β := (F.slice β).epsilon β
  epsilon_pos β hβ := (F.slice β).epsilon_pos β hβ
  epsilon_tendsto_zero := F.epsilon_tendsto_zero
  fatRadius β := (F.slice β).fatRadius β
  fatRadius_pos β hβ := (F.slice β).fatRadius_pos β hβ
  fatRadius_tendsto_top := F.fatRadius_tendsto_top
  fatSize β := (F.slice β).fatSize β
  fatSize_lower β hβ := by
    refine le_trans ?_ ((F.slice β).fatSize_lower β hβ)
    exact mul_le_mul_of_nonneg_right (F.c₀_bound β hβ) (Real.sqrt_nonneg β)
  planarThin β := (F.slice β).planarThin β
  planarFat β := (F.slice β).planarFat β
  planar_classified β hβ ξ hξ P :=
    (F.slice β).planar_classified β hβ ξ (F.mem_slice_parameterRange hξ) P
  torusThin _ _ _ _ _ := False
  torusFat _ _ _ _ _ := False
  torus_classified _ _ _ _ _ hT := by simp at hT
  planarThinEnvelope β := (F.slice β).planarThinEnvelope β
  planarFatEnvelope β := (F.slice β).planarFatEnvelope β
  torusThinEnvelope _ _ _ _ _ := 0
  torusFatEnvelope _ _ _ _ _ := 0
  planar_fat_envelope_support β hβ ξ hξ P h :=
    (F.slice β).planar_fat_envelope_support β hβ ξ (F.mem_slice_parameterRange hξ) P h
  torus_fat_envelope_support _ _ _ _ _ hT := by simp at hT
  planar_envelopes_nonneg β hβ ξ hξ P :=
    (F.slice β).planar_envelopes_nonneg β hβ ξ (F.mem_slice_parameterRange hξ) P
  planar_coefficient_envelope β hβ ξ hξ P :=
    (F.slice β).planar_coefficient_envelope β hβ ξ (F.mem_slice_parameterRange hξ) P
  planar_thin_envelope β hβ ξ hξ P := by
    refine ((F.slice β).planar_thin_envelope β hβ ξ (F.mem_slice_parameterRange hξ) P).trans ?_
    apply Real.exp_le_exp.mpr
    have hb : 0 ≤ Real.rpow β (2 / 5) * (rgPlanarPatternSize P : ℝ) :=
      mul_nonneg (Real.rpow_nonneg ((F.slice β).beta_positive β hβ).le _) (Nat.cast_nonneg _)
    have hc := F.c₀_bound β hβ
    nlinarith
  planar_fat_envelope β hβ ξ hξ P :=
    (F.slice β).planar_fat_envelope β hβ ξ (F.mem_slice_parameterRange hξ) P
  planar_thin_root_count β hβ ξ hξ root m := by
    refine ((F.slice β).planar_thin_root_count β hβ ξ (F.mem_slice_parameterRange hξ) root m).trans ?_
    exact pow_le_pow_left₀ (F.slice β).C₀_pos.le
      ((F.C₀_bound β hβ).trans (le_max_left _ _)) m
  planar_fat_size β hβ ξ hξ P h :=
    (F.slice β).planar_fat_size β hβ ξ (F.mem_slice_parameterRange hξ) P h
  planar_fat_shape β hβ ξ hξ P h :=
    (F.slice β).planar_fat_shape β hβ ξ (F.mem_slice_parameterRange hξ) P h
  planar_fat_root_count β hβ ξ hξ root m :=
    (F.slice β).planar_fat_root_count β hβ ξ (F.mem_slice_parameterRange hξ) root m
  torus_envelopes_nonneg _ _ _ _ _ hT := by simp at hT
  torus_coefficient_envelope _ _ _ _ _ hT := by simp at hT
  torus_thin_envelope _ _ _ _ _ hT := by simp at hT
  torus_fat_envelope _ _ _ _ _ hT := by simp at hT
  torus_thin_root_count _ _ _ _ _ hT := by simp at hT
  torus_fat_size _ _ _ _ _ hT := by simp at hT
  torus_fat_shape _ _ _ _ _ hT := by simp at hT
  torus_fat_root_count _ _ _ _ _ hT := by simp at hT
  cstar := 1
  cstar_pos := one_pos
  planarLift _ hT _ _ := (by simp at hT : False).elim
  planarLift_projects _ hT := by simp at hT
  planarLift_size _ hT := by simp at hT
  common_bulk_coefficients _ _ _ _ _ hT := by simp at hT

theorem bulkDiagonal_mem_betaRange {β : ℝ} (hβ : β ∈ (F.slice β).betaRange) :
    β ∈ F.bulkDiagonal.betaRange := hβ

theorem bulkDiagonal_c₀ : F.bulkDiagonal.c₀ = F.c₀ := rfl

end TemperatureIndexedFamily

end TiltedIsing.Impl.RG
