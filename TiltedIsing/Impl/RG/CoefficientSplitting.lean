-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAdmissible
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Tactic

/-!
# Thin and fat coefficient splitting

The truncation and its inherited support/count bounds are the coefficient argument in
the proof of Proposition 4.6 [`prop:fermion-input`]. The fat envelope is supported on the fat-pattern family,
which is recorded by the corresponding fields of `RGAdmissible` (Definition 4.3 [`def:rg-admissible`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Absolute truncation threshold at pattern size `m` (the proof of Proposition 4.6 [`prop:fermion-input`]). -/
noncomputable def rgSplitCutoff {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-D.c₀ * Real.rpow β (2 / 5) * (m : ℝ))

/-- Signed truncation of a coefficient at a nonnegative cutoff (the proof of Proposition 4.6 [`prop:fermion-input`]). -/
noncomputable def rgSplitThinCoefficient (c cutoff : ℝ) : ℝ :=
  if c < 0 then -min |c| cutoff else min |c| cutoff

/-- The residual coefficient after thin truncation (the proof of Proposition 4.6 [`prop:fermion-input`]). -/
noncomputable def rgSplitFatCoefficient (c cutoff : ℝ) : ℝ :=
  c - rgSplitThinCoefficient c cutoff

private theorem rgSplitThinCoefficient_abs (c cutoff : ℝ) (hcutoff : 0 ≤ cutoff) :
    |rgSplitThinCoefficient c cutoff| = min |c| cutoff := by
  by_cases hc : c < 0 <;> simp [rgSplitThinCoefficient, hc, hcutoff]

private theorem rgSplitFatCoefficient_abs (c cutoff : ℝ) (hcutoff : 0 ≤ cutoff) :
    |rgSplitFatCoefficient c cutoff| = max (|c| - cutoff) 0 := by
  let r := |c|
  let m := min r cutoff
  have hmle : m ≤ r := min_le_left _ _
  have hmcut : m ≤ cutoff := min_le_right _ _
  have hres : |c - rgSplitThinCoefficient c cutoff| = r - m := by
    by_cases hc : c < 0
    · have hcr : c = -r := by simp [r, abs_of_neg hc]
      have hform : c - rgSplitThinCoefficient c cutoff = -(r - m) := by
        simp only [rgSplitThinCoefficient, if_pos hc]
        rw [hcr]
        rw [show |(-r : ℝ)| = r by
          rw [abs_neg, abs_of_nonneg (show 0 ≤ r by exact abs_nonneg c)]]
        dsimp [m]
        ring
      rw [hform, abs_neg, abs_of_nonneg (sub_nonneg.mpr hmle)]
    · have hc0 : 0 ≤ c := le_of_not_gt hc
      have hcr : c = r := by simp [r, abs_of_nonneg hc0]
      have hform : c - rgSplitThinCoefficient c cutoff = r - m := by
        simp only [rgSplitThinCoefficient, if_neg hc]
        rw [hcr]
        dsimp [m]
        rw [abs_of_nonneg (abs_nonneg c)]
      rw [hform, abs_of_nonneg (sub_nonneg.mpr hmle)]
  rw [show rgSplitFatCoefficient c cutoff = c - rgSplitThinCoefficient c cutoff by
    rfl, hres]
  by_cases hr : r ≤ cutoff
  · change r - min r cutoff = max (r - cutoff) 0
    rw [min_eq_left hr, max_eq_right (by linarith)]
    simp
  · have hcut : cutoff ≤ r := le_of_not_ge hr
    change r - min r cutoff = max (r - cutoff) 0
    rw [min_eq_right hcut, max_eq_left (by linarith)]

private theorem rgPlanarSplit_fat_supported {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (P : RGPlanarPattern)
    (hpart : rgSplitFatCoefficient (D.planarCoefficient β ξ P)
      (rgSplitCutoff D β (rgPlanarPatternSize P)) ≠ 0) : D.planarFat β ξ P := by
  have henv := D.planar_coefficient_envelope β hβ ξ hξ P
  have ⟨hqt, hqf⟩ := D.planar_envelopes_nonneg β hβ ξ hξ P
  have hlarge : rgSplitCutoff D β (rgPlanarPatternSize P) <
      |D.planarCoefficient β ξ P| := by
    by_contra hn
    have hr : |D.planarCoefficient β ξ P| ≤
        rgSplitCutoff D β (rgPlanarPatternSize P) := le_of_not_gt hn
    have hzero : max (|D.planarCoefficient β ξ P| -
        rgSplitCutoff D β (rgPlanarPatternSize P)) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr hr)
    have habs := rgSplitFatCoefficient_abs (D.planarCoefficient β ξ P)
      (rgSplitCutoff D β (rgPlanarPatternSize P)) (le_of_lt (Real.exp_pos _))
    rw [hzero] at habs
    exact hpart (abs_eq_zero.mp habs)
  have hqtCut : D.planarThinEnvelope β ξ P ≤
      rgSplitCutoff D β (rgPlanarPatternSize P) := by
    simpa [rgSplitCutoff] using D.planar_thin_envelope β hβ ξ hξ P
  have hqfpos : 0 < D.planarFatEnvelope β ξ P := by
    by_contra hnot
    have hqfzero : D.planarFatEnvelope β ξ P = 0 :=
      le_antisymm (le_of_not_gt hnot) hqf
    rw [hqfzero] at henv
    linarith
  exact D.planar_fat_envelope_support β hβ ξ hξ P (ne_of_gt hqfpos)

private theorem rgTorusSplit_fat_supported {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori)
    (P : RGTorusPattern T) (hpart : rgSplitFatCoefficient
      (D.torusCoefficient β ξ T hT P)
      (rgSplitCutoff D β (rgTorusPatternSize P)) ≠ 0) : D.torusFat β ξ T hT P := by
  have henv := D.torus_coefficient_envelope β hβ ξ hξ T hT P
  have ⟨hqt, hqf⟩ := D.torus_envelopes_nonneg β hβ ξ hξ T hT P
  have hlarge : rgSplitCutoff D β (rgTorusPatternSize P) <
      |D.torusCoefficient β ξ T hT P| := by
    by_contra hn
    have hr : |D.torusCoefficient β ξ T hT P| ≤
        rgSplitCutoff D β (rgTorusPatternSize P) := le_of_not_gt hn
    have hzero : max (|D.torusCoefficient β ξ T hT P| -
        rgSplitCutoff D β (rgTorusPatternSize P)) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr hr)
    have habs := rgSplitFatCoefficient_abs (D.torusCoefficient β ξ T hT P)
      (rgSplitCutoff D β (rgTorusPatternSize P)) (le_of_lt (Real.exp_pos _))
    rw [hzero] at habs
    exact hpart (abs_eq_zero.mp habs)
  have hqtCut : D.torusThinEnvelope β ξ T hT P ≤
      rgSplitCutoff D β (rgTorusPatternSize P) := by
    simpa [rgSplitCutoff] using D.torus_thin_envelope β hβ ξ hξ T hT P
  have hqfpos : 0 < D.torusFatEnvelope β ξ T hT P := by
    by_contra hnot
    have hqfzero : D.torusFatEnvelope β ξ T hT P = 0 :=
      le_antisymm (le_of_not_gt hnot) hqf
    rw [hqfzero] at henv
    linarith
  exact D.torus_fat_envelope_support β hβ ξ hξ T hT P (ne_of_gt hqfpos)

/-- The split certificate records coefficient bounds, inherited fat geometry and rooted counts,
common-bulk compatibility, and the free-source estimate (the proof of Proposition 4.6 [`prop:fermion-input`]). -/
structure RGCoefficientSplitCertificate {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) where
  planarThinPart : RGPlanarPattern → ℝ
  planarFatPart : RGPlanarPattern → ℝ
  torusThinPart : ∀ T, T ∈ D.tori → RGTorusPattern T → ℝ
  torusFatPart : ∀ T, T ∈ D.tori → RGTorusPattern T → ℝ
  planar_thin_bound : ∀ P,
    |planarThinPart P| ≤ rgSplitCutoff D β (rgPlanarPatternSize P)
  planar_fat_bound : ∀ P,
    |planarFatPart P| ≤ D.planarFatEnvelope β ξ P
  planar_fat_support : ∀ P, planarFatPart P ≠ 0 → D.planarFat β ξ P
  planar_fat_size : ∀ P, planarFatPart P ≠ 0 →
    D.fatSize β ≤ (rgPlanarPatternSize P : ℝ)
  planar_fat_shape : ∀ P, planarFatPart P ≠ 0 →
    IsFatSupportPattern ⟨D.epsilon β, D.epsilon_pos β hβ⟩
      ⟨D.fatRadius β / 2, div_pos (D.fatRadius_pos β hβ) (by norm_num)⟩ P.1
  planar_thin_root_count : ∀ root m,
    ((rgPlanarRootedPatterns root m (fun P =>
      D.planarThin β ξ P ∨ D.planarFat β ξ P)).ncard : ℝ) ≤
        (D.C₀ : ℝ) ^ m + Real.exp (D.epsilon β * (m : ℝ))
  torus_thin_bound : ∀ T (hT : T ∈ D.tori) P,
    |torusThinPart T hT P| ≤ rgSplitCutoff D β (rgTorusPatternSize P)
  torus_fat_bound : ∀ T (hT : T ∈ D.tori) P,
    |torusFatPart T hT P| ≤ D.torusFatEnvelope β ξ T hT P
  torus_fat_support : ∀ T (hT : T ∈ D.tori) P,
    torusFatPart T hT P ≠ 0 → D.torusFat β ξ T hT P
  torus_fat_size : ∀ T (hT : T ∈ D.tori) P,
    torusFatPart T hT P ≠ 0 → D.fatSize β ≤ (rgTorusPatternSize P : ℝ)
  torus_fat_shape : ∀ T (hT : T ∈ D.tori) P,
    torusFatPart T hT P ≠ 0 → rgIsFatTorusPattern T P
      ⟨D.epsilon β, D.epsilon_pos β hβ⟩
      ⟨D.fatRadius β / 2, div_pos (D.fatRadius_pos β hβ) (by norm_num)⟩
  torus_thin_root_count : ∀ T (hT : T ∈ D.tori) root m,
    ((rgTorusRootedPatterns T root m (fun P =>
      D.torusThin β ξ T hT P ∨ D.torusFat β ξ T hT P)).ncard : ℝ) ≤
        (D.C₀ : ℝ) ^ m +
          Real.exp ((D.epsilon β + D.shapeConstant / ((T.scale : ℕ) : ℝ)) * (m : ℝ))
  planar_thin_part_definition : ∀ P,
    planarThinPart P = rgSplitThinCoefficient (D.planarCoefficient β ξ P)
      (rgSplitCutoff D β (rgPlanarPatternSize P))
  planar_fat_part_definition : ∀ P,
    planarFatPart P = rgSplitFatCoefficient (D.planarCoefficient β ξ P)
      (rgSplitCutoff D β (rgPlanarPatternSize P))
  torus_thin_part_definition : ∀ T (hT : T ∈ D.tori) P,
    torusThinPart T hT P = rgSplitThinCoefficient (D.torusCoefficient β ξ T hT P)
      (rgSplitCutoff D β (rgTorusPatternSize P))
  torus_fat_part_definition : ∀ T (hT : T ∈ D.tori) P,
    torusFatPart T hT P = rgSplitFatCoefficient (D.torusCoefficient β ξ T hT P)
      (rgSplitCutoff D β (rgTorusPatternSize P))
  planar_common_bulk : ∀ T (hT : T ∈ D.tori) P hsmall,
    planarThinPart (D.planarLift T hT P hsmall) = torusThinPart T hT P ∧
    planarFatPart (D.planarLift T hT P hsmall) = torusFatPart T hT P
  free_source_edge_bound : ∀ (κ z : ℂ) (ρ : ℝ), ‖κ‖ ≤ 1 → ‖z‖ ≤ ρ →
    0 ≤ ρ → ρ ≤ 1 → ‖κ * (Complex.exp z - 1)‖ ≤ 2 * ρ

/-- Split admissible coefficients into thin and fat terms by signed truncation at
`exp(-c₀ β^(2/5)|P|)` (the proof of Proposition 4.6 [`prop:fermion-input`]). -/
theorem propFermionInputCoefficientSplitting {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) :
    Nonempty (RGCoefficientSplitCertificate D β hβ ξ hξ) := by
  classical
  refine ⟨?_⟩
  refine {
    planarThinPart := fun P => rgSplitThinCoefficient (D.planarCoefficient β ξ P)
      (rgSplitCutoff D β (rgPlanarPatternSize P))
    planarFatPart := fun P => rgSplitFatCoefficient (D.planarCoefficient β ξ P)
      (rgSplitCutoff D β (rgPlanarPatternSize P))
    torusThinPart := fun T hT P => rgSplitThinCoefficient
      (D.torusCoefficient β ξ T hT P)
      (rgSplitCutoff D β (rgTorusPatternSize P))
    torusFatPart := fun T hT P => rgSplitFatCoefficient
      (D.torusCoefficient β ξ T hT P)
      (rgSplitCutoff D β (rgTorusPatternSize P))
    planar_thin_bound := by
      intro P
      have habs := rgSplitThinCoefficient_abs (D.planarCoefficient β ξ P)
        (rgSplitCutoff D β (rgPlanarPatternSize P)) (le_of_lt (Real.exp_pos _))
      calc
        |rgSplitThinCoefficient (D.planarCoefficient β ξ P)
            (rgSplitCutoff D β (rgPlanarPatternSize P))| =
            min |D.planarCoefficient β ξ P| (rgSplitCutoff D β (rgPlanarPatternSize P)) := habs
        _ ≤ rgSplitCutoff D β (rgPlanarPatternSize P) := min_le_right _ _
    planar_fat_bound := by
      intro P
      have henv := D.planar_coefficient_envelope β hβ ξ hξ P
      have ⟨hqt, hqf⟩ := D.planar_envelopes_nonneg β hβ ξ hξ P
      have hqtCut : D.planarThinEnvelope β ξ P ≤
          rgSplitCutoff D β (rgPlanarPatternSize P) := by
        simpa [rgSplitCutoff] using D.planar_thin_envelope β hβ ξ hξ P
      have habs := rgSplitFatCoefficient_abs (D.planarCoefficient β ξ P)
        (rgSplitCutoff D β (rgPlanarPatternSize P)) (le_of_lt (Real.exp_pos _))
      calc
        |rgSplitFatCoefficient (D.planarCoefficient β ξ P)
            (rgSplitCutoff D β (rgPlanarPatternSize P))| =
            max (|D.planarCoefficient β ξ P| - rgSplitCutoff D β (rgPlanarPatternSize P)) 0 := habs
        _ ≤ D.planarFatEnvelope β ξ P := by
          apply max_le
          · linarith
          · exact hqf
    planar_fat_support := by
      intro P hpart
      exact rgPlanarSplit_fat_supported D β hβ ξ hξ P (by simpa using hpart)
    planar_fat_size := by
      intro P hpart
      have hfat := rgPlanarSplit_fat_supported D β hβ ξ hξ P (by simpa using hpart)
      exact D.planar_fat_size β hβ ξ hξ P hfat
    planar_fat_shape := by
      intro P hpart
      have hfat := rgPlanarSplit_fat_supported D β hβ ξ hξ P (by simpa using hpart)
      simpa using D.planar_fat_shape β hβ ξ hξ P hfat
    planar_thin_root_count := by
      intro root m
      let thinSet := rgPlanarRootedPatterns root m (D.planarThin β ξ)
      let fatSet := rgPlanarRootedPatterns root m (D.planarFat β ξ)
      have hset : rgPlanarRootedPatterns root m (fun P =>
          D.planarThin β ξ P ∨ D.planarFat β ξ P) = thinSet ∪ fatSet := by
        ext P
        change (rgPlanarPatternSize P = m ∧
            (D.planarThin β ξ P ∨ D.planarFat β ξ P) ∧
            root ∈ rgPlanarPatternSupport P.1) ↔
          ((rgPlanarPatternSize P = m ∧ D.planarThin β ξ P ∧
              root ∈ rgPlanarPatternSupport P.1) ∨
            (rgPlanarPatternSize P = m ∧ D.planarFat β ξ P ∧
              root ∈ rgPlanarPatternSupport P.1))
        constructor
        · rintro ⟨hs, ht | hf, hr⟩
          · exact Or.inl ⟨hs, ht, hr⟩
          · exact Or.inr ⟨hs, hf, hr⟩
        · rintro (⟨hs, ht, hr⟩ | ⟨hs, hf, hr⟩)
          · exact ⟨hs, Or.inl ht, hr⟩
          · exact ⟨hs, Or.inr hf, hr⟩
      calc
        ((rgPlanarRootedPatterns root m (fun P =>
          D.planarThin β ξ P ∨ D.planarFat β ξ P)).ncard : ℝ) =
            ((thinSet ∪ fatSet).ncard : ℝ) := by rw [hset]
        _ ≤ (thinSet.ncard + fatSet.ncard : ℕ) := by
          exact_mod_cast Set.ncard_union_le thinSet fatSet
        _ = (thinSet.ncard : ℝ) + (fatSet.ncard : ℝ) := by norm_num
        _ ≤ (D.C₀ : ℝ) ^ m + Real.exp (D.epsilon β * (m : ℝ)) :=
          add_le_add (D.planar_thin_root_count β hβ ξ hξ root m)
            (D.planar_fat_root_count β hβ ξ hξ root m)
    torus_thin_bound := by
      intro T hT P
      have habs := rgSplitThinCoefficient_abs (D.torusCoefficient β ξ T hT P)
        (rgSplitCutoff D β (rgTorusPatternSize P)) (le_of_lt (Real.exp_pos _))
      calc
        |rgSplitThinCoefficient (D.torusCoefficient β ξ T hT P)
            (rgSplitCutoff D β (rgTorusPatternSize P))| =
            min |D.torusCoefficient β ξ T hT P|
              (rgSplitCutoff D β (rgTorusPatternSize P)) := habs
        _ ≤ rgSplitCutoff D β (rgTorusPatternSize P) := min_le_right _ _
    torus_fat_bound := by
      intro T hT P
      have henv := D.torus_coefficient_envelope β hβ ξ hξ T hT P
      have ⟨hqt, hqf⟩ := D.torus_envelopes_nonneg β hβ ξ hξ T hT P
      have hqtCut : D.torusThinEnvelope β ξ T hT P ≤
          rgSplitCutoff D β (rgTorusPatternSize P) := by
        simpa [rgSplitCutoff] using D.torus_thin_envelope β hβ ξ hξ T hT P
      have habs := rgSplitFatCoefficient_abs (D.torusCoefficient β ξ T hT P)
        (rgSplitCutoff D β (rgTorusPatternSize P)) (le_of_lt (Real.exp_pos _))
      calc
        |rgSplitFatCoefficient (D.torusCoefficient β ξ T hT P)
            (rgSplitCutoff D β (rgTorusPatternSize P))| =
            max (|D.torusCoefficient β ξ T hT P| - rgSplitCutoff D β (rgTorusPatternSize P)) 0 := habs
        _ ≤ D.torusFatEnvelope β ξ T hT P := by
          apply max_le
          · linarith
          · exact hqf
    torus_fat_support := by
      intro T hT P hpart
      exact rgTorusSplit_fat_supported D β hβ ξ hξ T hT P (by simpa using hpart)
    torus_fat_size := by
      intro T hT P hpart
      have hfat := rgTorusSplit_fat_supported D β hβ ξ hξ T hT P (by simpa using hpart)
      exact D.torus_fat_size β hβ ξ hξ T hT P hfat
    torus_fat_shape := by
      intro T hT P hpart
      have hfat := rgTorusSplit_fat_supported D β hβ ξ hξ T hT P (by simpa using hpart)
      simpa using D.torus_fat_shape β hβ ξ hξ T hT P hfat
    torus_thin_root_count := by
      intro T hT root m
      let thinSet := rgTorusRootedPatterns T root m (D.torusThin β ξ T hT)
      let fatSet := rgTorusRootedPatterns T root m (D.torusFat β ξ T hT)
      have hset : rgTorusRootedPatterns T root m (fun P =>
          D.torusThin β ξ T hT P ∨ D.torusFat β ξ T hT P) = thinSet ∪ fatSet := by
        ext P
        change (rgTorusPatternSize P = m ∧
            (D.torusThin β ξ T hT P ∨ D.torusFat β ξ T hT P) ∧
            root ∈ rgTorusPatternSupport P) ↔
          ((rgTorusPatternSize P = m ∧ D.torusThin β ξ T hT P ∧
              root ∈ rgTorusPatternSupport P) ∨
            (rgTorusPatternSize P = m ∧ D.torusFat β ξ T hT P ∧
              root ∈ rgTorusPatternSupport P))
        constructor
        · rintro ⟨hs, ht | hf, hr⟩
          · exact Or.inl ⟨hs, ht, hr⟩
          · exact Or.inr ⟨hs, hf, hr⟩
        · rintro (⟨hs, ht, hr⟩ | ⟨hs, hf, hr⟩)
          · exact ⟨hs, Or.inl ht, hr⟩
          · exact ⟨hs, Or.inr hf, hr⟩
      calc
        ((rgTorusRootedPatterns T root m (fun P =>
          D.torusThin β ξ T hT P ∨ D.torusFat β ξ T hT P)).ncard : ℝ) =
            ((thinSet ∪ fatSet).ncard : ℝ) := by rw [hset]
        _ ≤ (thinSet.ncard + fatSet.ncard : ℕ) := by
          exact_mod_cast Set.ncard_union_le thinSet fatSet
        _ = (thinSet.ncard : ℝ) + (fatSet.ncard : ℝ) := by norm_num
        _ ≤ (D.C₀ : ℝ) ^ m +
            Real.exp ((D.epsilon β + D.shapeConstant / ((T.scale : ℕ) : ℝ)) * (m : ℝ)) :=
          add_le_add (D.torus_thin_root_count β hβ ξ hξ T hT root m)
            (D.torus_fat_root_count β hβ ξ hξ T hT root m)
    planar_thin_part_definition := by intro P; rfl
    planar_fat_part_definition := by intro P; rfl
    torus_thin_part_definition := by intro T hT P; rfl
    torus_fat_part_definition := by intro T hT P; rfl
    planar_common_bulk := by
      intro T hT P hsmall
      have hc := D.common_bulk_coefficients β hβ ξ hξ T hT P hsmall
      have hs := D.planarLift_size T hT P hsmall
      constructor
      · change rgSplitThinCoefficient
            (D.planarCoefficient β ξ (D.planarLift T hT P hsmall))
            (rgSplitCutoff D β
              (rgPlanarPatternSize (D.planarLift T hT P hsmall))) =
          rgSplitThinCoefficient (D.torusCoefficient β ξ T hT P)
            (rgSplitCutoff D β (rgTorusPatternSize P))
        rw [hc, hs]
      · change rgSplitFatCoefficient
            (D.planarCoefficient β ξ (D.planarLift T hT P hsmall))
            (rgSplitCutoff D β
              (rgPlanarPatternSize (D.planarLift T hT P hsmall))) =
          rgSplitFatCoefficient (D.torusCoefficient β ξ T hT P)
            (rgSplitCutoff D β (rgTorusPatternSize P))
        rw [hc, hs]
    free_source_edge_bound := by
      intro κ z ρ hκ hz hρ hρ1
      rw [norm_mul]
      calc
        ‖κ‖ * ‖Complex.exp z - 1‖ ≤ 1 * ‖Complex.exp z - 1‖ :=
          mul_le_mul_of_nonneg_right hκ (norm_nonneg _)
        _ = ‖Complex.exp z - 1‖ := one_mul _
        _ ≤ 2 * ‖z‖ := Complex.norm_exp_sub_one_le (hz.trans hρ1)
        _ ≤ 2 * ρ := mul_le_mul_of_nonneg_left hz (by norm_num)
  }

/-!
### Statement — `prop:fermion-input#coefficient-splitting`

Lean statement, verbatim:

```lean
theorem propFermionInputCoefficientSplitting {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) :
    Nonempty (RGCoefficientSplitCertificate D β hβ ξ hξ)
```

- R1–R4 coefficient bounds and locality: the admissible-family argument `D : RGAdmissible Ξ`.
- β lies in the permitted range: `hβ : β ∈ D.betaRange`.
- Additional parameters lie in the stated compact range: `hξ : ξ ∈ D.parameterRange`.
- For each planar pattern and each torus pattern: the `planar*` and `torus*` fields in
  `RGCoefficientSplitCertificate` quantify over those carriers.
- Truncation at `exp(-c₀ β^(2/5)|P|)`: `rgSplitCutoff` and the two part-definition fields.
- Thin absolute coefficient bound: `planar_thin_bound` and `torus_thin_bound`.
- Fat coefficient envelope and fat support membership: `planar_fat_bound`,
  `torus_fat_bound`, `planar_fat_support`, and `torus_fat_support`.
- Fat minimum size and geometric shape: the corresponding `*_fat_size` and `*_fat_shape`
  fields.
- Rooted counts for the union of the original thin and fat families: the two
  `*_thin_root_count` fields; the inherited fat-family rooted bounds remain available from `D`.
- Preserved common-bulk coefficients after lifting: `planar_common_bulk`, using the coefficient
  and pattern-size lift fields of `D`.
- Separate free-source `O(ρ)` bound under unit weight/twist and `ρ≤1`: `free_source_edge_bound`.
  The bound is `2ρ`, an explicit linear estimate on the stated small source polydisc.
-/

/-- A unitary edge twist with normalized weight has a free-source contribution of order `ρ`
when the source has norm at most `ρ≤1` (the proof of Proposition 4.6 [`prop:fermion-input`]). -/
theorem rgFreeSourceEdgeBound (κ z : ℂ) (ρ : ℝ) (hκ : ‖κ‖ ≤ 1)
    (hz : ‖z‖ ≤ ρ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ‖κ * (Complex.exp z - 1)‖ ≤ 2 * ρ := by
  rw [norm_mul]
  calc
    ‖κ‖ * ‖Complex.exp z - 1‖ ≤ 1 * ‖Complex.exp z - 1‖ :=
      mul_le_mul_of_nonneg_right hκ (norm_nonneg _)
    _ = ‖Complex.exp z - 1‖ := one_mul _
    _ ≤ 2 * ‖z‖ := Complex.norm_exp_sub_one_le (hz.trans hρ1)
    _ ≤ 2 * ρ := mul_le_mul_of_nonneg_left hz (by norm_num)

end TiltedIsing.Impl.RG

end
