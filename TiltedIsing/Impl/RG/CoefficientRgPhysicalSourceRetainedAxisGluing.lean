-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedAxis
import TiltedIsing.Impl.RG.JetKernelOneStepWeightGluing
import TiltedIsing.Impl.RG.JetKernelTrimGeometry
import Mathlib.Tactic

/-! # The retained cutoff difference in the output position weight -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

private theorem retainedAxis_base_in_box (u d b : ℤ × ℤ)
    (hb : b ∈ Set.uIcc 0 d.1 ×ˢ Set.uIcc 0 d.2) :
    rgIntegerDisplacement (u + b) ∈
      Set.uIcc (rgIntegerDisplacement u).1 (rgIntegerDisplacement (u + d)).1 ×ˢ
      Set.uIcc (rgIntegerDisplacement u).2 (rgIntegerDisplacement (u + d)).2 := by
  have h (v t x : ℤ) (hx : x ∈ Set.uIcc 0 t) :
      ((v + x : ℤ) : ℝ) ∈ Set.uIcc (v : ℝ) ((v + t : ℤ) : ℝ) := by
    have hm : Monotone (fun b : ℤ => ((v + b : ℤ) : ℝ)) :=
      fun _ _ hab => Int.cast_mono (add_le_add_right hab v)
    simpa using hm.mapsTo_uIcc hx
  exact ⟨h _ _ _ hb.1, h _ _ _ hb.2⟩

private theorem retainedAxis_weight_le {n : ℕ}
    {S : Set (ℝ × ℝ)} (hS : Bornology.IsBounded S)
    (y : Fin n → ℤ × ℤ) (i : Fin n) (u d b : ℤ × ℤ)
    (hu : rgIntegerDisplacement u ∈ S) (hud : rgIntegerDisplacement (u + d) ∈ S)
    (hb : b ∈ Set.uIcc 0 d.1 ×ˢ Set.uIcc 0 d.2)
    (hy : ∀ l, l ≠ i → rgIntegerDisplacement (y l) ∈ S)
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    jetPositionWeight κ s y ≤
      Real.exp (κ * Real.sqrt (s * Metric.diam S)) *
        jetKernelOneStepLineWeight κ s (u + b - y i) := by
  let z := rgIntegerDisplacement (u + b)
  let T := insert z S
  have hdiam : Metric.diam T = Metric.diam S :=
    sourceDisplacementBox_diam_insert hS hu hud (retainedAxis_base_in_box u d b hb)
  have hT : Bornology.IsBounded T := hS.insert _
  let R : NNReal := ⟨Metric.diam S, Metric.diam_nonneg⟩
  have hpair (l m : Fin n) (hl : l ≠ i) (hm : m ≠ i) :
      ‖rgIntegerDisplacement (y l - y m)‖₊ ≤ R := by
    change ‖rgIntegerDisplacement (y l - y m)‖ ≤ Metric.diam S
    rw [jetIntegerDisplacement_sub, ← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hS (hy l hl) (hy m hm)
  have hcenter (l : Fin n) (hl : l ≠ i) : ‖z - rgIntegerDisplacement (y l)‖₊ ≤ R := by
    change ‖z - rgIntegerDisplacement (y l)‖ ≤ Metric.diam S
    rw [← dist_eq_norm, ← hdiam]
    exact Metric.dist_le_diam_of_mem hT (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (hy l hl))
  have hD := jetPositionDiameter_sampledLeg_le y i z R hpair hcenter
  have hd : (jetPositionDiameter y : ℝ) ≤ Metric.diam S + ‖rgIntegerDisplacement (y i) - z‖ := hD
  calc
    _ ≤ Real.exp (κ * Real.sqrt (s * (Metric.diam S + ‖rgIntegerDisplacement (y i) - z‖))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs)) hκ)
    _ ≤ Real.exp (κ * Real.sqrt (s * Metric.diam S)) *
        Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement (y i) - z‖)) :=
      jetStretchedWeight_add κ s _ _ hκ hs Metric.diam_nonneg (norm_nonneg _)
    _ = _ := by rw [jetKernelOneStepLineWeight, jetIntegerDisplacement_sub, norm_sub_rev]

/-- On a fixed adapted chart, replacing one retained position by a sampled
site costs at most the original diameter weight times a single
dimensionless first moment. Both original positions and every other
retained site are in the set whose diameter is charged. Intermediate
lattice positions stay in the same diameter bound (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem jetAdaptedExternalCutoff_retainedDifference_sum (D : AdaptedInfraredCutoffData) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ κ, 0 ≤ κ → κ ≤ κ₀ → ∀ (j : ℕ) {n : ℕ}
      (y : Fin n → ℤ × ℤ) (i : Fin n) (u d : ℤ × ℤ)
      (S : Set (ℝ × ℝ)), Bornology.IsBounded S →
      rgIntegerDisplacement u ∈ S → rgIntegerDisplacement (u + d) ∈ S →
      (∀ l, l ≠ i → rgIntegerDisplacement (y l) ∈ S) →
      let s := infraredScale D.shell j
      let K (x : ℤ × ℤ) :=
        shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement x)
      let F (x : ℤ × ℤ) :=
        jetPositionWeight κ s (Function.update y i x) *
          ‖K (u + d - x) - K (u - x)‖
      Summable F ∧ ∑' x, F x ≤
        Real.exp (κ * Real.sqrt (s * Metric.diam S)) * (C * (s * ‖rgIntegerDisplacement d‖)) := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, hrow⟩ := jetAdaptedExternalCutoff_inverse_axisRow D
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro κ hκ hκle j n y i u d S hS hu hud hy s K F
  let A := Real.exp (κ * Real.sqrt (s * Metric.diam S))
  let line (base step x : ℤ × ℤ) :=
    jetKernelOneStepLineWeight κ s (u + base - x) *
      ‖K (u + base - x + step) - K (u + base - x)‖
  let row (x : ℤ × ℤ) :=
    (∑ k ∈ Finset.range d.1.natAbs, line (sourceDisplacementHorizontal d k) (d.1.sign, 0) x) +
      ∑ k ∈ Finset.range d.2.natAbs, line (sourceDisplacementVertical d k) (0, d.2.sign) x
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hrow' : Summable row ∧ ∑' x, row x ≤ C * (s * ‖rgIntegerDisplacement d‖) := hrow κ hκ hκle j u d
  have hpoint (x : ℤ × ℤ) : F x ≤ A * row x := by
    let W := jetPositionWeight κ s (Function.update y i x)
    have hW : 0 ≤ W := by unfold W jetPositionWeight; positivity
    have hline (base step : ℤ × ℤ) (hb : base ∈ Set.uIcc 0 d.1 ×ˢ Set.uIcc 0 d.2) :
        W * ‖K (u + base - x + step) - K (u + base - x)‖ ≤ A * line base step x := by
      have h := retainedAxis_weight_le hS (Function.update y i x) i u d base hu hud hb
        (fun l hl => by simpa only [Function.update_of_ne hl] using hy l hl) hκ hs.le
      simp only [Function.update_self] at h
      exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (by unfold A line; ring)
    have hpath := sourceShellLine_sub_eq_axis_sum K (u - x) d
    have hH (k : ℕ) :
        sourceDisplacementHorizontal d (k + 1) =
          sourceDisplacementHorizontal d k + (d.1.sign, 0) := by
      ext <;> simp [sourceDisplacementHorizontal, Nat.cast_add, mul_add]
    have hV (k : ℕ) :
        sourceDisplacementVertical d (k + 1) =
          sourceDisplacementVertical d k + (0, d.2.sign) := by
      ext <;> simp [sourceDisplacementVertical, Nat.cast_add, mul_add]
    have hr (b : ℤ × ℤ) : u - x + b = u + b - x := by abel
    simp_rw [hH, hV, ← add_assoc (u - x), hr] at hpath
    change W * ‖K (u + d - x) - K (u - x)‖ ≤ _
    rw [hpath]
    dsimp only [row]
    rw [mul_add A, Finset.mul_sum, Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hW).trans ?_
    rw [mul_add]
    apply add_le_add
    · refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hW).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => hline _ _
        ((sourceDisplacementAxis_mem_box d).1 k (Nat.le_of_lt (Finset.mem_range.mp hk)))
    · refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hW).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => hline _ _
        ((sourceDisplacementAxis_mem_box d).2 k (Nat.le_of_lt (Finset.mem_range.mp hk)))
  have hm := hrow'.1.mul_left A
  have hf := hm.of_nonneg_of_le (fun x => by unfold F jetPositionWeight; positivity) hpoint
  refine ⟨hf, (hf.tsum_le_tsum hpoint hm).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hrow'.2 (Real.exp_nonneg _)

/-! ## Statement

The fixed adapted chart precedes the common constants. The arbitrary scale
sets the actual low-field cutoff. One retained site varies through the lattice
and its two evaluation sites are in the same bounded configuration as the
other retained sites. The conclusion is absolute summability with the actual
output diameter weight and a bound by the input diameter weight times one
scaled displacement. This is a one-leg estimate for the marked tree proof.
-/

end TiltedIsing.Impl.RG
