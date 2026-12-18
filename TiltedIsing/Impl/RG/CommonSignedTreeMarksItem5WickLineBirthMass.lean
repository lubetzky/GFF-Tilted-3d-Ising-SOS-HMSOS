-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PairedLineBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PairedCofactorBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredChildExpansion

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthCofactor
import Mathlib.Tactic

/-! # Ordinary residual cost in the line-birth channel -/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG.Packet3

/-- The untouched residual determinant in the centered channel uses
the ordinary Gram realization in the supplied pairing units. -/
theorem item5_centeredResidual_det_le_of_shell
    {D : KernelChart} (j : ℕ) {g : JetKernelOneStepPairingData D.p} {κ c₁ cΓ M : ℝ}
    (hg : D.item5ShellControl j g κ c₁ cΓ M) (hΓ : 0 ≤ cΓ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (u : h.1.val → ℝ)
    (axis axis' : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg × Pt)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ i, axis i = none) ∧ (∀ k, axis' k = none)) :
    let s := infraredScale D.shell j
    let C : Matrix (Fin q) (Fin q) ℂ := fun i k =>
      sineWickCovariance g.value (axis i) (axis' k) (l i) (m k)
    ‖(wickResidualMatrix h.1.val a.blackVertex a.whiteVertex C u h.2.val).det‖ ≤
      (cΓ * s) ^ (q - h.1.val.toList.length) *
        ((∏ i, item5CenteredLegCost (M * s) s (axis (contractionResidualBlack h.2.val i))
          (l (contractionResidualBlack h.2.val i)).1) *
         ∏ k, item5CenteredLegCost (M * s) s (axis' (contractionResidualWhite h.2.val k))
          (m (contractionResidualWhite h.2.val k)).1) := by
  intro s C
  obtain ⟨E, N, I, L, R, hC, hL, hR⟩ := centeredPairing_has_gram j hg axis axis' l m haxes
  letI group := N
  letI space := I
  let B i := Real.sqrt (cΓ * s) * item5CenteredLegCost (M * s) s (axis i) (l i).1
  let W k := Real.sqrt (cΓ * s) * item5CenteredLegCost (M * s) s (axis' k) (m k).1
  have hb := item5_wickResidualConvex_minor_bound h.1.val a.blackVertex a.whiteVertex u h.2.val
    L R L R B W hL hL hR hR 0 ⟨le_rfl, zero_le_one⟩
    (fun i : Fin (q - h.1.val.toList.length) => i) (fun k => k)
  simp only [← hC, sub_self, smul_zero, add_zero] at hb
  refine hb.trans_eq ?_
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  simp only [B, W, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show (cΓ * s) ^ (q - h.1.val.toList.length) =
      (Real.sqrt (cΓ * s)) ^ (q - h.1.val.toList.length) *
      (Real.sqrt (cΓ * s)) ^ (q - h.1.val.toList.length) by
    rw [← mul_pow, Real.mul_self_sqrt (mul_nonneg hΓ hs)]]
  ac_rfl

/-- The forest integral of the actual Wick line mark costs its signed
line product times the old residual determinant budget. The forest
integration has unit mass, and the line factors are independent of its
interpolation variables. -/
theorem item5_integral_centeredLineBirth_norm_le_of_shell
    {D : KernelChart} (j : ℕ) {g : JetKernelOneStepPairingData D.p} {κ c₁ cΓ M : ℝ}
    (hg : D.item5ShellControl j g κ c₁ cΓ M) (hΓ : 0 ≤ cΓ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (axis axis' : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg × Pt)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ i, axis i = none) ∧ (∀ k, axis' k = none))
    (C' : Matrix (Fin q) (Fin q) ℂ) (i : Fin h.1.val.toList.length) :
    let s := infraredScale D.shell j
    let C : Matrix (Fin q) (Fin q) ℂ := fun b w =>
      sineWickCovariance g.value (axis b) (axis' w) (l b) (m w)
    let line (G : Matrix (Fin q) (Fin q) ℂ) (k : Fin h.1.val.toList.length) :=
      G (jetKernelOneStepHistoryBlackEmbedding h.2.val k)
        (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)
    ‖∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor a h u C C' (.inr (.inl i))‖ ≤
      ‖item5ProductMark (line C) (line C') i‖ *
        ((cΓ * s) ^ (q - h.1.val.toList.length) *
          ((∏ b, item5CenteredLegCost (M * s) s (axis (contractionResidualBlack h.2.val b))
            (l (contractionResidualBlack h.2.val b)).1) *
           ∏ w, item5CenteredLegCost (M * s) s (axis' (contractionResidualWhite h.2.val w))
            (m (contractionResidualWhite h.2.val w)).1)) := by
  intro s C line
  let cube := Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1)
  letI forestFiniteMeasure : IsFiniteMeasure (volume.restrict cube) := ⟨by simp [cube, Real.volume_Icc_pi]⟩
  let f (u : h.1.val → ℝ) := item5WickMarkCovarianceFactor a h u C C' (.inr (.inl i))
  let B :=
    ((cΓ * s) ^ (q - h.1.val.toList.length) *
      ((∏ b, item5CenteredLegCost (M * s) s (axis (contractionResidualBlack h.2.val b))
        (l (contractionResidualBlack h.2.val b)).1) *
       ∏ w, item5CenteredLegCost (M * s) s (axis' (contractionResidualWhite h.2.val w))
        (m (contractionResidualWhite h.2.val w)).1))
  have hf (u : h.1.val → ℝ) : ‖f u‖ ≤ ‖item5ProductMark (line C) (line C') i‖ * B := by
    change ‖item5ProductMark (line C) (line C') i *
      (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex C u h.2.val).det‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (item5_centeredResidual_det_le_of_shell j hg hΓ a h u axis axis' l m haxes) (norm_nonneg _)
  have hb := MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict cube)
    (Filter.Eventually.of_forall hf)
  simpa [f, B, cube, Real.volume_Icc_pi, Measure.real] using hb

end TiltedIsing.Impl.RG.Packet3
