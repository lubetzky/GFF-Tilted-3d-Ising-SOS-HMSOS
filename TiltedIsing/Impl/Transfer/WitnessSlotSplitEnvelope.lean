-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessSlotSplit
import Mathlib.Tactic

/-! # The thin/fat slot split from the split certificate and the (W) envelopes

The ordinary coefficient is split by the split certificate (`rgTorusLabelledThinCoefficient`,
`rgTorusLabelledFatCoefficient`, the proof of Proposition 4.6 [`prop:fermion-input`]). The merged witness coefficient `b_{x,s}(U)` is split
along the envelopes of condition (W) (Definition 4.4 [`def:rg-witness`]): by §5.6 [`sec:interacting-witnesses`], "Since `|b_{x,s}(U)| ≤ b_{x,s}(U;qᵗ+qᶠ)`, `it:rg-marked,rem:rg-sources` give its thin and fat envelopes and their rooted counts". Since
`|b| ≤ b̄ ≤ b̄ᵗ + b̄ᶠ`, the proportional parts `b b̄ᵗ/(b̄ᵗ + b̄ᶠ)` and `b b̄ᶠ/(b̄ᵗ + b̄ᶠ)` sum to `b` and are
bounded by `b̄ᵗ` and `b̄ᶠ`; both vanish off the root (`envelopes_vanish`), the fat part vanishes where
`b̄ᶠ = 0` (so its chart is needed only on `(ε'_β, R'_β)`-fat supports).

* `abs_markedUnionCoefficientEnv_le_overlapSum`, `abs_markedUnionCoefficientEnv_le_envelopes`;
* `envelopeFraction` and its sum and size bounds;
* `witnessSlotSplitOfEnvelopes`: the slot split, given a chart family for the ordinary fat parts with
  nonzero determinants and a chart family for the marked fat parts with nonzero determinants on the
  supports of `b̄ᶠ`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
  TiltedIsing.Impl.RG
open scoped Classical BigOperators

noncomputable section

/-- `|b_{x,s}(U)| ≤ b̄_{x,s}(U)` (§5.6 [`sec:interacting-witnesses`]). -/
theorem abs_markedUnionCoefficientEnv_le_overlapSum {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (U : Finset (RGTorusEdgeOrbit T)) (hU : IsConnectedRGPartialMatching U) :
    |markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU| ≤
      rgMarkedOverlapSum D β ξ T hT (marked.marked β ξ T hT) x s U := by
  unfold markedUnionCoefficientEnv rgMarkedOverlapSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun W _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C _ => ?_)
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun P _ => abs_nonneg _)
    (fun P _ => D.torus_coefficient_envelope β hβ ξ hξ T hT P)

/-- `|b_{x,s}(U)| ≤ b̄ᵗ_{x,s}(U) + b̄ᶠ_{x,s}(U)`. -/
theorem abs_markedUnionCoefficientEnv_le_envelopes {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (U : Finset (RGTorusEdgeOrbit T)) (hU : IsConnectedRGPartialMatching U) :
    |markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU| ≤
      marked.thinEnvelope β ξ T hT x s U + marked.fatEnvelope β ξ T hT x s U :=
  (abs_markedUnionCoefficientEnv_le_overlapSum D marked β hβ ξ hξ T hT x s hs U hU).trans
    (marked.envelope_bound β hβ ξ hξ T hT x s hs U hU)

/-- The part `a e/(t + f)` of `a` along the envelope `e ∈ {t, f}`. -/
def envelopeFraction (a e t f : ℝ) : ℝ := a * e / (t + f)

theorem envelopeFraction_add {a t f : ℝ} (ht : 0 ≤ t) (hf : 0 ≤ f) (ha : |a| ≤ t + f) :
    envelopeFraction a t t f + envelopeFraction a f t f = a := by
  unfold envelopeFraction
  by_cases h : t + f = 0
  · have : a = 0 := abs_nonpos_iff.mp (h ▸ ha)
    simp [this]
  · field_simp

theorem abs_envelopeFraction_le {a e t f : ℝ} (ht : 0 ≤ t) (hf : 0 ≤ f) (he : 0 ≤ e)
    (ha : |a| ≤ t + f) : |envelopeFraction a e t f| ≤ e := by
  unfold envelopeFraction
  by_cases h : t + f = 0
  · simp [h, he]
  · have hpos : 0 < t + f := lt_of_le_of_ne (add_nonneg ht hf) (Ne.symm h)
    rw [abs_div, abs_mul, abs_of_nonneg he, abs_of_pos hpos, div_le_iff₀ hpos]
    nlinarith [abs_nonneg a]

theorem envelopeFraction_zero_left (a t f : ℝ) : envelopeFraction a 0 t f = 0 := by
  simp [envelopeFraction]

/-- The thin/fat slot split from the split certificate `C` and the envelopes of (W). -/
def witnessSlotSplitOfEnvelopes {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (ordChart mkChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hordDet : ∀ P, ((ordChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (hmkDet : ∀ P : RGTorusPattern T, marked.fatEnvelope β ξ T hT x s P.1 ≠ 0 →
      ((mkChart P).patchMatrix cut.cutoff.weights y).det ≠ 0) :
    WitnessSlotSplit D marked β hβ ξ hξ T hT x s hs cut y where
  ordT P := torusFirstTreesPatchInputSign P *
    rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C cut.cutoff.weights y P
  ordF P := torusFirstTreesPatchInputSign P *
    rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C cut.cutoff.weights y P
  mkT P := torusFirstTreesPatchInputSign P *
    (((envelopeFraction (markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs P.1
        (isConnectedRGPartialMatching_of_pattern P)) (marked.thinEnvelope β ξ T hT x s P.1)
        (marked.thinEnvelope β ξ T hT x s P.1) (marked.fatEnvelope β ξ T hT x s P.1) : ℝ) : ℂ) *
      ∏ e ∈ P.1, rgBerezinEdgeCoefficient T cut.cutoff.weights y e)
  mkF P := torusFirstTreesPatchInputSign P *
    (((envelopeFraction (markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs P.1
        (isConnectedRGPartialMatching_of_pattern P)) (marked.fatEnvelope β ξ T hT x s P.1)
        (marked.thinEnvelope β ξ T hT x s P.1) (marked.fatEnvelope β ξ T hT x s P.1) : ℝ) : ℂ) *
      ∏ e ∈ P.1, rgBerezinEdgeCoefficient T cut.cutoff.weights y e)
  ordChart := ordChart
  mkChart := mkChart
  ord_eq P := by
    unfold witnessOrdinaryCoef rgTorusLabelledThinCoefficient rgTorusLabelledFatCoefficient
      rgTorusLabelledCoefficient
    rw [← mul_add, ← add_mul, ← Complex.ofReal_add, C.torus_thin_part_definition,
      C.torus_fat_part_definition, rgSplitFatCoefficient, add_sub_cancel]
  mk_eq P := by
    obtain ⟨ht, hf⟩ := marked.envelope_nonneg β hβ ξ hξ T hT x s hs P.1
      (isConnectedRGPartialMatching_of_pattern P)
    have hsum := envelopeFraction_add ht hf (abs_markedUnionCoefficientEnv_le_envelopes D marked β hβ
      ξ hξ T hT x s hs P.1 (isConnectedRGPartialMatching_of_pattern P))
    unfold witnessMarkedCoef witnessLabelledCoefficient
    rw [← mul_add, ← add_mul, ← Complex.ofReal_add, hsum]
  mk_root P hx := by
    obtain ⟨ht, hf⟩ := marked.envelopes_vanish β hβ ξ hξ T hT x s hs P.1
      (isConnectedRGPartialMatching_of_pattern P) (Or.inl hx)
    simp only [ht, hf, envelopeFraction_zero_left, Complex.ofReal_zero, zero_mul, mul_zero,
      and_self]
  ord_det P _ := hordDet P
  mk_det P h := by
    refine hmkDet P fun hf => h ?_
    simp only [hf, envelopeFraction_zero_left, Complex.ofReal_zero, zero_mul, mul_zero]

/-- The thin marked part is bounded by the thin envelope. -/
theorem witnessSlotSplitOfEnvelopes_mkT_norm_le {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1)
    (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (ordChart mkChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hordDet : ∀ P, ((ordChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (hmkDet : ∀ P : RGTorusPattern T, marked.fatEnvelope β ξ T hT x s P.1 ≠ 0 →
      ((mkChart P).patchMatrix cut.cutoff.weights y).det ≠ 0) (P : RGTorusPattern T) :
    ‖(witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s hs cut y C ordChart mkChart hordDet
        hmkDet).mkT P‖ ≤ marked.thinEnvelope β ξ T hT x s P.1 ∧
    ‖(witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s hs cut y C ordChart mkChart hordDet
        hmkDet).mkF P‖ ≤ marked.fatEnvelope β ξ T hT x s P.1 := by
  obtain ⟨ht, hf⟩ := marked.envelope_nonneg β hβ ξ hξ T hT x s hs P.1
    (isConnectedRGPartialMatching_of_pattern P)
  have hb := abs_markedUnionCoefficientEnv_le_envelopes D marked β hβ ξ hξ T hT x s hs P.1
    (isConnectedRGPartialMatching_of_pattern P)
  have hK := rgBerezinPatternEdgeProduct_norm_le_one cut.cutoff.weights y hy P
  have hsign : ‖torusFirstTreesPatchInputSign P‖ = 1 := by
    simp [torusFirstTreesPatchInputSign, norm_pow]
  constructor
  · change ‖torusFirstTreesPatchInputSign P * (((envelopeFraction _ _ _ _ : ℝ) : ℂ) * _)‖ ≤ _
    rw [norm_mul, hsign, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hK).trans (abs_envelopeFraction_le ht hf ht hb)
  · change ‖torusFirstTreesPatchInputSign P * (((envelopeFraction _ _ _ _ : ℝ) : ℂ) * _)‖ ≤ _
    rw [norm_mul, hsign, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hK).trans (abs_envelopeFraction_le ht hf hf hb)

end

end TiltedIsing.Impl.Transfer
