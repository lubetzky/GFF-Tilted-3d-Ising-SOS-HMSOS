-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryTranslate
import Mathlib.Tactic

/-! # Physical source anchoring of the signed Wick sample -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The physical sampling summand at source zero reindexes exactly into a
rooted slice at source `-t`. The sampled site moves by the pivot
displacement, the ordinary endpoints use their relative norms, and the
marked endpoint keeps its unpinned position. One factor of inverse area
remains after the engineering powers are collected (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_sample_reindexPivot
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (g : JetKernelOneStepPairingData p)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (j : Fin (r + 1)) → Fin (a.words j).length)
    (contracted : Fin (q + q + n)) (slot : Fin n) (cutoff : (ℤ × ℤ) → ℂ)
    (κ : ℝ) {s : ℝ} (hs : 0 < s)
    (K : (j : Fin (r + 1)) → (Fin (a.words j).length → JetLeg) →
      (Fin (a.words j).length → ℤ × ℤ) → ℂ)
    (hK : ∀ j, j ≠ root → ∀ α x t, ‖K j α (fun f => x f + t)‖ = ‖K j α x‖)
    (t u : ℤ × ℤ)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0}) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y, x)).val
    let sample z source site :=
      sourceRGRetainedHistorySample g a h cutoff κ s z contracted slot source site
    let pivotInput (j : Fin (r + 1)) :=
      (s ^ 2)⁻¹ * ‖K j (fun f => ((y j).val f).1)
        (fun f => ((y j).val f).2 + if j = root then t else 0)‖
    let raw := sample (configTranslate z t) 0 (u + t)
    let rooted := sample z (-t) u
    (s ^ 2)⁻¹ * raw.1 * ‖raw.2‖ *
      ‖jetKernelOneStepInputProduct a K (configTranslate z t)‖ =
      rooted.1 * ((s ^ 2) ^ r * ‖rooted.2‖) * ∏ j, pivotInput j := by
  classical
  intro z sample pivotInput raw rooted
  have hsamp : raw = rooted := by
    simpa only [raw, rooted, sample, neg_add_cancel] using
      sourceRGRetainedHistory_sample_translate g a h cutoff κ s z contracted slot (-t) u t
  let P (j : Fin (r + 1)) :=
    ‖K j (fun f => ((y j).val f).1)
      (fun f => ((y j).val f).2 + if j = root then t else 0)‖
  have hinput : ‖jetKernelOneStepInputProduct a K (configTranslate z t)‖ = ∏ j, P j := by
    simp only [jetKernelOneStepInputProduct, norm_prod]
    apply Finset.prod_congr rfl
    intro j _
    have hz (f : Fin (a.words j).length) : z ((a.words j).get f) =
        (((y j).val f).1, ((y j).val f).2 + x.val j) :=
      jetKernelOneStepSpatialEquiv_symm_word a root pivot y x j f
    simp only [configTranslate, hz, P]
    by_cases hj : j = root
    · subst j
      simp only [x.property, add_zero, ite_true]
    · simp only [ite_eq_right hj, add_zero, add_assoc]
      exact hK j hj _ _ _
  rw [hsamp, hinput]
  change _ = rooted.1 * ((s ^ 2) ^ r * ‖rooted.2‖) * ∏ j, (s ^ 2)⁻¹ * P j
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hscale : (s ^ 2) ^ r * (s ^ 2)⁻¹ ^ (r + 1) = (s ^ 2)⁻¹ := by
    rw [pow_succ ((s ^ 2)⁻¹) r, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_pow, one_mul]
  calc
    _ = rooted.1 * ‖rooted.2‖ * (∏ j, P j) * (s ^ 2)⁻¹ := by ring
    _ = rooted.1 * ‖rooted.2‖ * (∏ j, P j) * ((s ^ 2) ^ r * (s ^ 2)⁻¹ ^ (r + 1)) :=
      congrArg (fun z : ℝ => rooted.1 * ‖rooted.2‖ * (∏ j, P j) * z) hscale.symm
    _ = _ := by ring

end TiltedIsing.Impl.RG
