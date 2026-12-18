-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredTranslation
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredSpatial
import Mathlib.Tactic

/-! # Exact reindexing of one centered source slice -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Translating the pivot to zero moves the source to its negative
offset. Ordinary child norms use their relative coordinates, and the
marked norm keeps the source displacement. Each child contributes one
inverse area factor, so the selected tree rows leave exactly the output
inverse area factor (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCenteredDatum_reindexPivot
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (j : Fin (r + 1)) → Fin (a.words j).length)
    (i l : Fin (a.words root).length) (k : Fin n → ℂ)
    (κ s : ℝ) (hs : 0 < s)
    (K : (j : Fin (r + 1)) → (Fin (a.words j).length → JetLeg) →
      (Fin (a.words j).length → ℤ × ℤ) → ℂ)
    (hK : ∀ j, j ≠ root → ∀ α x t, ‖K j α (fun f => x f + t)‖ = ‖K j α x‖)
    (t : ℤ × ℤ)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0}) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y, x)).val
    let Kt j :=
      (s ^ 2)⁻¹ * ‖K j (fun f => ((y j).val f).1)
        (fun f => ((y j).val f).2 + if j = root then t else 0)‖
    sourceAnchoredAreaWeight κ s 0 (fun f => (configTranslate z t (sourceRetainedBlock q n f)).2) *
        ‖sourceRGCenteredVertexCumulant g a (configTranslate z t)
          ((a.words root).get i) ((a.words root).get l) 0 k‖ *
        ‖jetKernelOneStepInputProduct a K (configTranslate z t)‖ =
      jetPositionWeight κ s (Fin.cons (-t) (fun f => (z (sourceRetainedBlock q n f)).2)) *
        ((s ^ 2) ^ r * ‖sourceRGCenteredVertexCumulant g a z
          ((a.words root).get i) ((a.words root).get l) (-t) k‖) * ∏ j, Kt j := by
  classical
  intro z Kt
  let yx := (y, x)
  let X := ℤ × ℤ
  have hcenter := sourceRGCenteredVertexCumulant_translate g a z
    ((a.words root).get i) ((a.words root).get l) (-t) t k
  rw [neg_add_cancel] at hcenter
  have hsites :
      Fin.cons (0 : X) (fun f => (configTranslate z t (sourceRetainedBlock q n f)).2) =
        fun j => (Fin.cons (-t) (fun f => (z (sourceRetainedBlock q n f)).2) :
          Fin (n + 1) → X) j + t := by
    funext j
    refine Fin.cases ?_ (fun f => by simp [configTranslate]) j
    change (0 : ℤ × ℤ) = -t + t
    exact (neg_add_cancel t).symm
  let W := jetPositionWeight κ s (Fin.cons (-t) (fun f => (z (sourceRetainedBlock q n f)).2))
  let J := ‖sourceRGCenteredVertexCumulant g a z
    ((a.words root).get i) ((a.words root).get l) (-t) k‖
  let K₀ (j : Fin (r + 1)) :=
    ‖K j (fun f => ((yx.1 j).val f).1)
      (fun f => ((yx.1 j).val f).2 + if j = root then t else 0)‖
  have hinput : ‖jetKernelOneStepInputProduct a K (configTranslate z t)‖ = ∏ j, K₀ j := by
    simp only [jetKernelOneStepInputProduct, norm_prod]
    apply Finset.prod_congr rfl
    intro j _
    have hz (f : Fin (a.words j).length) :
        z ((a.words j).get f) =
          (((yx.1 j).val f).1, ((yx.1 j).val f).2 + yx.2.val j) :=
      jetKernelOneStepSpatialEquiv_symm_word a root pivot yx.1 yx.2 j f
    simp only [configTranslate, hz, K₀]
    by_cases hj : j = root
    · subst j
      simp only [yx.2.property, add_zero, ite_true]
    · simp only [ite_eq_right hj, add_zero, add_assoc]
      exact hK j hj _ _ _
  unfold sourceAnchoredAreaWeight
  rw [hcenter, hsites, jetPositionWeight, jetPositionDiameter_translate, hinput]
  change (s ^ 2)⁻¹ * W * J * (∏ j, K₀ j) =
    W * ((s ^ 2) ^ r * J) * ∏ j, (s ^ 2)⁻¹ * K₀ j
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hscale : (s ^ 2) ^ r * (s ^ 2)⁻¹ ^ (r + 1) = (s ^ 2)⁻¹ := by
    rw [pow_succ ((s ^ 2)⁻¹) r, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_pow, one_mul]
  calc
    _ = W * J * (∏ j, K₀ j) * (s ^ 2)⁻¹ := by ring
    _ = W * J * (∏ j, K₀ j) * ((s ^ 2) ^ r * (s ^ 2)⁻¹ ^ (r + 1)) :=
      congrArg (fun z : ℝ => W * J * (∏ j, K₀ j) * z) hscale.symm
    _ = _ := by ring

end TiltedIsing.Impl.RG
