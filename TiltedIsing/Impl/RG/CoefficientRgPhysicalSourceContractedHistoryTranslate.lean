-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredReindex
import Mathlib.Tactic

/-! # Translation of the signed contracted Wick difference -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The difference of the two Wick values at zero retained momenta.
Optional contracted indices are those obtained from the marked pair
by restriction to the black and white blocks (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] noncomputable def sourceRGContractedHistoryDifference
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (g : JetKernelOneStepPairingData p)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (black white : Option (Fin q)) (source : ℤ × ℤ) : ℂ :=
  let b := z ∘ sourceBlackBlock q n
  let w := z ∘ sourceWhiteBlock q n
  let b' := sourceShellHistoryMoveSite b black source
  let w' := sourceShellHistoryMoveSite w white source
  let value (B W : Fin q → JetLeg × (ℤ × ℤ)) :=
    sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val
      (fun i l => g.value (B i) (W l))
  value b w - value b' w'

/-- The signed contracted difference of a fixed Wick history is invariant
under a joint shift of the source and occurrence positions. This identity
applies before taking the absolute value or summing histories, in both
the zero-retained and one-retained sectors (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGContractedHistoryDifference_translate
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (g : JetKernelOneStepPairingData p)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (black white : Option (Fin q)) (source shift : ℤ × ℤ) :
    sourceRGContractedHistoryDifference g a h (configTranslate z shift)
      black white (source + shift) =
      sourceRGContractedHistoryDifference g a h z black white source := by
  let b := z ∘ sourceBlackBlock q n
  let w := z ∘ sourceWhiteBlock q n
  have hb : configTranslate z shift ∘ sourceBlackBlock q n = configTranslate b shift := rfl
  have hw : configTranslate z shift ∘ sourceWhiteBlock q n = configTranslate w shift := rfl
  have hV (B W : Fin q → JetLeg × (ℤ × ℤ)) :
      (fun i l => g.value (configTranslate B shift i) (configTranslate W shift l)) =
        fun i l => g.value (B i) (W l) := by
    funext i l
    exact g.translate shift (B i) (W l)
  simp only [sourceRGContractedHistoryDifference, hb, hw, sourceShellHistoryMoveSite_translate, hV, b, w]

/-- The contracted Wick mass at source zero reindexes into the same
relative pivot slices as the sampled term. The signed difference is
formed before taking its norm. The remaining inverse area equals the
product of the inverse areas at the inputs times the tree area
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGContractedHistoryDifference_reindexPivot
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (g : JetKernelOneStepPairingData p)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (j : Fin (r + 1)) → Fin (a.words j).length)
    (black white : Option (Fin q)) (κ : ℝ) {s : ℝ} (hs : 0 < s)
    (K : (j : Fin (r + 1)) → (Fin (a.words j).length → JetLeg) →
      (Fin (a.words j).length → ℤ × ℤ) → ℂ)
    (hK : ∀ j, j ≠ root → ∀ α x t, ‖K j α (fun f => x f + t)‖ = ‖K j α x‖)
    (t : ℤ × ℤ)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0}) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y, x)).val
    let Q (u : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (source : ℤ × ℤ) :=
      jetPositionWeight κ s (Fin.cons source (fun f => (u (sourceRetainedBlock q n f)).2)) *
        ‖sourceRGContractedHistoryDifference g a h u black white source‖
    let Kt j :=
      (s ^ 2)⁻¹ * ‖K j (fun f => ((y j).val f).1)
        (fun f => ((y j).val f).2 + if j = root then t else 0)‖
    (s ^ 2)⁻¹ * Q (configTranslate z t) 0 *
        ‖jetKernelOneStepInputProduct a K (configTranslate z t)‖ =
      Q z (-t) * (s ^ 2) ^ r * ∏ j, Kt j := by
  classical
  intro z Q Kt
  have hshift : Q (configTranslate z t) 0 = Q z (-t) := by
    have hdiff := sourceRGContractedHistoryDifference_translate g a h z black white (-t) t
    rw [neg_add_cancel] at hdiff
    have hsites :
        Fin.cons (0 : ℤ × ℤ) (fun f => (configTranslate z t (sourceRetainedBlock q n f)).2) =
          fun j => (Fin.cons (-t) (fun f => (z (sourceRetainedBlock q n f)).2) :
            Fin (n + 1) → ℤ × ℤ) j + t := by
      funext j
      refine Fin.cases ?_ (fun f => by simp [configTranslate]) j
      exact (neg_add_cancel t).symm
    dsimp only [Q]
    rw [hdiff, hsites, jetPositionWeight, jetPositionDiameter_translate]
    rfl
  let K₀ (j : Fin (r + 1)) :=
    ‖K j (fun f => ((y j).val f).1)
      (fun f => ((y j).val f).2 + if j = root then t else 0)‖
  have hinput : ‖jetKernelOneStepInputProduct a K (configTranslate z t)‖ = ∏ j, K₀ j := by
    simp only [jetKernelOneStepInputProduct, norm_prod]
    apply Finset.prod_congr rfl
    intro j _
    have hz (f : Fin (a.words j).length) :
        z ((a.words j).get f) = (((y j).val f).1, ((y j).val f).2 + x.val j) :=
      jetKernelOneStepSpatialEquiv_symm_word a root pivot y x j f
    simp only [configTranslate, hz, K₀]
    by_cases hj : j = root
    · subst j
      simp only [x.property, add_zero, ite_true]
    · simp only [ite_eq_right hj, add_zero, add_assoc]
      exact hK j hj _ _ _
  rw [hshift, hinput]
  change _ = Q z (-t) * (s ^ 2) ^ r * ∏ j, (s ^ 2)⁻¹ * K₀ j
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hscale : (s ^ 2) ^ r * (s ^ 2)⁻¹ ^ (r + 1) = (s ^ 2)⁻¹ := by
    rw [pow_succ ((s ^ 2)⁻¹) r, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_pow, one_mul]
  calc
    _ = Q z (-t) * (∏ j, K₀ j) * (s ^ 2)⁻¹ := by ring
    _ = Q z (-t) * (∏ j, K₀ j) * ((s ^ 2) ^ r * (s ^ 2)⁻¹ ^ (r + 1)) :=
      congrArg (fun v : ℝ => Q z (-t) * (∏ j, K₀ j) * v) hscale.symm
    _ = _ := by ring

end TiltedIsing.Impl.RG
