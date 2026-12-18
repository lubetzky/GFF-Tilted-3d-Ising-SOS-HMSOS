-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryBound
import Mathlib.Tactic

/-! # Summation over compatible centered source histories -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- For fixed pivots and a marked pair, the positive centered history
sum converges absolutely and is bounded by the actual Wick assignment
count. There are `r` physical tree rows and `q - r` residual pairs.
The Gram representation may use a separate numerical scale, so the
bound applies to the rescaled pairing at its original spatial scale
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCenteredHistories_spatialSum_of_markedMoment
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ κGram sGram cGram cΓ C b : ℝ}
    (S : SourceRGTreeRowControl g κ s c₁)
    (SGram : JetKernelTreeShellControl g κGram sGram cGram cΓ)
    (hGramScale : sGram ≤ 1) (hC : 0 ≤ C) (hb : 0 < b)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (j : Fin (r + 1)) → Fin (a.words j).length)
    (i l : Fin (a.words root).length) (source : ℤ × ℤ) (k : Fin n → ℂ)
    {B R L : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hk : ∀ t, ‖k t‖ ≤ B) (hBL : B ≤ L * s) (hRL : R ≤ L * s)
    (hD : SGram.HasDisplacementBound R) :
    let Y (j : Fin (r + 1)) := {y : Fin (a.words j).length → JetLeg × (ℤ × ℤ) //
      (y (pivot j)).2 = 0}
    let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    (∀ (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (y : (j : Fin (r + 1)) → Y j) (v : {j : Fin (r + 1) // j ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow g κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    ∀ (K : (j : Fin (r + 1)) → Y j → ℝ) (N : Fin (r + 1) → ℝ),
      let pos (yx : ((j : Fin (r + 1)) → Y j) × X) :=
        ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
          a root pivot).symm yx).val
      let A (j : Fin (r + 1)) (y : Y j) :=
        K j y * jetPositionWeight κ s (fun t => (y.val t).2)
      let M (y : Y root) := K root y *
        jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s
          (Fin.cons source (fun t => (y.val t).2))
      (∀ j y, 0 ≤ K j y) →
      (∀ j, j ≠ root → Summable (A j) ∧ (∑' y, A j y) ≤ N j) →
      Summable M → (∑' y, M y) ≤ N root →
      let F (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (yx : ((j : Fin (r + 1)) → Y j) × X) :=
        let z := pos yx
        let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) ((a.words root).get i)
        let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) ((a.words root).get l)
        let az := z ∘ sourceBlackBlock q n
        let dz := z ∘ sourceWhiteBlock q n
        let az' := sourceShellHistoryMoveSite az black source
        let dz' := sourceShellHistoryMoveSite dz white source
        let V : Matrix (Fin q) (Fin q) ℂ := fun f t => g.value (az f) (dz t)
        let V' : Matrix (Fin q) (Fin q) ℂ := fun f t => g.value (az' f) (dz' t)
        let phase := Complex.exp (Complex.I * (sourceRGMarkedRetainedAngle z
          ((a.words root).get i) ((a.words root).get l) source k : ℂ))
        jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2)) *
          ((s ^ 2) ^ r * ‖phase *
            sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V -
            sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V'‖) *
          ∏ j, K j (yx.1 j)
      Summable (fun yx => ∑ h, F h yx) ∧
        (∑' yx, ∑ h, F h yx) ≤
          (Nat.card (JetKernelOneStepAssignedWickTrees
            (fun v => Nat.card {j : Fin q ⊕ Fin q //
              Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
            ((cΓ * sGram) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) * (∏ j, N j) *
              (max C c₁ * s) ^ r)) := by
  classical
  intro Y X hrow K N pos A M hK hA hM hSum F
  let G := (cΓ * sGram) ^ (q - r)
  have hG : 0 ≤ G := pow_nonneg (mul_nonneg SGram.gram_pos.le SGram.scale_pos.le) _
  have hN (j : Fin (r + 1)) : 0 ≤ N j := by
    by_cases hj : j = root
    · subst j
      exact (tsum_nonneg fun y => mul_nonneg (hK root y) (Real.exp_nonneg _)).trans hSum
    · exact (tsum_nonneg fun y => mul_nonneg (hK j y) (Real.exp_nonneg _)).trans (hA j hj).2
  have hbound (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      Summable (F h) ∧ (∑' yx, F h yx) ≤
        G * ((4 * L + 2) * (2 / b ^ 2) * (∏ j, N j) * (max C c₁ * s) ^ r) := by
    have hlen : h.1.val.toList.length = r := by
      have hc := wickSpanningTrees_card h.1.property
      simp only [Fintype.card_fin] at hc
      rw [Finset.length_toList]
      omega
    have hgram (yx : ((j : Fin (r + 1)) → Y j) × X) :
        sourceShellHistoryGramBudget sGram cΓ (pos yx ∘ sourceBlackBlock q n)
          (pos yx ∘ sourceWhiteBlock q n) h.2.val ≤ G := by
      unfold sourceShellHistoryGramBudget
      calc
        _ ≤ (cΓ * sGram) ^ (q - h.1.val.toList.length) :=
          mul_le_of_le_one_right (pow_nonneg (mul_nonneg SGram.gram_pos.le SGram.scale_pos.le) _)
            (pow_le_one₀ SGram.scale_pos.le hGramScale)
        _ = G := congrArg (fun m : ℕ => (cΓ * sGram) ^ (q - m)) hlen
    have hr := sourceRGCenteredHistory_spatialSum_of_markedMoment S SGram hC hb a h root pivot
      i l source k hB hR hL hG hk hBL hRL hD (hrow h) K N hK hA hM hSum
      (fun yx _ => hgram yx)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin, Nat.add_sub_cancel] using hr
  apply jetKernelOneStep_history_spatial_sum_le_count a.blackVertex a.whiteVertex F
  · exact mul_nonneg hG (mul_nonneg
      (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (Finset.prod_nonneg fun j _ => hN j))
      (pow_nonneg (mul_nonneg (le_trans hC (le_max_left _ _)) S.scale_pos.le) _))
  · exact fun h => (hbound h).1
  · exact fun h => (hbound h).2

end TiltedIsing.Impl.RG
