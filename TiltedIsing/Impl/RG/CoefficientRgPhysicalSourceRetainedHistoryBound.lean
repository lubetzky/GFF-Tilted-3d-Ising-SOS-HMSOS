-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryGram
import Mathlib.Tactic

/-! # Absolute fixed-history bound for the sampled subtraction -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The signed centered contraction times the retained sampling difference
is summable in both the sampled and integrated positions. The residual
Gram factor multiplies the product of ordinary endpoint masses and the
single marked first moment. The parent rows and the residual Gram
vectors can use distinct numerical scales (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_centeredSpatialSum_of_rows_and_moment
    (D : AdaptedInfraredCutoffData) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) {κ c₁ κGram sGram cGram cΓ : ℝ}
        {g : JetKernelOneStepPairingData D.shell.p},
        let s := infraredScale D.shell j
        SourceRGTreeRowControl g κ s c₁ →
        JetKernelTreeShellControl g κGram sGram cGram cΓ →
        κ ≤ κ₀ → sGram ≤ 1 →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
        (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
        (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
        (contracted : Fin (q + q + n)) (_hcontracted : a.owner contracted = root)
        (source : ℤ × ℤ) (slot : Fin n)
        (hslot : a.owner (Fin.natAdd (q + q) slot) = root),
        let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
          (y (pivot i)).2 = 0}
        let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
        let K (z : ℤ × ℤ) :=
          shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement z)
        ∀ (M : (i : Fin (r + 1)) → Y i → ℝ) (N : Fin (r + 1) → ℝ),
          let charge (y : Y root) := s *
            ‖rgIntegerDisplacement ((y.val (Fin.cast (congrArg (fun i => (a.words i).length) hslot)
              (a.wordSlot (Fin.natAdd (q + q) slot)))).2 - source)‖
          let A (i : Fin (r + 1)) (y : Y i) :=
            if hi : i = root then
              (M i y * jetPositionWeight κ s (Fin.cons source (fun l => (y.val l).2))) *
                charge (hi ▸ y)
            else M i y * jetPositionWeight κ s (fun l => (y.val l).2)
          (∀ i y, 0 ≤ M i y) →
          (∀ i, Summable (A i) ∧ (∑' y, A i y) ≤ N i) →
          let F (u : (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) :=
            let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
              a root pivot).symm u.1).val
            let y (l : Fin n) := (z (Fin.natAdd (q + q) l)).2
            let z' := Function.update z contracted ((z contracted).1, source)
            let V : Matrix (Fin q) (Fin q) ℂ := fun k v =>
              g.value (z' (sourceBlackBlock q n k)) (z' (sourceWhiteBlock q n v))
            (jetPositionWeight κ s (Fin.cons source (Function.update y slot u.2)) *
              ‖K (y slot - u.2) - K (source - u.2)‖) *
              ((s ^ 2) ^ r *
                ‖sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V‖) *
              ∏ i, M i (u.1.1 i)
          Summable F ∧ (∑' u, F u) ≤
            (cΓ * sGram) ^ (q - h.1.val.toList.length) *
              (C * (∏ i, N i) * ∏ _i : {i : Fin (r + 1) // i ≠ root}, (c₁ * s)) := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, hsum⟩ := sourceRGRetainedHistory_spatialSum_of_moment D
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro j κ c₁ κGram sGram cGram cΓ g s T S hκ hs r q n a h root pivot contracted hcontracted source slot hslot
    Y X K M N charge A hM hMass F
  obtain ⟨moved, hm⟩ := sourceRGRetainedHistory_exists_selectedMove a h root contracted
  have hmove := fun z => sourceRGRetainedHistory_centeredValue_le_of_gram
    (s := s) S a h root contracted hcontracted z source moved hm
  have hsample := hsum j T hκ a h root pivot moved source slot hslot
    (hmove (fun _ => ((0, JetMultiIndex.zero), 0))).1 M N hM hMass
  obtain ⟨hB, hBsum⟩ := hsample
  let G := (cΓ * sGram) ^ (q - h.1.val.toList.length)
  have hG : 0 ≤ G := pow_nonneg (mul_nonneg S.gram_pos.le S.scale_pos.le) _
  have hpoint (u : (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) :
      0 ≤ F u := by
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (mul_nonneg (pow_nonneg (sq_nonneg _) _) (norm_nonneg _)))
      (Finset.prod_nonneg fun i _ => hM i (u.1.1 i))
  let B (u : (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) :=
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm u.1).val
    let y (l : Fin n) := (z (Fin.natAdd (q + q) l)).2
    let b i := jetKernelOneStepParentBlackSlot a h root i
    let w i := jetKernelOneStepParentWhiteSlot a h root i
    let childBlack i := a.owner (b i) = i.val
    let l i := ((z (b i)).1, if moved = some i ∧ ¬ childBlack i then source else (z (b i)).2)
    let m i := ((z (w i)).1, if moved = some i ∧ childBlack i then source else (z (w i)).2)
    (jetPositionWeight κ s (Fin.cons source (Function.update y slot u.2)) *
      ‖K (y slot - u.2) - K (source - u.2)‖) *
      (∏ i, s ^ 2 * ‖g.value (l i) (m i)‖) * ∏ i, M i (u.1.1 i)
  change Summable B at hB
  change (∑' u, B u) ≤ _ at hBsum
  have hmajor := hB.mul_left G
  have hle (u : (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) : F u ≤ G * B u := by
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm u.1).val
    have hgram : sourceShellHistoryGramBudget sGram cΓ (z ∘ sourceBlackBlock q n)
        (z ∘ sourceWhiteBlock q n) h.2.val ≤ G := by
      unfold sourceShellHistoryGramBudget
      exact mul_le_of_le_one_right hG (pow_le_one₀ S.scale_pos.le hs)
    have hbound := (hmove z).2
    have h := hbound.trans (mul_le_mul_of_nonneg_left hgram
      (Finset.prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)))
    dsimp only [F, B]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
      (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)))
      (Finset.prod_nonneg fun i _ => hM i (u.1.1 i))).trans_eq ?_
    simp only [jetPositionWeight, z]
    ring
  have hF : Summable F := hmajor.of_nonneg_of_le hpoint hle
  refine ⟨hF, (hF.tsum_le_tsum hle hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hBsum hG

/-- The signed centered contraction times the retained sampling difference
is summable in both the sampled and integrated positions. The residual
Gram factor multiplies the product of ordinary endpoint masses and the
single marked first moment (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_centeredSpatialSum_of_moment
    (D : AdaptedInfraredCutoffData) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) {κ c₁ cΓ : ℝ} {g : JetKernelOneStepPairingData D.shell.p},
        let s := infraredScale D.shell j
        JetKernelTreeShellControl g κ s c₁ cΓ → κ ≤ κ₀ → s ≤ 1 →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
        (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
        (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
        (contracted : Fin (q + q + n)) (_hcontracted : a.owner contracted = root)
        (source : ℤ × ℤ) (slot : Fin n)
        (hslot : a.owner (Fin.natAdd (q + q) slot) = root),
        let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
          (y (pivot i)).2 = 0}
        let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
        let K (z : ℤ × ℤ) :=
          shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement z)
        ∀ (M : (i : Fin (r + 1)) → Y i → ℝ) (N : Fin (r + 1) → ℝ),
          let charge (y : Y root) := s *
            ‖rgIntegerDisplacement ((y.val (Fin.cast (congrArg (fun i => (a.words i).length) hslot)
              (a.wordSlot (Fin.natAdd (q + q) slot)))).2 - source)‖
          let A (i : Fin (r + 1)) (y : Y i) :=
            if hi : i = root then
              (M i y * jetPositionWeight κ s (Fin.cons source (fun l => (y.val l).2))) *
                charge (hi ▸ y)
            else M i y * jetPositionWeight κ s (fun l => (y.val l).2)
          (∀ i y, 0 ≤ M i y) →
          (∀ i, Summable (A i) ∧ (∑' y, A i y) ≤ N i) →
          let F (u : (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) :=
            let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
              a root pivot).symm u.1).val
            let y (l : Fin n) := (z (Fin.natAdd (q + q) l)).2
            let z' := Function.update z contracted ((z contracted).1, source)
            let V : Matrix (Fin q) (Fin q) ℂ := fun k v =>
              g.value (z' (sourceBlackBlock q n k)) (z' (sourceWhiteBlock q n v))
            (jetPositionWeight κ s (Fin.cons source (Function.update y slot u.2)) *
              ‖K (y slot - u.2) - K (source - u.2)‖) *
              ((s ^ 2) ^ r *
                ‖sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V‖) *
              ∏ i, M i (u.1.1 i)
          Summable F ∧ (∑' u, F u) ≤
            (cΓ * s) ^ (q - h.1.val.toList.length) *
              (C * (∏ i, N i) * ∏ _i : {i : Fin (r + 1) // i ≠ root}, (c₁ * s)) := by
  obtain ⟨C, κ₀, hC, hκ₀, hsum⟩ := sourceRGRetainedHistory_centeredSpatialSum_of_rows_and_moment D
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro j κ c₁ cΓ g s S hκ hs
  exact hsum j (S.sourceTreeRows hs) S hκ hs

end TiltedIsing.Impl.RG
