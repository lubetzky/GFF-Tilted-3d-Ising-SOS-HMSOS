-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryBound
import TiltedIsing.Impl.RG.JetKernelOneStepHistoryAssignmentCount
import Mathlib.Tactic

/-! # Absolute Wick-history sum for the sampled subtraction -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The retained sampling part is absolutely summable over all rooted
positions and Wick histories. The same endpoint masses and shell
constants apply to every history, so the bound has the actual Wick
assignment count. The Gram scale can differ from the spatial scale (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistories_centeredSpatialSum_of_rows_and_moment
    (D : AdaptedInfraredCutoffData) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) {κ c₁ κGram sGram cGram cΓ : ℝ}
        {g : JetKernelOneStepPairingData D.shell.p},
        let s := infraredScale D.shell j
        SourceRGTreeRowControl g κ s c₁ →
        JetKernelTreeShellControl g κGram sGram cGram cΓ →
        κ ≤ κ₀ → sGram ≤ 1 →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
        (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
        (contracted : Fin (q + q + n)) (source : ℤ × ℤ) (slot : Fin n),
        a.owner contracted = root →
        (hslot : a.owner (Fin.natAdd (q + q) slot) = root) →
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
          let F (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
              (u : (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) :=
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
          Summable (fun u => ∑ h, F h u) ∧
            (∑' u, ∑ h, F h u) ≤
              (Nat.card (JetKernelOneStepAssignedWickTrees
                (fun v => Nat.card {j : Fin q ⊕ Fin q //
                  Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
                ((cΓ * sGram) ^ (q - r) * (C * (∏ i, N i) * (c₁ * s) ^ r)) := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, hsum⟩ := sourceRGRetainedHistory_centeredSpatialSum_of_rows_and_moment D
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro j κ c₁ κGram sGram cGram cΓ g s T S hκ hs r q n a root pivot contracted source slot hcontracted hslot
    Y X K M N charge A hM hMass F
  have hN (i : Fin (r + 1)) : 0 ≤ N i := by
    refine (tsum_nonneg (g := A i) ?_).trans (hMass i).2
    intro y
    unfold A
    split
    · exact mul_nonneg (mul_nonneg (hM i y) (Real.exp_nonneg _))
        (mul_nonneg T.scale_pos.le (norm_nonneg _))
    · exact mul_nonneg (hM i y) (Real.exp_nonneg _)
  apply jetKernelOneStep_history_spatial_sum_le_count a.blackVertex a.whiteVertex F
  · exact mul_nonneg (pow_nonneg (mul_nonneg S.gram_pos.le S.scale_pos.le) _)
      (mul_nonneg (mul_nonneg hC.le (Finset.prod_nonneg fun i _ => hN i))
        (pow_nonneg (mul_nonneg T.line_pos.le T.scale_pos.le) _))
  · intro h
    exact (hsum j T S hκ hs a h root pivot contracted hcontracted source slot hslot M N hM hMass).1
  · intro h
    have hlen : h.1.val.toList.length = r := by
      have hc := wickSpanningTrees_card h.1.property
      simp only [Fintype.card_fin] at hc
      rw [Finset.length_toList]
      omega
    have hh := (hsum j T S hκ hs a h root pivot contracted hcontracted source slot hslot M N hM hMass).2
    simpa only [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin, Nat.add_sub_cancel] using hh

/-- The retained sampling part is absolutely summable over all rooted
positions and Wick histories. The same endpoint masses and shell
constants apply to every history, so the bound has the actual Wick
assignment count (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistories_centeredSpatialSum_of_moment
    (D : AdaptedInfraredCutoffData) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) {κ c₁ cΓ : ℝ} {g : JetKernelOneStepPairingData D.shell.p},
        let s := infraredScale D.shell j
        JetKernelTreeShellControl g κ s c₁ cΓ → κ ≤ κ₀ → s ≤ 1 →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
        (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
        (contracted : Fin (q + q + n)) (source : ℤ × ℤ) (slot : Fin n),
        a.owner contracted = root →
        (hslot : a.owner (Fin.natAdd (q + q) slot) = root) →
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
          let F (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
              (u : (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) :=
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
          Summable (fun u => ∑ h, F h u) ∧
            (∑' u, ∑ h, F h u) ≤
              (Nat.card (JetKernelOneStepAssignedWickTrees
                (fun v => Nat.card {j : Fin q ⊕ Fin q //
                  Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
                ((cΓ * s) ^ (q - r) * (C * (∏ i, N i) * (c₁ * s) ^ r)) := by
  obtain ⟨C, κ₀, hC, hκ₀, hsum⟩ := sourceRGRetainedHistories_centeredSpatialSum_of_rows_and_moment D
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro j κ c₁ cΓ g s S hκ hs
  exact hsum j (S.sourceTreeRows hs) S hκ hs

end TiltedIsing.Impl.RG
