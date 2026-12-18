-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRetainedWords
import Mathlib.Tactic

/-! # From rooted histories to the retained cutoff-correction kernel -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- An outgoing word, its complete internal positions, and its compatible
history, all on the pinned carrier of the correction estimate. -/
abbrev CorrectionRootedHistories
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q + q + n)) (pin : Fin n) (m : ℕ) :=
  CorrectionCompleteWord q pin m × JetKernelOneStepWickHistories a.blackVertex a.whiteVertex

/-- The rooted absolute row with the outgoing field factorial and all
outgoing jet powers. The source argument of each endpoint is evaluated
at its original ordered offsets. -/
@[expose] noncomputable def correctionRootedHistoryMass
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q + q + n))
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : (Fin m → Pt) → (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (κ s : ℝ) (pin : Fin n) (u : CorrectionRootedHistories a pin m) : ℝ :=
  let z := (correctionCompleteWordEquiv q pin m).symm u.1
  correctionRetainedWordWeight κ s z.1 *
    ‖correctionRetainedHistoryRow a g (K z.1.2) (Prod.fst ∘ z.1.1.val)
      (Prod.snd ∘ z.1.1.val) (z.2,u.2)‖

private theorem correctionRetainedWordWeight_pos
    {n m : ℕ} {pin : Fin n} (κ : ℝ) {s : ℝ} (hs : 0 < s) (z : CorrectionRetainedWord pin m) :
    0 < correctionRetainedWordWeight κ s z := by
  unfold correctionRetainedWordWeight
  positivity

private theorem correction_perm_sign_norm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
  rcases Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit with h | h
  · rw [show (Equiv.Perm.sign σ : ℂ) = (1 : ℤ) by exact_mod_cast h]
    norm_num
  · rw [show (Equiv.Perm.sign σ : ℂ) = (-1 : ℤ) by exact_mod_cast h]
    norm_num

/-- For a given selection and colour datum the retained alternating
kernel is summable in the relative fields and source offsets. The
normalized permutation average preserves the common rooted-history
majorant, including the output factorial. -/
theorem correctionAlternatingContraction_relativeMass_le_of_rootedHistories
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : (Fin m → Pt) → (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (κ : ℝ) {s : ℝ} (hs : 0 < s) (pin : Fin n) (B : ℝ)
    (h : ∀ j : Fin n, Summable (correctionRootedHistoryMass a g K κ s j) ∧
      (∑' u, correctionRootedHistoryMass a g K κ s j u) ≤ B) :
    let row (z : CorrectionRetainedWord pin m) :=
      correctionRetainedWordWeight κ s z *
        ‖jetKernelOneStepAlternatingContraction a g (K z.2)
          (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)‖
    Summable row ∧ (∑' z, row z) ≤ B := by
  intro row
  let Z := CorrectionRetainedWord pin m
  let J := (Fin (q+q) → JetLeg × Pt) × JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
  let R (σ : Equiv.Perm (Fin n)) (z : Z) (j : J) :=
    correctionRetainedHistoryRow a g (K z.2) ((Prod.fst ∘ z.1.val) ∘ σ)
      ((Prod.snd ∘ z.1.val) ∘ σ) j
  let mass (σ : Equiv.Perm (Fin n)) (u : Z × J) :=
    correctionRetainedWordWeight κ s u.1 * ‖R σ u.1 u.2‖
  have hMass (σ : Equiv.Perm (Fin n)) : Summable (mass σ) ∧ (∑' u, mass σ u) ≤ B := by
    let k := σ.symm pin
    let e : Z × J ≃ CorrectionRootedHistories a k m :=
      (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr
        ((Equiv.prodCongr (correctionRetainedWordPerm pin m σ) (Equiv.refl _)).trans
          (correctionCompleteWordEquiv q k m)) (Equiv.refl _))
    have hEq (u : Z × J) : mass σ u = correctionRootedHistoryMass a g K κ s k (e u) := by
      have he : (correctionCompleteWordEquiv q k m).symm (e u).1 =
          (correctionRetainedWordPerm pin m σ u.1, u.2.1) :=
        (correctionCompleteWordEquiv q k m).symm_apply_apply _
      have hj : (e u).2 = u.2.2 := rfl
      unfold correctionRootedHistoryMass
      dsimp only
      rw [he, hj, correctionRetainedWordWeight_perm]
      rfl
    rw [show mass σ = correctionRootedHistoryMass a g K κ s k ∘ e from funext hEq]
    exact ⟨e.summable_iff.mpr (h k).1, (e.tsum_eq _).le.trans (h k).2⟩
  have hn (z : Z) : 0 < correctionRetainedWordWeight κ s z :=
    correctionRetainedWordWeight_pos κ hs z
  have hm (σ : Equiv.Perm (Fin n)) (u : Z × J) : 0 ≤ mass σ u :=
    mul_nonneg (hn u.1).le (norm_nonneg _)
  let M (σ : Equiv.Perm (Fin n)) (z : Z) := ∑' j : J, mass σ (z,j)
  have hM (σ : Equiv.Perm (Fin n)) :=
    (summable_prod_of_nonneg (hm σ)).mp (hMass σ).1
  let D (z : Z) := (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), M σ z
  have hD : Summable D :=
    (summable_sum (s := Finset.univ) (fun σ _ => (hM σ).2)).mul_left _
  have hbound (z : Z) : row z ≤ D z := by
    have hsum (σ : Equiv.Perm (Fin n)) : Summable fun j : J => ‖R σ z j‖ :=
      (summable_mul_left_iff (hn z).ne').mp ((hM σ).1 z)
    have hval (σ : Equiv.Perm (Fin n)) :
        ‖jetKernelOneStepNormalizedContraction a g (K z.2)
          ((Prod.fst ∘ z.1.val) ∘ σ) ((Prod.snd ∘ z.1.val) ∘ σ)‖ ≤ ∑' j, ‖R σ z j‖ := by
      rw [← (correctionRetainedHistoryRows_hasSum_of_summable
        a heven g (K z.2) _ _ (hsum σ)).tsum_eq]
      exact norm_tsum_le_tsum_norm (hsum σ)
    unfold row D jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    simp only [M, mass, tsum_mul_left, ← Finset.mul_sum]
    calc
      _ = (n.factorial : ℝ)⁻¹ * (correctionRetainedWordWeight κ s z *
          ‖∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
            jetKernelOneStepNormalizedContraction a g (K z.2)
              ((Prod.fst ∘ z.1.val) ∘ σ) ((Prod.snd ∘ z.1.val) ∘ σ)‖) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (hn z).le
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro σ _
        simpa only [norm_mul, correction_perm_sign_norm, one_mul] using hval σ
  have hRow := hD.of_nonneg_of_le (fun z => mul_nonneg (hn z).le (norm_nonneg _)) hbound
  refine ⟨hRow, (hRow.tsum_le_tsum hbound hD).trans ?_⟩
  unfold D
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun σ _ => (hM σ).2)]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin n), B := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro σ _
      rw [← (hMass σ).1.tsum_prod]
      exact (hMass σ).2
    _ = B := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end TiltedIsing.Impl.RG.Packet3

