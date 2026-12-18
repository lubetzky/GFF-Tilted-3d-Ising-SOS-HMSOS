-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthCountedSeries

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchActivity

/-! # Count covariance births in normalized child mass units -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private noncomputable def covarianceLabelDensity (b s : ℝ) (o : ℕ)
    (B : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal) :
    (f : ℕ) → (Fin f → JetLeg) → ℝ
  | 0 | 1 => fun _ => 0
  | n + 2 => fun l => (B n l).toReal / (sineBranchDegreeWeight b s (n + 2) * s ^ o)

private theorem covarianceLabelDensity_nonneg (b s : ℝ) (o : ℕ)
    (B : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    (hb : 0 < b) (hs : 0 < s) :
    ∀ f l, 0 ≤ covarianceLabelDensity b s o B f l
  | 0, _ | 1, _ => le_rfl
  | _ + 2, _ => div_nonneg ENNReal.toReal_nonneg (mul_nonneg
      (by unfold sineBranchDegreeWeight; positivity) (pow_nonneg hs.le _))

private theorem covarianceLabelDensity_cancel (b s : ℝ) (o : ℕ)
    (B : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    (hb : 0 < b) (hs : 0 < s) (n : ℕ) (l : Fin (n + 2) → JetLeg) :
    sineBranchDegreeWeight b s (n + 2) * (s ^ o * covarianceLabelDensity b s o B (n + 2) l) =
      (B n l).toReal := by
  have h : sineBranchDegreeWeight b s (n + 2) * s ^ o ≠ 0 := by
    unfold sineBranchDegreeWeight
    positivity
  rw [← mul_assoc]
  exact mul_div_cancel₀ _ h

private theorem covarianceLabelDensity_activity (b s : ℝ) (o : ℕ)
    (B : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    (hb : 0 < b) (hs : 0 < s) (hB : ∀ n l, B n l < ⊤) :
    wickSineLabelActivity b s (fun f l => s ^ o * covarianceLabelDensity b s o B f l) =
      ∑' n, ∑ l, B n l := by
  rw [wickSineLabelActivity_eq_degreeWeights_of_nonneg _ _ _ hb hs
    (fun f l => mul_nonneg (pow_nonneg hs.le _)
      (covarianceLabelDensity_nonneg b s o B hb hs f l))]
  apply tsum_congr
  intro n
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro l _
    rw [covarianceLabelDensity_cancel b s o B hb hs, ENNReal.ofReal_toReal (hB n l).ne]
  · intro l _
    rw [covarianceLabelDensity_cancel b s o B hb hs]
    exact ENNReal.toReal_nonneg

/-- Apply the counted covariance series directly to complete normalized
label slices. The change of units divides only by the positive field and
scale weights, so the same bound holds when the required activity is zero. -/
theorem item5_covarianceBirth_countedSeries_of_massSlices
    {b cΓ : ℝ} (hb : 0 < b) (hΓ : 0 < cΓ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : SourceWord) (s c₁ δ : ℝ) (G Q d : ENNReal),
      0 < s → 0 ≤ c₁ → 0 ≤ δ → δ ≤ 1 → c₁ / cΓ * δ ≤ 1 → G < ⊤ → Q < ⊤ →
      ∀ (B : (r : ℕ) → (Fin e.length → Fin (r + 2)) → Fin (r + 2) →
          (i : Fin (r + 2)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal),
      (∀ r owner p i, (∑' n, ∑ l, B r owner p i n l) ≤
        (if i = p then Q else if (subword e owner i).length = 0 then ENNReal.ofReal δ else 1) *
          G ^ (subword e owner i).length) →
      let a := 1 / Real.sqrt (2 * (95 / 96 : ℝ))
      let θ := Real.sqrt ((97 / 96 : ℝ) / (95 / 96)) * (Real.sqrt cΓ / b)
      let lam := c₁ / cΓ
      let alloc {r : ℕ} (owner : Fin e.length → Fin (r + 2)) :=
        ENNReal.ofReal (((2 : ℝ) ^ e.length)⁻¹ *
          ((e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)))
      (∑' r : ℕ, ∑ p : Fin (r + 2), ∑ owner : Fin e.length → Fin (r + 2),
        ∑' W : JetKernelOneStepColorDatum (r + 2), if r + 1 ≤ W.pairs then
          d * (alloc owner * (ENNReal.ofReal
            (((r + 1 + (W.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) * sineBranchWeight W a θ lam) *
              ∏ i, ∑ l, if jetKernelOneStepWordColorMask (W.color i) l then
                B r owner p i (W.degree i) l else 0))
          else 0) ≤
        Q * d * (G ^ e.length *
          (ENNReal.ofReal (C * (max 1 lam) ^ e.length) *
            ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (e.length + 1) * (1 / 2 : ℝ) ^ r))) := by
  obtain ⟨C, hC, hcount⟩ := item5_covarianceBirth_countedSeries hb hΓ hdegree
  refine ⟨C, hC, ?_⟩
  intro e s c₁ δ G Q d hs h₁ hδ hδ₁ hsmall hG hQ B hB a θ lam alloc
  let nsrc {r : ℕ} (owner : Fin e.length → Fin (r + 2)) i := (subword e owner i).length
  let A r owner p i := covarianceLabelDensity b s (nsrc owner i) (B r owner p i)
  have hfinite r owner p i n l : B r owner p i n l < ⊤ := by
    refine ((Finset.single_le_sum (f := B r owner p i n) (fun _ _ => zero_le)
      (Finset.mem_univ l)).trans ((ENNReal.le_tsum n).trans (hB r owner p i))).trans_lt ?_
    refine ENNReal.mul_lt_top ?_ (ENNReal.pow_lt_top hG)
    split_ifs <;> first | exact hQ | exact ENNReal.one_lt_top | exact ENNReal.ofReal_lt_top
  have hA r owner p i f l : 0 ≤ A r owner p i f l :=
    covarianceLabelDensity_nonneg b s (nsrc owner i) (B r owner p i) hb hs f l
  have hC' := hcount e s c₁ δ G Q d hs h₁ hδ hδ₁ hsmall hG hQ A hA (by
    intro r owner p i
    rw [covarianceLabelDensity_activity b s (nsrc owner i) _ hb hs (hfinite r owner p i)]
    exact hB r owner p i)
  refine le_trans (le_of_eq ?_) hC'
  apply tsum_congr
  intro r
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro owner _
  apply tsum_congr
  intro W
  by_cases hW : r + 1 ≤ W.pairs
  · simp only [hW, ite_true]
    congr 2
    have hweight : 0 ≤ ((r + 1 + (W.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) *
        sineBranchWeight W a θ lam := by
      have ha : 0 ≤ a := by unfold a; positivity
      have hθ : 0 ≤ θ := by unfold θ; positivity
      have hlam : 0 ≤ lam := div_nonneg h₁ hΓ.le
      unfold sineBranchWeight
      positivity
    rw [ENNReal.ofReal_mul hweight]
    congr 1
    let V (i : Fin (r + 2)) (l : Fin (W.degree i + 2) → JetLeg) :=
      if jetKernelOneStepWordColorMask (W.color i) l then
        sineBranchDegreeWeight b s (W.degree i + 2) *
          (s ^ (nsrc owner i) * A r owner p i (W.degree i + 2) l) else 0
    have hV (i : Fin (r + 2)) (l : Fin (W.degree i + 2) → JetLeg) : 0 ≤ V i l := by
      unfold V
      split_ifs
      · rw [covarianceLabelDensity_cancel b s (nsrc owner i) _ hb hs]
        exact ENNReal.toReal_nonneg
      · exact le_rfl
    change _ = ENNReal.ofReal (∏ i, ∑ l, V i l)
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Finset.sum_nonneg fun l _ => hV i l)]
    apply Finset.prod_congr rfl
    intro i _
    rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => hV i l)]
    apply Finset.sum_congr rfl
    intro l _
    unfold V
    split_ifs
    · rw [covarianceLabelDensity_cancel b s (nsrc owner i) _ hb hs,
        ENNReal.ofReal_toReal (hfinite r owner p i _ l).ne]
    · exact ENNReal.ofReal_zero.symm
  · simp only [hW, ite_false]

end TiltedIsing.Impl.RG.Packet3
