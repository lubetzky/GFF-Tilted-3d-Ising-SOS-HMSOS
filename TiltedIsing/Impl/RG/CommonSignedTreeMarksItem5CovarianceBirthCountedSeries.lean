-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthColorCount
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthAllocationSeries

import Mathlib.Tactic

/-! # Sum the marked covariance color count over arities and allocations -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_covarianceBirth_prod_activity {r : ℕ} (e : SourceWord)
    (owner : Fin e.length → Fin (r + 2)) (p : Fin (r + 2)) (δ G Q : ENNReal) :
    let N := (Finset.univ.filter fun i => i ≠ p ∧ (subword e owner i).length = 0).card
    (∏ i, (if i = p then Q else if (subword e owner i).length = 0 then δ else 1) *
        G ^ (subword e owner i).length) = Q * G ^ e.length * δ ^ N := by
  intro N
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, item5_sum_subword_length]
  let U : Finset (Fin (r + 2)) := Finset.univ.erase p
  have hN : (U.filter fun i => (subword e owner i).length = 0).card = N := by
    congr 1
    ext i
    simp only [U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p)]
  have hU : (∏ i ∈ U, if i = p then Q else if (subword e owner i).length = 0 then δ else 1) =
      ∏ i ∈ U, if (subword e owner i).length = 0 then δ else 1 :=
    Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
  rw [show Finset.univ.erase p = U from rfl, hU, ← Finset.prod_filter, Finset.prod_const, hN,
    ite_eq_left rfl]
  ac_rfl

/-- The positive counted line and cofactor births are summable over the
original ordered allocations, tag providers and arities. The child input
here is the allocated label activity at the incoming scale. The outgoing
growth, interaction activity and relative covariance change occur once. -/
theorem item5_covarianceBirth_countedSeries
    {b cΓ : ℝ} (hb : 0 < b) (hΓ : 0 < cΓ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : SourceWord) (s c₁ δ : ℝ) (G Q d : ENNReal),
      0 < s → 0 ≤ c₁ → 0 ≤ δ → δ ≤ 1 → c₁ / cΓ * δ ≤ 1 → G < ⊤ → Q < ⊤ →
      ∀ (A : (r : ℕ) → (Fin e.length → Fin (r + 2)) → Fin (r + 2) →
        (i : Fin (r + 2)) → (f : ℕ) → (Fin f → JetLeg) → ℝ),
      (∀ r owner p i f l, 0 ≤ A r owner p i f l) →
      let B (r) (owner : Fin e.length → Fin (r + 2)) (p i : Fin (r + 2)) (f) (l : Fin f → JetLeg) :=
        s ^ (subword e owner i).length * A r owner p i f l
      (∀ r owner p i, wickSineLabelActivity b s (B r owner p i) ≤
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
          d * (alloc owner * ENNReal.ofReal
            (((r + 1 + (W.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) * sineBranchWeight W a θ lam *
              ∏ i, ∑ l, if jetKernelOneStepWordColorMask (W.color i) l then
                sineBranchDegreeWeight b s (W.degree i + 2) * B r owner p i (W.degree i + 2) l else 0))
          else 0) ≤
        Q * d * (G ^ e.length *
          (ENNReal.ofReal (C * (max 1 lam) ^ e.length) *
            ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (e.length + 1) * (1 / 2 : ℝ) ^ r))) := by
  obtain ⟨C, hC, hcount⟩ := item5_covarianceBirth_colorCount hb hΓ hdegree
  refine ⟨C, hC, ?_⟩
  intro e s c₁ δ G Q d hs h₁ hδ hδ₁ hsmall hG hQ A hA B hB a θ lam alloc
  let N (r : ℕ) (owner : Fin e.length → Fin (r + 2)) (p : Fin (r + 2)) :=
    (Finset.univ.filter fun i => i ≠ p ∧ (subword e owner i).length = 0).card
  let T (r : ℕ) (owner : Fin e.length → Fin (r + 2)) :=
    (e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)
  let v (r : ℕ) (owner : Fin e.length → Fin (r + 2)) (p : Fin (r + 2)) :=
    ENNReal.ofReal ((1 / 2 : ℝ) ^ r * lam ^ (r + 1) * T r owner * δ ^ N r owner p)
  have hfinite (r owner p i) : wickSineLabelActivity b s (B r owner p i) < ⊤ := by
    refine (hB r owner p i).trans_lt (ENNReal.mul_lt_top ?_ ?_)
    · split_ifs <;> first | exact hQ | exact ENNReal.ofReal_lt_top | exact ENNReal.one_lt_top
    · generalize (subword e owner i).length = n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        exact ENNReal.mul_lt_top ih hG
  have hprod (r owner p) :
      (∏ i, wickSineLabelActivity b s (B r owner p i)) ≤ Q * G ^ e.length * ENNReal.ofReal δ ^ N r owner p :=
    (Finset.prod_le_prod fun i _ => hB r owner p i).trans_eq
      (item5_covarianceBirth_prod_activity e owner p (ENNReal.ofReal δ) G Q)
  have hrate (r : ℕ) :
      4 / (((r + 2 : ℕ) : ℝ) * (r + 2 - 1 : ℕ)) *
          lam ^ (r + 2 - 1) * (1 / 2 : ℝ) ^ (r + 2) ≤
        (1 / 2 : ℝ) ^ r * lam ^ (r + 1) := by
    have hden : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ) := by
      have h₁' : (1 : ℝ) ≤ (r + 2 : ℕ) := by exact_mod_cast (show 1 ≤ r + 2 by omega)
      have h₂' : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast (show 1 ≤ r + 1 by omega)
      simpa using mul_le_mul h₁' h₂' zero_le_one (zero_le_one.trans h₁')
    rw [show r + 2 - 1 = r + 1 by omega, pow_add (1 / 2 : ℝ) r 2]
    calc
      _ = ((((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ))⁻¹) * ((1 / 2 : ℝ) ^ r * lam ^ (r + 1)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by unfold lam; positivity) (inv_le_one_of_one_le₀ hden)
  let K := Q * d * (G ^ e.length * ENNReal.ofReal C)
  have hcoef (r owner p) :
      d * (alloc owner * (ENNReal.ofReal (C * (4 / (((r + 2 : ℕ) : ℝ) * (r + 2 - 1 : ℕ)) *
        lam ^ (r + 2 - 1) * (1 / 2 : ℝ) ^ (r + 2))) *
        (∏ i, wickSineLabelActivity b s (B r owner p i)))) ≤ K * v r owner p := by
    have halloc : alloc owner ≤ ENNReal.ofReal (T r owner) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_of_le_one_left (by positivity)
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ e.length))
    calc
      _ ≤ d * (ENNReal.ofReal (T r owner) *
          (ENNReal.ofReal (C * ((1 / 2 : ℝ) ^ r * lam ^ (r + 1))) *
            (Q * G ^ e.length * ENNReal.ofReal δ ^ N r owner p))) :=
        mul_le_mul_right (mul_le_mul' halloc (mul_le_mul'
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hrate r) hC.le)) (hprod r owner p))) _
      _ = _ := by
        dsimp only [K, v]
        rw [← ENNReal.ofReal_pow hδ]
        rw [ENNReal.ofReal_mul (show 0 ≤ C from hC.le)]
        rw [ENNReal.ofReal_mul (show 0 ≤ (1 / 2 : ℝ) ^ r * lam ^ (r + 1) * T r owner by
          unfold lam T; positivity)]
        rw [ENNReal.ofReal_mul (show 0 ≤ (1 / 2 : ℝ) ^ r * lam ^ (r + 1) by unfold lam; positivity)]
        ac_rfl
  calc
    _ ≤ ∑' r : ℕ, ∑ p : Fin (r + 2), ∑ owner : Fin e.length → Fin (r + 2), K * v r owner p := by
      apply ENNReal.tsum_le_tsum
      intro r
      apply Finset.sum_le_sum
      intro p _
      apply Finset.sum_le_sum
      intro owner _
      have hc := hcount (r := r + 2) (by omega) e owner s c₁ hs h₁ (A r owner p)
        (hA r owner p) (hfinite r owner p)
      rw [show r + 2 - 1 = r + 1 by omega] at hc
      have hp := mul_le_mul_right hc d
      rw [← ENNReal.tsum_mul_left] at hp
      simp only [mul_ite, mul_zero] at hp
      exact hp.trans (hcoef r owner p)
    _ = K * (∑' r : ℕ, ∑ p : Fin (r + 2), ∑ owner : Fin e.length → Fin (r + 2), v r owner p) := by
      rw [← ENNReal.tsum_mul_left]
      simp_rw [Finset.mul_sum]
    _ ≤ _ := by
      have hv (r : ℕ) :
          (∑ p : Fin (r + 2), ∑ owner : Fin e.length → Fin (r + 2), v r owner p) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ r * lam ^ (r + 1) *
            ∑ p : Fin (r + 2), ∑ owner : Fin e.length → Fin (r + 2), T r owner * δ ^ N r owner p) := by
        dsimp only [v]
        simp only [mul_assoc, Finset.mul_sum]
        have hnonneg (p : Fin (r + 2)) (owner : Fin e.length → Fin (r + 2)) :
            0 ≤ (1 / 2 : ℝ) ^ r * (lam ^ (r + 1) * (T r owner * δ ^ N r owner p)) := by
          dsimp only [lam, T]
          positivity
        rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => Finset.sum_nonneg fun owner _ => hnonneg p owner)]
        apply Finset.sum_congr rfl
        intro p _
        rw [ENNReal.ofReal_sum_of_nonneg (fun owner _ => hnonneg p owner)]
      simp_rw [hv]
      have hh := item5_covarianceBirth_allocationSeries_le_of_smallness e lam δ (div_nonneg h₁ hΓ.le)
        hδ hδ₁ hsmall 1 1
      simp only [one_mul] at hh
      refine (mul_le_mul_right hh K).trans_eq ?_
      dsimp only [K]
      rw [ENNReal.ofReal_mul hC.le]
      ac_rfl

end TiltedIsing.Impl.RG.Packet3
