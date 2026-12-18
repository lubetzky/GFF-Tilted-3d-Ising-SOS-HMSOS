-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RootValueEnvelope

/-! # Scalar reserve arithmetic for the ordinary envelope induction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- A linear contraction margin and one small activity cap close the
ordinary envelope recurrence. The constants precede every depth, and
the full positive-shell branching term stays quadratic. -/
theorem item4_rootEnvelope_scalarReserve
    (c Cseed C L G B₀ B₁ lam X : ℝ)
    (hc : 0 ≤ c) (hc₁ : c < 1) (hseed : 0 < Cseed) (hC : 0 < C)
    (hL : 0 ≤ L) (hG : 0 < G) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hlam : 0 < lam) (hX : 0 < X) (hLin : C * B₁ * G ≤ (1 - c) / 4) :
    ∃ A ε₀ : ℝ, 0 < A ∧ 0 < ε₀ ∧
      ∀ ε m₀ : ℝ, 0 ≤ ε → ε ≤ ε₀ → 0 ≤ m₀ → m₀ ≤ X * ε →
        let m := A * ε
        let z := G * (m + L * ε)
        lam * m₀ ≤ 1 ∧ Cseed * (2 * m₀ + B₀ * m₀ + 2 * lam * m₀ ^ 2) ≤ m ∧
        lam * z ≤ 1 ∧ c * m + C * (B₁ * z + 2 * lam * z ^ 2) ≤ m := by
  let A := max (L + 1) (Cseed * (4 + B₀) * X)
  have hA : 0 < A := (add_pos_of_nonneg_of_pos hL zero_lt_one).trans_le (le_max_left _ _)
  have hLA : L ≤ A := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  let ε₀ := min (1 / (lam * X)) (min (1 / (2 * lam * G * A)) ((1 - c) / (16 * C * lam * G ^ 2 * A)))
  have hgap : 0 < 1 - c := sub_pos.mpr hc₁
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨A, ε₀, hA, hε₀, ?_⟩
  intro ε m₀ hε hεle hm₀ hm₀X m z
  have hm : 0 ≤ m := mul_nonneg hA.le hε
  have hz : 0 ≤ z := mul_nonneg hG.le (add_nonneg hm (mul_nonneg hL hε))
  have hzB : z ≤ 2 * G * m := by
    have h := mul_le_mul_of_nonneg_right hLA hε
    dsimp only [z, m] at *
    nlinarith only [mul_le_mul_of_nonneg_left h hG.le]
  have hsmall₀ : lam * m₀ ≤ 1 := by
    have h := (le_div_iff₀ (mul_pos hlam hX)).mp (hεle.trans (min_le_left _ _))
    exact (mul_le_mul_of_nonneg_left hm₀X hlam.le).trans (by linarith only [h])
  have hsmall : lam * z ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * lam * G * A)).mp
      ((hεle.trans (min_le_right _ _)).trans (min_le_left _ _))
    refine (mul_le_mul_of_nonneg_left hzB hlam.le).trans ?_
    dsimp only [m]
    linarith only [h]
  refine ⟨hsmall₀, ?_, hsmall, ?_⟩
  · have hbr := mul_le_mul_of_nonneg_right hsmall₀ (show 0 ≤ 2 * m₀ by positivity)
    calc
      _ ≤ Cseed * ((4 + B₀) * m₀) := mul_le_mul_of_nonneg_left (by nlinarith only [hbr]) hseed.le
      _ ≤ Cseed * ((4 + B₀) * (X * ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm₀X (by positivity)) hseed.le
      _ ≤ m := by
        dsimp only [m]
        rw [show Cseed * ((4 + B₀) * (X * ε)) = (Cseed * (4 + B₀) * X) * ε by ring]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε
  · have hl : C * B₁ * z ≤ (1 - c) / 2 * m := by
      have h₁ := mul_le_mul_of_nonneg_left hzB (mul_nonneg hC.le hB₁)
      have h₂ := mul_le_mul_of_nonneg_right hLin hm
      nlinarith only [h₁, h₂]
    have hq : C * (2 * lam * z ^ 2) ≤ (1 - c) / 2 * m := by
      have hε' := (le_div_iff₀ (by positivity : 0 < 16 * C * lam * G ^ 2 * A)).mp
        ((hεle.trans (min_le_right _ _)).trans (min_le_right _ _))
      have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzB 2)
        (show 0 ≤ C * (2 * lam) by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hε' hm
      dsimp only [m] at h₁ h₂ ⊢
      nlinarith only [h₁, h₂]
    linarith only [hl, hq]

end TiltedIsing.Impl.RG.Packet3
