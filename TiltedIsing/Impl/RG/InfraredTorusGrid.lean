-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAnalytic
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! # Counting shifted reciprocal lattice points

See the proof of Corollary 5.35 [`cor:infrared-torus`]. The coordinate bound on the inverse reciprocal basis
is the upper bound on the scaled direct period basis. The estimate is
uniform in the affine shift, hence in the boundary character.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Integer points in an arbitrary real interval have cardinality at most
its length plus one, including intervals with nonintegral endpoints. -/
theorem infrared_int_interval_card (S : Finset ℤ) (u v : ℝ) (huv : u ≤ v)
    (hS : ∀ i ∈ S, u ≤ (i : ℝ) ∧ (i : ℝ) ≤ v) :
    (S.card : ℝ) ≤ v - u + 1 := by
  by_cases hne : S.Nonempty
  · have hmin := S.min'_mem hne
    have hmax := S.max'_mem hne
    have horder : S.min' hne ≤ S.max' hne := S.min'_le _ hmax
    have hsub : S ⊆ Finset.Icc (S.min' hne) (S.max' hne) := by
      intro i hi
      exact Finset.mem_Icc.mpr ⟨S.min'_le _ hi, S.le_max' _ hi⟩
    have hc := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)
    rw [Int.card_Icc] at hc
    have hnonneg : 0 ≤ S.max' hne + 1 - S.min' hne := by omega
    have ht : ((S.max' hne + 1 - S.min' hne).toNat : ℝ) =
        ((S.max' hne + 1 - S.min' hne : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    rw [ht] at hc
    push_cast at hc
    linarith [(hS _ hmin).1, (hS _ hmax).2]
  · have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp only [hz, Finset.card_empty, Nat.cast_zero]
    linarith

/-- A rectangle count for any finite set of distinct integer pairs. -/
theorem infrared_integer_rectangle_card (S : Finset (ℤ × ℤ))
    (c : ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hS : ∀ z ∈ S, |(z.1 : ℝ) - c.1| ≤ r ∧ |(z.2 : ℝ) - c.2| ≤ r) :
    (S.card : ℝ) ≤ (2 * r + 1) ^ 2 := by
  have hx : ((S.image Prod.fst).card : ℝ) ≤ 2 * r + 1 := by
    have hh := infrared_int_interval_card (S.image Prod.fst) (c.1 - r) (c.1 + r)
      (by linarith) (by
        intro i hi
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
        have hb := abs_le.mp (hS z hz).1
        constructor <;> linarith)
    linarith
  have hy : ((S.image Prod.snd).card : ℝ) ≤ 2 * r + 1 := by
    have hh := infrared_int_interval_card (S.image Prod.snd) (c.2 - r) (c.2 + r)
      (by linarith) (by
        intro i hi
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
        have hb := abs_le.mp (hS z hz).2
        constructor <;> linarith)
    linarith
  have hsub : S ⊆ (S.image Prod.fst) ×ˢ (S.image Prod.snd) := by
    intro z hz
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩,
      Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  have hc := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)
  rw [Finset.card_product, Nat.cast_mul] at hc
  exact hc.trans (by nlinarith [mul_le_mul hx hy (Nat.cast_nonneg _) (by positivity : 0 ≤ 2 * r + 1)])

/-- Affine reciprocal lattice before selecting representatives modulo
`2πℤ²`. The inverse basis has the same uniform scaled bounds as the direct
period basis in the source (Corollary 5.35 [`cor:infrared-torus`]). -/
@[expose] noncomputable def infraredReciprocalPoint
    (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (n : ℝ) (shift : ℝ × ℝ)
    (z : ℤ × ℤ) : ℝ × ℝ :=
  n⁻¹ • A (((z.1 : ℝ), (z.2 : ℝ)) + shift)

/-- Uniform reciprocal grid count in any infrared ball, for every twist.
No separation or counting bound on the selected points is assumed. -/
theorem infraredReciprocal_ball_card
    (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (B n r : ℝ)
    (hB : 0 ≤ B) (hn : 0 < n) (hr : 0 ≤ r)
    (hA : ∀ q, |(A.symm q).1| ≤ B * momentumNorm q ∧
      |(A.symm q).2| ≤ B * momentumNorm q)
    (shift center : ℝ × ℝ) (S : Finset (ℤ × ℤ))
    (hS : ∀ z ∈ S, momentumNorm (infraredReciprocalPoint A n shift z - center) ≤ r) :
    (S.card : ℝ) ≤ (2 * B * n * r + 1) ^ 2 := by
  apply (infrared_integer_rectangle_card S
    (n • A.symm center - shift) (B * n * r) (by positivity) ?_).trans (by ring_nf; rfl)
  intro z hz
  have he : A.symm (infraredReciprocalPoint A n shift z - center) =
      n⁻¹ • (((z.1 : ℝ), (z.2 : ℝ)) + shift) - A.symm center := by
    simp [infraredReciprocalPoint]
  have hb := hA (infraredReciprocalPoint A n shift z - center)
  rw [he] at hb
  have hbound := mul_le_mul_of_nonneg_left (hS z hz) hB
  change |n⁻¹ * ((z.1 : ℝ) + shift.1) - (A.symm center).1| ≤ _ ∧
    |n⁻¹ * ((z.2 : ℝ) + shift.2) - (A.symm center).2| ≤ _ at hb
  have hxid : n * (n⁻¹ * ((z.1 : ℝ) + shift.1) - (A.symm center).1) =
      (z.1 : ℝ) - (n * (A.symm center).1 - shift.1) := by field_simp; ring
  have hyid : n * (n⁻¹ * ((z.2 : ℝ) + shift.2) - (A.symm center).2) =
      (z.2 : ℝ) - (n * (A.symm center).2 - shift.2) := by field_simp; ring
  constructor
  · change |(z.1 : ℝ) - (n * (A.symm center).1 - shift.1)| ≤ _
    calc
      _ = n * |n⁻¹ * ((z.1 : ℝ) + shift.1) - (A.symm center).1| := by
        rw [← hxid, abs_mul, abs_of_pos hn]
      _ ≤ n * (B * r) := mul_le_mul_of_nonneg_left (hb.1.trans hbound) hn.le
      _ = _ := by ring
  · change |(z.2 : ℝ) - (n * (A.symm center).2 - shift.2)| ≤ _
    calc
      _ = n * |n⁻¹ * ((z.2 : ℝ) + shift.2) - (A.symm center).2| := by
        rw [← hyid, abs_mul, abs_of_pos hn]
      _ ≤ n * (B * r) := mul_le_mul_of_nonneg_left (hb.2.trans hbound) hn.le
      _ = _ := by ring

/-- At a stopping radius bounded by `a/n`, the number of surviving modes
is bounded independently of the period and the character (Corollary 5.35 [`cor:infrared-torus`]). -/
theorem infraredReciprocal_final_ball_card
    (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (B n r a : ℝ)
    (hB : 0 ≤ B) (hn : 0 < n) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hstop : n * r ≤ a)
    (hA : ∀ q, |(A.symm q).1| ≤ B * momentumNorm q ∧
      |(A.symm q).2| ≤ B * momentumNorm q)
    (shift center : ℝ × ℝ) (S : Finset (ℤ × ℤ))
    (hS : ∀ z ∈ S, momentumNorm (infraredReciprocalPoint A n shift z - center) ≤ r) :
    (S.card : ℝ) ≤ (2 * B * a + 1) ^ 2 := by
  apply (infraredReciprocal_ball_card A B n r hB hn hr hA shift center S hS).trans
  have hh : 2 * B * n * r ≤ 2 * B * a := by nlinarith
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- The two infrared balls together contain only a bounded number of
modes at the stopping scale, uniformly in the unitary twist. -/
theorem infraredReciprocal_final_two_balls_card
    (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (B n r a : ℝ)
    (hB : 0 ≤ B) (hn : 0 < n) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hstop : n * r ≤ a)
    (hA : ∀ q, |(A.symm q).1| ≤ B * momentumNorm q ∧
      |(A.symm q).2| ≤ B * momentumNorm q)
    (shift center₁ center₂ : ℝ × ℝ) (S : Finset (ℤ × ℤ))
    (hS : ∀ z ∈ S,
      momentumNorm (infraredReciprocalPoint A n shift z - center₁) ≤ r ∨
      momentumNorm (infraredReciprocalPoint A n shift z - center₂) ≤ r) :
    (S.card : ℝ) ≤ 2 * (2 * B * a + 1) ^ 2 := by
  let S₁ := S.filter (fun z => momentumNorm (infraredReciprocalPoint A n shift z - center₁) ≤ r)
  let S₂ := S.filter (fun z => momentumNorm (infraredReciprocalPoint A n shift z - center₂) ≤ r)
  have h₁ := infraredReciprocal_final_ball_card A B n r a hB hn hr ha hstop hA shift center₁ S₁
    (fun z hz => (Finset.mem_filter.mp hz).2)
  have h₂ := infraredReciprocal_final_ball_card A B n r a hB hn hr ha hstop hA shift center₂ S₂
    (fun z hz => (Finset.mem_filter.mp hz).2)
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro z hz
    rcases hS z hz with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, h⟩)
  have hc := Nat.cast_le (α := ℝ).mpr
    ((Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂))
  push_cast at hc
  linarith

end TiltedIsing.Impl.RG
