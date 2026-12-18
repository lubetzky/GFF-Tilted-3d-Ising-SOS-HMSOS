-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! # Gram vectors of dressed principal section coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open scoped InnerProductSpace

private noncomputable def sectionGramPower {J H : Type*} [Fintype J] [SMul ℂ H]
    [AddCommMonoid H] (N : Matrix J J ℂ) (v : J → H) : ℕ → J → H
  | 0 => v
  | n+1 => fun j => ∑ i, N i j • sectionGramPower N v n i

/-- A column-wise insertion on the section propagates the original
shell Gram representation. The left wave and the right wave are applied
to their respective Gram vectors. In particular, the residual estimate
can retain the shell Gram scale while using only the insertion mass
for the geometric power. -/
theorem uvPrincipalSectionPower_gram_of_columnMass
    {I J K H : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : Matrix I J ℂ) (C N : Matrix J J ℂ) (W : Matrix J K ℂ)
    (u v : J → H) (hC : ∀ i j, C i j = ⟪u i, v j⟫_ℂ)
    {l r b q w : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hu : ∀ j, ‖u j‖ ≤ l) (hv : ∀ j, ‖v j‖ ≤ r)
    (hB : ∀ i, (∑ j, ‖B i j‖) ≤ b)
    (hN : ∀ j, (∑ i, ‖N i j‖) ≤ q) (hW : ∀ k, (∑ j, ‖W j k‖) ≤ w)
    (n : ℕ) :
    ∃ U : I → H, ∃ V : K → H,
      (∀ i k, (B * (C * N^n) * W) i k = ⟪U i, V k⟫_ℂ) ∧
      (∀ i, ‖U i‖ ≤ b*l) ∧ (∀ k, ‖V k‖ ≤ w*(r*q^n)) := by
  classical
  let Vn := sectionGramPower N v
  have hsum (a : J → ℂ) (f : J → H) {R M : ℝ}
      (hR : 0 ≤ R) (hf : ∀ i, ‖f i‖ ≤ R) (ha : (∑ i, ‖a i‖) ≤ M) :
      ‖∑ i, a i • f i‖ ≤ M*R := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, ‖a i‖ * R := by
        exact Finset.sum_le_sum fun i _ => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha hR
  have hVn (n : ℕ) : ∀ j, ‖Vn n j‖ ≤ r*q^n := by
    induction n with
    | zero => simpa only [Vn, sectionGramPower, pow_zero, mul_one] using hv
    | succ n ih =>
      intro j
      change ‖∑ i, N i j • Vn n i‖ ≤ _
      rw [pow_succ]
      exact (hsum (fun i => N i j) (Vn n) (mul_nonneg hr (pow_nonneg hq _)) ih (hN j)).trans_eq
        (by ring)
  have hgram (n : ℕ) : ∀ i j, (C * N^n) i j = ⟪u i, Vn n j⟫_ℂ := by
    induction n with
    | zero => simpa only [Vn, sectionGramPower, pow_zero, Matrix.mul_one] using hC
    | succ n ih =>
      intro i j
      change (C * N^(n+1)) i j = ⟪u i, ∑ k, N k j • Vn n k⟫_ℂ
      rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply, inner_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [ih, inner_smul_right, mul_comm]
  let U i := ∑ j, (star (B i j)) • u j
  let V k := ∑ j, W j k • Vn n j
  refine ⟨U, V, ?_, ?_, ?_⟩
  · intro i k
    rw [Matrix.mul_apply, show ⟪U i, V k⟫_ℂ = ∑ j, W j k * ⟪U i, Vn n j⟫_ℂ by
      simp only [V, inner_sum, inner_smul_right]]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, show ⟪U i, Vn n j⟫_ℂ =
      ∑ a, B i a * ⟪u a, Vn n j⟫_ℂ by simp only [U, sum_inner, inner_smul_left, starRingEnd_apply, star_star],
      mul_comm (W j k)]
    simp only [hgram]
  · intro i
    exact hsum (fun j => star (B i j)) u hl hu (by simpa using hB i)
  · intro k
    exact hsum (fun j => W j k) (Vn n) (mul_nonneg hr (pow_nonneg hq _)) (hVn n) (hW k)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
