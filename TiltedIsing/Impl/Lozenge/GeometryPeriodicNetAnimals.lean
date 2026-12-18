-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetEncoding

/-!
# Variable-shape periodic support codes

The animal and label count in the proof of Lemma 3.9 [`lem:periodic-unions`].
The shapes are actual connected subsets of the net graph. No
translation quotient is taken: the root is a specified net center.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Combinatorics

/-- Actual rooted net animals of size at most `M` (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
def FlatTorusNet.animalShapes {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (root : N.centers) (M : ℕ) :=
  {P : Finset N.centers // P.card ≤ M ∧ root ∈ P ∧
    (N.graph.induce (P : Set N.centers)).Connected}

noncomputable instance FlatTorusNet.animalShapesFintype {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (root : N.centers) (M : ℕ) :
    Fintype (N.animalShapes root M) := by
  classical
  unfold FlatTorusNet.animalShapes
  exact Fintype.ofFinite _

/-- Summing the exact-size animal count retains a uniform exponential
bound, including the empty size budget (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.animalShapes_card_le {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l) (root : N.centers) (M : ℕ) :
    Nat.card (N.animalShapes root M) ≤ 4802 ^ M := by
  classical
  let A (m : ℕ) := {P : Finset N.centers //
    P ∈ rootedConnectedVertexSets N.graph root m}
  let f : N.animalShapes root M → Σ m : Fin (M + 1), A m.val := fun P =>
    ⟨⟨P.val.card, Nat.lt_succ_of_le P.property.1⟩, ⟨P.val, rfl, P.property.2⟩⟩
  have hf : Function.Injective f := by
    intro P Q h
    have he := congrArg (fun z : Σ m : Fin (M + 1), A m.val => z.2.val) h
    exact Subtype.ext he
  have hA (m : Fin (M + 1)) : Nat.card (A m.val) ≤ 2401 ^ M := by
    have hc := N.rootedAnimal_count hl root m.val
    have he : Nat.card (A m.val) =
        (rootedConnectedVertexSets N.graph root m.val).ncard := by
      exact Nat.card_coe_set_eq _
    rw [he]
    calc
      _ ≤ 49 ^ (2 * (m.val - 1)) := hc
      _ = 2401 ^ (m.val - 1) := by rw [pow_mul]; norm_num
      _ ≤ 2401 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ M ih =>
      have hp : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by norm_num)
      rw [pow_succ]
      omega
  calc
    _ ≤ Nat.card (Σ m : Fin (M + 1), A m.val) := Nat.card_le_card_of_injective f hf
    _ = ∑ m : Fin (M + 1), Nat.card (A m.val) := Nat.card_sigma
    _ ≤ ∑ _m : Fin (M + 1), 2401 ^ M := Finset.sum_le_sum fun m _ => hA m
    _ = (M + 1) * 2401 ^ M := by simp
    _ ≤ 2 ^ M * 2401 ^ M := Nat.mul_le_mul_right _ (hpow M)
    _ = 4802 ^ M := by rw [← mul_pow]; norm_num

/-- A variable rooted animal, fine-cell locations, and the seven exact
triangle supports, in the source's actual torus (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
noncomputable def FlatTorusNet.animalSupportCodes {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (root : N.centers) (M K : ℕ) :=
  Σ P : N.animalShapes root M,
    N.sevenSupportCode (by classical exact P.val.image Subtype.val) K

noncomputable instance FlatTorusNet.sevenSupportCodeFintype {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (P : Finset (FlatDiagonalTorus n Θ₁ Θ₂)) (K : ℕ) :
    Fintype (N.sevenSupportCode P K) := by
  classical
  unfold FlatTorusNet.sevenSupportCode
  infer_instance

noncomputable instance FlatTorusNet.animalSupportCodesFintype {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (root : N.centers) (M K : ℕ) :
    Fintype (N.animalSupportCodes root M K) := by
  classical
  unfold FlatTorusNet.animalSupportCodes
  infer_instance

/-- The complete variable-shape code count is uniform in the torus and
scale. Geometric budgets `M,K` are not asserted by this helper. -/
theorem FlatTorusNet.animalSupportCodes_card_le {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l) (root : N.centers) (M K : ℕ) :
    Nat.card (N.animalSupportCodes root M K) ≤ 21003948 ^ M * 128 ^ K := by
  classical
  have hcode (P : N.animalShapes root M) :
      Nat.card (N.sevenSupportCode (P.val.image Subtype.val) K) ≤
        4374 ^ M * 128 ^ K := by
    have h := N.sevenSupportCode_card_le (P.val.image Subtype.val) K
    have hc : (P.val.image Subtype.val).card ≤ M :=
      Finset.card_image_le.trans P.property.1
    calc
      _ ≤ 2 ^ (P.val.image Subtype.val).card *
          (3 ^ (7 * (P.val.image Subtype.val).card) * 2 ^ (7 * K)) := h
      _ = 4374 ^ (P.val.image Subtype.val).card * 128 ^ K := by
        rw [pow_mul, pow_mul]
        norm_num
        rw [← mul_assoc, ← mul_pow]
        norm_num
      _ ≤ 4374 ^ M * 128 ^ K :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hc)
  rw [FlatTorusNet.animalSupportCodes, Nat.card_sigma]
  calc
    _ ≤ ∑ _P : N.animalShapes root M, 4374 ^ M * 128 ^ K :=
      Finset.sum_le_sum fun P _ => hcode P
    _ = Nat.card (N.animalShapes root M) * (4374 ^ M * 128 ^ K) := by
      simp [Nat.card_eq_fintype_card]
    _ ≤ 4802 ^ M * (4374 ^ M * 128 ^ K) :=
      Nat.mul_le_mul_right _ (N.animalShapes_card_le hl root M)
    _ = 21003948 ^ M * 128 ^ K := by rw [← mul_assoc, ← mul_pow]; norm_num

/-- Exponential form of the actual variable-shape code count, before
substituting the proved geometric budgets (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.animalSupportCodes_exp_bound {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l) (root : N.centers) (M K : ℕ) :
    (Nat.card (N.animalSupportCodes root M K) : ℝ) ≤
      Real.exp (21003948 * (M : ℝ) + 128 * (K : ℝ)) := by
  have hnat := N.animalSupportCodes_card_le hl root M K
  have hreal : (Nat.card (N.animalSupportCodes root M K) : ℝ) ≤
      (21003948 : ℝ) ^ M * (128 : ℝ) ^ K := by exact_mod_cast hnat
  have hA : (21003948 : ℝ) ≤ Real.exp 21003948 := by
    linarith [Real.add_one_le_exp (21003948 : ℝ)]
  have hB : (128 : ℝ) ≤ Real.exp 128 := by linarith [Real.add_one_le_exp (128 : ℝ)]
  calc
    _ ≤ (21003948 : ℝ) ^ M * (128 : ℝ) ^ K := hreal
    _ ≤ (Real.exp 21003948) ^ M * (Real.exp 128) ^ K := by gcongr
    _ = Real.exp (M * 21003948) * Real.exp (K * 128) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

end TiltedIsing.Impl.Lozenge
