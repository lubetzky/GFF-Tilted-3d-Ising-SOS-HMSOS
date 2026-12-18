-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
public import TiltedIsing.Impl.RG.JetKernelTreeMarkedBranching

import Mathlib.Tactic

/-! # Positive products on initial-tagged branching addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- A tuple with an initial-tagged child is charged once for each
possible distinguished slot that witnesses its tag. The nonnegative
bound retains the original child activity in every other slot. -/
theorem sineBranch_taggedTuple_product_le {I : Type} (tag : I → Bool)
    (A : I → ENNReal) (n : ℕ) :
    (∑' f : {f : Fin n → I // ∃ i, tag (f i) = true}, ∏ i, A (f.val i)) ≤
      (n : ENNReal) * ((∑' i : {i : I // tag i = true}, A i.val) *
        (∑' i, A i) ^ (n - 1)) := by
  let P : Set (Fin n → I) := {f | ∃ i, tag (f i) = true}
  let Q : Set I := {i | tag i = true}
  let F (f : Fin n → I) := ∏ i, A (f i)
  let G (j : Fin n) (f : Fin n → I) :=
    ∏ i, (if i = j then Q.indicator A else A) (f i)
  have hpoint f : P.indicator F f ≤ ∑ j, G j f := by
    by_cases h : f ∈ P
    · obtain ⟨j, hj⟩ := h
      rw [Set.indicator_of_mem (show f ∈ P from ⟨j, hj⟩)]
      have hG : G j f = F f := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i = j
        · subst i
          simp only [ite_true, Set.indicator_of_mem (show f j ∈ Q from hj)]
        · simp only [hi, ite_false]
      rw [← hG]
      exact Finset.single_le_sum (f := fun i => G i f) (fun _ _ => bot_le) (Finset.mem_univ j)
    · rw [Set.indicator_of_notMem h]
      exact bot_le
  change (∑' f : P, F f.val) ≤ _
  rw [tsum_subtype]
  refine (ENNReal.tsum_le_tsum hpoint).trans_eq ?_
  have hprod j : (∑' f : Fin n → I, G j f) =
      (∑' i : {i : I // tag i = true}, A i.val) * (∑' i, A i) ^ (n - 1) := by
    unfold G
    rw [TiltedIsing.Impl.Tetris.ennreal_tsum_finPi_prod]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [ite_true]
    rw [← tsum_subtype (s := Q)]
    congr 1
    calc
      _ = ∏ i ∈ Finset.univ.erase j, ∑' k, A k := by
        apply Finset.prod_congr rfl
        intro i hi
        simp only [Finset.mem_erase.mp hi |>.1, ite_false]
      _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
  calc
    _ = ∑ j, ∑' f, G j f := by
      simpa only [tsum_fintype (f := fun j : Fin n => ∑' f, G j f),
        tsum_fintype (f := fun j : Fin n => G j _)] using
        (ENNReal.tsum_comm (f := fun f j => G j f))
    _ = _ := by simp only [hprod, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A canonical branching address carries the initial tag exactly when
one of its actual child addresses carries it. The coloring datum and
any repeated child addresses are retained by the equivalence. -/
@[expose] noncomputable def KernelRoots.taggedBranchAddressEquiv {p}
    (R : KernelRoots p) (g : JetKernelOneStepPairingData p) :
    let B := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → R.Ix)
    {a : B // (R.contract g).initialR (.inr (.inr a)) = true} ≃
      (k : ℕ) × JetKernelOneStepColorDatum (k + 2) ×
        {f : Fin (k + 2) → R.Ix // ∃ i, R.initialR (f i) = true} := by
  intro B
  exact
    { toFun := fun a => ⟨a.val.1, a.val.2.1, a.val.2.2, of_decide_eq_true a.property⟩
      invFun := fun a => ⟨⟨a.1, a.2.1, a.2.2.val⟩, decide_eq_true a.2.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Counting a possible initial child at every slot cancels the
arity factor in the branching reserve. The same smallness
condition as for the ordinary series gives a mixed quadratic bound. -/
theorem sineBranch_taggedSeries_le (lam x m : ℝ) (hlam : 0 ≤ lam)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hsmall : lam * x ≤ 1) :
    (∑' r : ℕ, ENNReal.ofReal
      ((4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ))) *
        lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) *
        (((r + 2 : ℕ) : ENNReal) * (ENNReal.ofReal m * ENNReal.ofReal x ^ (r + 1)))) ≤
      ENNReal.ofReal (2 * lam * x * m) := by
  have hpoint (r : ℕ) :
      (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) *
        ((2 : ℝ) ^ (r + 2))⁻¹) * ((r + 2 : ℕ) * (m * x ^ (r + 1))) ≤
        lam * x * m * (1 / 2 : ℝ) ^ r := by
    have hd : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 r
    calc
      _ = (lam * x * m * (lam * x) ^ r * (1 / 2 : ℝ) ^ r) / (r + 1 : ℕ) := by
        push_cast
        simp only [pow_add, pow_one, mul_pow, div_pow, one_pow]
        field_simp
        ring
      _ ≤ lam * x * m * (lam * x) ^ r * (1 / 2 : ℝ) ^ r := div_le_self (by positivity) hd
      _ ≤ _ := by
        have hp := mul_le_mul_of_nonneg_right (pow_le_one₀ (mul_nonneg hlam hx) hsmall (n := r))
          (show 0 ≤ lam * x * m * (1 / 2 : ℝ) ^ r by positivity)
        calc
          _ = (lam * x) ^ r * (lam * x * m * (1 / 2 : ℝ) ^ r) := by ring
          _ ≤ _ := by simpa only [one_mul] using hp
  calc
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (lam * x * m * (1 / 2 : ℝ) ^ r) := by
      apply ENNReal.tsum_le_tsum
      intro r
      rw [← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_mul hm, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hpoint r)
    _ = ENNReal.ofReal (lam * x * m) * ∑' r : ℕ, (2⁻¹ : ENNReal) ^ r := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro r
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    _ = _ := by
      rw [ENNReal.tsum_geometric_two, show (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- The actual recursive addresses admit the quadratic full sum and
the mixed initial-tagged sum as soon as the fixed-tuple estimate is
available. The latter uses the same arity and datum as the former. -/
theorem KernelRoots.branchSeries_le_of_tuple_mass {p}
    (R : KernelRoots p) (g : JetKernelOneStepPairingData p)
    (A : R.Ix → ENNReal) (lam x m : ℝ)
    (hlam : 0 ≤ lam) (hx : 0 ≤ x) (hm : 0 ≤ m) (hsmall : lam * x ≤ 1)
    (hA : (∑' i, A i) ≤ ENNReal.ofReal x)
    (hI : (∑' i : {i : R.Ix // R.initialR i = true}, A i.val) ≤ ENNReal.ofReal m) :
    let B := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → R.Ix)
    ∀ (F : B → ENNReal),
      (∀ r (a : Fin (r + 2) → R.Ix),
        (∑' d, F ⟨r, d, a⟩) ≤
          ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
            lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) * ∏ i, A (a i)) →
      (∑' a, F a) ≤ ENNReal.ofReal (2 * lam * x ^ 2) ∧
        (∑' a : {a : B // (R.contract g).initialR (.inr (.inr a)) = true}, F a.val) ≤
          ENNReal.ofReal (2 * lam * x * m) := by
  intro B F hF
  let C (r : ℕ) := ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
    lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹)
  constructor
  · rw [ENNReal.tsum_sigma']
    refine le_trans ?_ (jetBranchingSeries_le lam x hlam hx hsmall)
    apply ENNReal.tsum_le_tsum
    intro r
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    calc
      _ ≤ ∑' a : Fin (r + 2) → R.Ix, C r * ∏ i, A (a i) :=
        ENNReal.tsum_le_tsum (hF r)
      _ = C r * (∑' i, A i) ^ (r + 2) := by
        rw [ENNReal.tsum_mul_left, TiltedIsing.Impl.Tetris.ennreal_tsum_finPi_prod]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := mul_le_mul_right (pow_le_pow_left' hA _) _
  · rw [← (R.taggedBranchAddressEquiv g).symm.tsum_eq]
    simp only [ENNReal.tsum_sigma']
    refine le_trans ?_ (sineBranch_taggedSeries_le lam x m hlam hx hm hsmall)
    apply ENNReal.tsum_le_tsum
    intro r
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    calc
      _ ≤ ∑' a : {a : Fin (r + 2) → R.Ix // ∃ i, R.initialR (a i) = true},
          C r * ∏ i, A (a.val i) :=
        ENNReal.tsum_le_tsum (fun a => hF r a.val)
      _ ≤ C r * (((r + 2 : ℕ) : ENNReal) *
          ((∑' i : {i : R.Ix // R.initialR i = true}, A i.val) * (∑' i, A i) ^ (r + 1))) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (by simpa only [show r + 2 - 1 = r + 1 by omega] using
          sineBranch_taggedTuple_product_le R.initialR A (r + 2)) (C r)
      _ ≤ _ := mul_le_mul_right
        (mul_le_mul_right (mul_le_mul' hI (pow_le_pow_left' hA _)) _) (C r)

end TiltedIsing.Impl.RG.Packet3
