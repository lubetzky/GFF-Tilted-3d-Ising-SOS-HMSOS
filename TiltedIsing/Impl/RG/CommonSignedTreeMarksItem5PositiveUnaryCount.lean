-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnarySum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryCount

import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import Mathlib.Tactic

/-! # Source-pinned color partition of an inherited unary contraction -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The canonical unary color partition works on a source-pinned label
slice with its fixed source-order engineering weight. The color masks
partition the original field occurrences at each choice of retained slots. -/
theorem item5_sourceUnary_colorSlice_le
    (A : (f : ℕ) → (Fin (f + 2) → JetLeg) → ENNReal)
    (weight : ℕ → ENNReal) (a lam : ℝ)
    (ha : 0 ≤ a) (hlam : 0 ≤ lam) (hres : a + lam ≤ 4 / 5) :
    (∑' d : JetKernelOneStepCanonicalSelfIndex,
      ENNReal.ofReal (4 * a ^ (d.1 - d.2.1.val) * lam ^ (d.2.1.val + 2)) *
        weight d.1 *
        (∑' l : Fin (d.1 + 2) → JetLeg,
          if d.datum.mask 0 (fun i => l (Fin.cast (d.datum.length 0) i)) then
            A d.1 l else 0)) ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * lam ^ 2) * (∑' f, weight f * ∑' l, A f l) := by
  let R (f c : ℕ) := 4 * a ^ (f - c) * lam ^ (c + 2)
  let L (f : ℕ) (c : {c // c ∈ Finset.range (f + 1)})
      (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val))
      (color : JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c.val) S) :=
    let d : JetKernelOneStepCanonicalSelfIndex := ⟨f, c, S, color⟩
    ∑' l : Fin (f + 2) → JetLeg,
      if d.datum.mask 0 (fun i => l (Fin.cast (d.datum.length 0) i)) then
        A f l else 0
  have hL (f : ℕ) (c : {c // c ∈ Finset.range (f + 1)})
      (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)) :
      (∑ color, L f c S color) ≤ ∑' l : Fin (f + 2) → JetLeg, A f l := by
    let C (color : Fin (f + 2) → Bool) := ∑' l : Fin (f + 2) → JetLeg,
      if jetKernelOneStepWordColorMask color l then A f l else 0
    have hL_eq (color : JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c.val) S) :
        L f c S color = C (color.val 0) := by
      let d : JetKernelOneStepCanonicalSelfIndex := ⟨f, c, S, color⟩
      change (∑' l : Fin (f + 2) → JetLeg, if d.datum.mask 0
        (fun i => l (Fin.cast (d.datum.length 0) i)) then A f l else 0) = _
      apply tsum_congr
      intro l
      dsimp only [C]
      exact if_congr (d.datum.mask_original 0 l) rfl rfl
    simp_rw [hL_eq]
    calc
      _ ≤ ∑ color, C color := by
        apply Finset.sum_le_sum_of_injOn (fun color =>
          (color : JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c.val) S).val 0)
        · intro u _ v _ he
          apply Subtype.ext
          funext i
          have hi : i = 0 := Subsingleton.elim _ _
          simpa only [hi] using he
        · simp
        · simp
        · simp
      _ = _ := by
        simp only [C, tsum_fintype, jetKernelOneStepWordColorMask_iff]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        simp
  have hR f c : 0 ≤ R f c := by dsimp only [R]; positivity
  have hcount (f : ℕ) :
      (∑ c : {c // c ∈ Finset.range (f + 1)},
        ((f + 2).choose (f - c.val) : ℝ) * R f c.val) ≤
          4 * jetKernelOneStepSelfConstant * lam ^ 2 := by
    calc
      _ = jetKernelOneStepCountedSelf f a lam := by
        unfold jetKernelOneStepCountedSelf
        rw [Finset.mul_sum]
        calc
          _ = ∑ c ∈ Finset.range (f + 1), ((f + 2).choose (f - c) : ℝ) * R f c :=
            Finset.sum_coe_sort _ (fun c : ℕ => ((f + 2).choose (f - c) : ℝ) * R f c)
          _ = _ := by
            apply Finset.sum_congr rfl
            intro c hc
            have hc₁ := Finset.mem_range.mp hc
            have he : (f + 2).choose (f - c) = (f + 2).choose (c + 2) := by
              rw [← Nat.choose_symm (by omega : c + 2 ≤ f + 2)]
              congr 1
              omega
            rw [he]
            dsimp only [R]
            ring
      _ ≤ _ := by
        unfold jetKernelOneStepCountedSelf
        have h := jetKernelOneStep_self_contraction_constant_bound f a lam ha hlam hres
        linarith
  change (∑' d : JetKernelOneStepCanonicalSelfIndex,
    ENNReal.ofReal (R d.1 d.2.1.val) * weight d.1 * L d.1 d.2.1 d.2.2.1 d.2.2.2) ≤ _
  simp only [JetKernelOneStepCanonicalSelfIndex, ENNReal.tsum_sigma']
  simp only [tsum_fintype]
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro f
  calc
    _ ≤ ∑ c : {c // c ∈ Finset.range (f + 1)},
        ∑ S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val),
          ENNReal.ofReal (R f c.val) * (weight f * ∑' l, A f l) := by
      apply Finset.sum_le_sum
      intro c _
      apply Finset.sum_le_sum
      intro S _
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right (hL f c S) (weight f)) _
    _ = ENNReal.ofReal (∑ c : {c // c ∈ Finset.range (f + 1)},
        ((f + 2).choose (f - c.val) : ℝ) * R f c.val) * (weight f * ∑' l, A f l) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => mul_nonneg (by positivity) (hR f c.val)), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        jetKernelOneStepSelections_card, Fin.prod_univ_one]
      have hN : (0 : ℝ) ≤ ((f + 2).choose (f - c.val) : ℝ) := by positivity
      rw [ENNReal.ofReal_mul hN, ENNReal.ofReal_natCast, mul_assoc]
    _ ≤ _ := by
      simpa only [tsum_fintype] using
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (hcount f)) (weight f * ∑' l, A f l)

end TiltedIsing.Impl.RG.Packet3
