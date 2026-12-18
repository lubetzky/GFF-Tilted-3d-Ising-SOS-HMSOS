-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryKernel
public import TiltedIsing.Impl.RG.JetKernelRelativeMass
import TiltedIsing.Impl.RG.JetKernelLocalWords
import Mathlib.Tactic

/-! # A shell-localized representative of the ordered carry defect -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open Classical TiltedIsing.Impl.RG GMT17Native GMT17Printed
open scoped ENNReal

/-- The black legs are at the root. The two sampled white positions
are negated because the sampling row uses the index `x` in `v+x`. -/
def preparedParentCarryTuple (xy : (ℤ × ℤ) × (ℤ × ℤ)) : RGAnchoredPositionTuple 3 :=
  ⟨![0, -xy.1, 0, -xy.2], rfl⟩

private theorem preparedParentCarryTuple_injective :
    Function.Injective preparedParentCarryTuple := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  exact Prod.ext (neg_injective (congrArg (fun v : RGAnchoredPositionTuple 3 => v.val 1) h))
    (neg_injective (congrArg (fun v : RGAnchoredPositionTuple 3 => v.val 3) h))

private theorem mem_range_preparedParentCarryTuple (x : RGAnchoredPositionTuple 3) :
    x ∈ Set.range preparedParentCarryTuple ↔ x.val 2 = 0 := by
  constructor
  · rintro ⟨xy, rfl⟩
    rfl
  · intro hx
    refine ⟨(-x.val 1, -x.val 3), Subtype.ext (funext fun i => ?_)⟩
    fin_cases i
    · exact x.property.symm
    · simp [preparedParentCarryTuple]
    · exact hx.symm
    · simp [preparedParentCarryTuple]

/-- Before the exterior projection only the ordered zero-derivative
quartic is populated. The exterior average takes exactly one term in
the canonical ordered colour sector. -/
noncomputable def preparedParentCarryRelative (d : ℝ) (w : ℂ) :
    (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ
  | 3, a, x =>
    if a = jetQuarticWord ∧ x.val 2 = 0 then
      24 * preparedParentCarryPairRow d w (-x.val 1, -x.val 3)
    else 0
  | _, _, _ => 0

/-- The sampled representative uses the same cell labels, position
lattice, engineering scale, and exterior convention as the tree norm. -/
noncomputable def preparedParentCarryKernel (d : ℝ) (w : ℂ) : JetKernel chartCellFermi :=
  JetKernel.ofRelative chartCellFermi (preparedParentCarryRelative d w)

private theorem carryTuple_weight_le (c d s : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s) (hsd : s ≤ d)
    (xy : (ℤ × ℤ) × (ℤ × ℤ)) :
    jetPositionWeight (c / 4) s (preparedParentCarryTuple xy).val ≤
      Real.exp ((c / 2) * Real.sqrt (d * momentumNorm (xy.1.1, xy.1.2))) *
      Real.exp ((c / 2) * Real.sqrt (d * momentumNorm (xy.2.1, xy.2.2))) := by
  let N := momentumNorm (xy.1.1, xy.1.2)
  let M := momentumNorm (xy.2.1, xy.2.2)
  let x := (preparedParentCarryTuple xy).val
  have hN : 0 ≤ N := momentumNorm_nonneg _
  have hM : 0 ≤ M := momentumNorm_nonneg _
  have hn (i : Fin 4) : ‖rgIntegerDisplacement (x i)‖ ≤ N + M := by
    have h₁ : ‖rgIntegerDisplacement (-xy.1)‖ ≤ N := by
      simpa [N, rgIntegerDisplacement] using momentumProductNorm_le ((xy.1.1 : ℝ), (xy.1.2 : ℝ))
    have h₃ : ‖rgIntegerDisplacement (-xy.2)‖ ≤ M := by
      simpa [M, rgIntegerDisplacement] using momentumProductNorm_le ((xy.2.1 : ℝ), (xy.2.2 : ℝ))
    fin_cases i
    · change ‖rgIntegerDisplacement (0 : ℤ × ℤ)‖ ≤ N + M
      simp [rgIntegerDisplacement, add_nonneg hN hM]
    · exact h₁.trans (le_add_of_nonneg_right hM)
    · change ‖rgIntegerDisplacement (0 : ℤ × ℤ)‖ ≤ N + M
      simp [rgIntegerDisplacement, add_nonneg hN hM]
    · exact h₃.trans (le_add_of_nonneg_left hN)
  have hdiam : (jetPositionDiameter x : ℝ) ≤ 2 * (N + M) := by
    have hh : jetPositionDiameter x ≤ (2 * (N + M)).toNNReal := by
      apply Finset.sup_le
      rintro ⟨i, j⟩ _
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity),
        jetIntegerDisplacement_sub]
      exact (norm_sub_le _ _).trans (by linarith [hn i, hn j])
    exact (NNReal.coe_le_coe.mpr hh).trans_eq (Real.coe_toNNReal _ (by positivity))
  have hd : 0 ≤ d := hs.trans hsd
  have hrad : Real.sqrt (s * jetPositionDiameter x) ≤
      2 * (Real.sqrt (d * N) + Real.sqrt (d * M)) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hS := mul_le_mul_of_nonneg_left hdiam hs
    have hD := mul_le_mul_of_nonneg_right hsd (show 0 ≤ 2 * (N + M) by positivity)
    nlinarith [Real.sq_sqrt (mul_nonneg hd hN), Real.sq_sqrt (mul_nonneg hd hM),
      mul_nonneg (Real.sqrt_nonneg (d * N)) (Real.sqrt_nonneg (d * M))]
  unfold jetPositionWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (c / 4) * (2 * (Real.sqrt (d * N) + Real.sqrt (d * M))) :=
      mul_le_mul_of_nonneg_left hrad (by positivity)
    _ = _ := by dsimp only [N, M]; ring

/-- The exact sampled phase difference pays one power of the receiving
cutoff radius in the dimensionless tree norm. The degree reserve is
displayed explicitly. -/
theorem preparedParentCarryKernel_normAt_le :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ (d : ℝ), 0 < d → d ≤ Real.pi / 2 →
      ∀ (s b : ℝ), 0 ≤ s → s ≤ d → ∀ w : ℂ,
      (preparedParentCarryKernel d w).normAt κ b s ≤
        ENNReal.ofReal (C * b ^ 4 * ‖w‖ * d) := by
  obtain ⟨C, c, hC, hc, hb⟩ := preparedParentCarryPairRow_weighted_bound
  refine ⟨C, c / 4, hC, by positivity, ?_⟩
  intro d hd hπ s b hs hsd w
  let f := preparedParentCarryRelative d w
  have hmain := JetKernel.ofRelative_normAt_le chartCellFermi f (c / 4) b s
  have hz (n : ℕ) (hn : n ≠ 2) : jetRelativeMass f (c / 4) s (n + 1) = 0 := by
    have hh : ∀ a x, f (n + 1) a x = 0 := by
      intro a x
      match n with
      | 0 | 1 | k + 3 => rfl
      | 2 => exact (hn rfl).elim
    simp [jetRelativeMass, hh]
  rw [tsum_eq_single 2 (fun n hn => by simp [hz n hn])] at hmain
  let ρ := fun xy : (ℤ × ℤ) × (ℤ × ℤ) =>
    ‖preparedParentCarryPairRow d w xy‖ *
      (Real.exp ((c / 2) * Real.sqrt (d * momentumNorm (xy.1.1, xy.1.2))) *
        Real.exp ((c / 2) * Real.sqrt (d * momentumNorm (xy.2.1, xy.2.2))))
  obtain ⟨hρ, hρb⟩ := hb d hd hπ w
  have hmass :
      jetRelativeMass f (c / 4) s 3 ≤ 24 * ENNReal.ofReal (C * ‖w‖ * d) := by
    unfold jetRelativeMass
    rw [tsum_eq_single jetQuarticWord]
    · have hsupp :
          Function.support (fun x : RGAnchoredPositionTuple 3 =>
            ‖f 3 jetQuarticWord x‖ₑ *
              ENNReal.ofReal (s ^ jetWordOrder jetQuarticWord *
                jetPositionWeight (c / 4) s x.val)) ⊆ Set.range preparedParentCarryTuple := by
        intro x hx
        rw [mem_range_preparedParentCarryTuple]
        by_contra hn
        exact hx (by simp [f, preparedParentCarryRelative, hn])
      rw [← preparedParentCarryTuple_injective.tsum_eq hsupp]
      calc
        _ ≤ ∑' xy, 24 * ENNReal.ofReal (ρ xy) := by
          apply ENNReal.tsum_le_tsum
          intro xy
          have hord : jetWordOrder jetQuarticWord = 0 := by
            simp [jetWordOrder, jetQuarticWord, JetMultiIndex.order, JetMultiIndex.zero]
          rw [hord, pow_zero, one_mul]
          have hf :
              f 3 jetQuarticWord (preparedParentCarryTuple xy) =
                24 * preparedParentCarryPairRow d w xy := by
            rcases xy with ⟨x, y⟩
            simp [f, preparedParentCarryRelative, preparedParentCarryTuple]
          rw [hf, enorm_mul, show ‖(24 : ℂ)‖ₑ = 24 by norm_num [enorm]]
          rw [mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (carryTuple_weight_le c d s hc.le hs hsd xy)
              (norm_nonneg _))) _
        _ ≤ 24 * ENNReal.ofReal (C * ‖w‖ * d) := by
          rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun xy => by
            dsimp [ρ]; positivity) hρ]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hρb) _
    · intro a ha
      simp [f, preparedParentCarryRelative, ha]
  refine hmain.trans ?_
  have hf : (2 + 2).factorial = 24 := by decide
  norm_num [hf] at ⊢
  calc
    _ ≤ ENNReal.ofReal (b ^ 4) * (24⁻¹ * (24 * ENNReal.ofReal (C * ‖w‖ * d))) :=
      mul_le_mul_right (mul_le_mul_right hmass _) _
    _ = _ := by
      rw [← mul_assoc (24 : ENNReal)⁻¹, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end TiltedIsing.Impl.Reference.GMT17NativeShell
