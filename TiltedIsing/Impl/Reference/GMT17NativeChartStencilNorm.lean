-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartSecondPreparation
import TiltedIsing.Impl.RG.JetKernelQuadraticTaylorMass
import TiltedIsing.Impl.RG.JetKernelNormAlgebra
import Mathlib.Tactic

/-! # Fixed-scale finite norms of the two kinetic insertions -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem chartQuadratic_ofRelative_finiteAt (p : Fin 2 → ℝ × ℝ)
    (f : (Fin 2 → JetLeg) → RGAnchoredPositionTuple 1 → ℂ)
    (P : Finset Position) (hP : ∀ x ∈ P, -x ∈ P)
    (hf : ∀ l x, x.val 1 ∉ P → f l x = 0) (κ b s : ℝ) :
    (JetKernel.ofRelative p (fun
      | 1, l, x => f l x
      | _, _, _ => 0)).FiniteAt κ b s := by
  classical
  let K := JetKernel.ofRelative p (fun
    | 1, l, x => f l x
    | _, _, _ => 0)
  have hd (n : ℕ) (hn : n ≠ 2) (l : Fin n → JetLeg) (x : Fin n → Position) :
      K.value n l x = 0 := by
    change jetAntisymmetrize _ n l x = _
    rcases n with _ | _ | _ | n <;> simp_all [jetAntisymmetrize, jetRestoreRelative]
  have hrow (l : Fin 2 → JetLeg) (x : RGAnchoredPositionTuple 1)
      (hx : x.val 1 ∉ P) : K.value 2 l x.val = 0 := by
    change jetAntisymmetrize _ 2 l x.val = _
    unfold jetAntisymmetrize
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro σ _
    have hdiff : x.val (σ 1) - x.val (σ 0) = x.val 1 ∨
        x.val (σ 1) - x.val (σ 0) = -x.val 1 := by
      have hx0 : x.val 0 = (0 : Position) := x.property
      have hne : σ 1 ≠ σ 0 := fun h => (by decide : (1 : Fin 2) ≠ 0) (σ.injective h)
      generalize σ 1 = i at hne ⊢
      generalize σ 0 = j at hne ⊢
      fin_cases i <;> fin_cases j
      · exact (hne rfl).elim
      · right
        change x.val 0 - x.val 1 = -x.val 1
        rw [hx0, zero_sub]
      · left
        change x.val 1 - x.val 0 = x.val 1
        rw [hx0, sub_zero]
      · exact (hne rfl).elim
    have hy : x.val (σ 1) - x.val (σ 0) ∉ P := by
      rcases hdiff with he | he
      · rwa [he]
      · rw [he]
        intro hn
        exact hx (by simpa using hP _ hn)
    simp only [jetRestoreRelative]
    split_ifs
    · rw [hf _ _ hy, zero_mul, mul_zero]
    · simp
  change K.FiniteAt κ b s
  unfold JetKernel.FiniteAt JetKernel.normAt
  rw [tsum_eq_single 0]
  · apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    unfold JetKernel.degreeNorm
    apply ENNReal.mul_lt_top (by norm_num)
    rw [tsum_fintype]
    apply ENNReal.sum_lt_top.mpr
    intro l _
    rw [K.sectorNorm_eq_at κ s 1 l 0]
    simp only [add_zero]
    rw [tsum_eq_sum (s := P.map jetQuadraticRelativeEquiv.symm.toEmbedding)]
    · exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)
    · intro x hx
      have hx' : x.val 1 ∉ P := fun hm => hx (Finset.mem_map.mpr
        ⟨x.val 1, hm, jetQuadraticRelativeEquiv.symm_apply_apply x⟩)
      simp [hrow l x hx']
  · intro n hn
    have hsector (l : Fin (n + 2) → JetLeg) : K.sectorNorm κ s (n + 1) l = 0 := by
      rw [K.sectorNorm_eq_at κ s (n + 1) l 0]
      simp [hd _ (by omega : n + 1 + 1 ≠ 2)]
    simp [JetKernel.degreeNorm, hsector]

/-- Centered sine leaves have finite raw norm at every fixed scale. -/
theorem chartSineSlope_finiteAt (p : Fin 2 → ℝ × ℝ) (w a : Fin 2) (κ b s : ℝ) :
    (sineSlope p w a).FiniteAt κ b s := by
  classical
  let v : Position := if a = 0 then (1, 0) else (0, 1)
  let f (l : Fin 2 → JetLeg) (x : RGAnchoredPositionTuple 1) : ℂ :=
    if l = jetQuadraticWord w JetMultiIndex.zero then
      if x.val 1 = v then Complex.I else if x.val 1 = -v then -Complex.I else 0
    else 0
  change (JetKernel.ofRelative p (fun | 1, l, x => f l x | _, _, _ => 0)).FiniteAt κ b s
  apply chartQuadratic_ofRelative_finiteAt p f {v, -v}
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  · intro l x hx
    have hv : x.val 1 ≠ v := fun he => hx (by simp [he])
    have hnv : x.val 1 ≠ -v := fun he => hx (by simp [he])
    simp [f, hv, hnv]

/-- The native folded subtraction has finite raw norm at every fixed
scale. Its four physical neighbors are counted before antisymmetrizing. -/
theorem chartFoldedKinetic_finiteAt (z : ℂ) (κ b s : ℝ) (hs : 0 ≤ s) :
    (chartFoldedKinetic z).FiniteAt κ b s := by
  classical
  have h (ω : Fin 2) : (chartFoldedKineticComponent ω z).FiniteAt κ b s := by
    let f (l : Fin 2 → JetLeg) (x : RGAnchoredPositionTuple 1) : ℂ :=
      if l = jetQuadraticWord ω JetMultiIndex.zero then
        2 * chartCellKineticRow ω z (x.val 1) else 0
    let P : Finset Position := {0, (-1, -1), (1, 1), (0, -1), (0, 1), (-1, 0), (1, 0)}
    change (JetKernel.ofRelative chartCellFermi
      (fun | 1, l, x => f l x | _, _, _ => 0)).FiniteAt κ b s
    apply chartQuadratic_ofRelative_finiteAt chartCellFermi f P
    · intro x hx
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro l x hx
      have h0 : x.val 1 ≠ 0 := fun he => hx (by simp [P, he])
      have h1 : x.val 1 ≠ (-1, -1) := fun he => hx (by simp [P, he])
      have h2 : x.val 1 ≠ (0, -1) := fun he => hx (by simp [P, he])
      have h3 : x.val 1 ≠ (-1, 0) := fun he => hx (by simp [P, he])
      simp [f, chartCellKineticRow_four, h0, h1, h2, h3]
  exact ((JetKernel.finSum_normAt_le (fun ω => chartFoldedKineticComponent ω z)
    κ b s hs).trans_lt (ENNReal.sum_lt_top.mpr fun ω _ => h ω))

end TiltedIsing.Impl.Reference.GMT17Native
