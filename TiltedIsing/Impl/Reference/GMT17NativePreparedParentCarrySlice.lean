-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryKernel
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryKernel
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # The sampled carry tested on the low fields of a signed slice -/

public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG MeasureTheory

private theorem carryRow_test {R d : ℝ} (hd : 0 < d) (hR : R ≤ d) (hπ : 2 * d < Real.pi)
    {α : Fin 4} (φ : JetLowFunction R α) (v : ℂ) :
    HasSum (fun x : ℤ × ℤ => preparedParentCarryRow d v x * φ.value (jetShellSite (-x)))
      (φ.value v) := by
  have hs := φ.jet_sampling_circularRadius hd hR hπ JetMultiIndex.zero v
  simp only [φ.jet_zero] at hs
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ := (finTwoArrowEquiv ℤ).trans (Equiv.neg _)
  apply e.hasSum_iff.mp
  refine hs.congr_fun fun y => ?_
  have he : -(e y) = (y 0, y 1) := by simp [e, finTwoArrowEquiv]
  simp only [Function.comp_apply, carryRow_value, he, rgIntegerDisplacement, jetShellSite]

/-- Each white occurrence can be tested by an arbitrary low function,
including a shell pairing with a fixed partner. The word makes the
two offsets together, on the same occurrence labels, before taking
the difference. The black factors can remain outside this sum. -/
theorem preparedParentCarryPairRow_hasSum_lowTest {R d : ℝ} (hd : 0 < d)
    (hR : R ≤ d) (hπ : 2 * d < Real.pi) (w : ℂ)
    (φ : JetLowFunction R 1) (ψ : JetLowFunction R 3) :
    let v := preparedParentCarryWhiteOffset
    HasSum (fun xy : (ℤ × ℤ) × (ℤ × ℤ) => preparedParentCarryPairRow d w xy *
      (φ.value (jetShellSite (-xy.1)) * ψ.value (jetShellSite (-xy.2))))
      ((w / 2) * (φ.value v * ψ.value v - φ.value 0 * ψ.value 0)) := by
  intro v
  obtain ⟨C, c, _, _, h⟩ := carryRow_weighted_bound
  obtain ⟨hv, h0, _, _, _, _⟩ := h d hd (by linarith)
  let W := fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
    (d * momentumNorm (x.1, x.2)))
  have hn (z : ℂ) (hz : Summable fun x => W x * ‖preparedParentCarryRow d z x‖)
      {α : Fin 4} (f : JetLowFunction R α) :
      Summable fun x : ℤ × ℤ => ‖preparedParentCarryRow d z x * f.value (jetShellSite (-x))‖ := by
    refine (hz.mul_right (∫ q, ‖f.density q‖ ∂f.spectralMeasure)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun x => ?_
    rw [norm_mul]
    apply mul_le_mul _ (f.norm_value_le _) (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    apply le_mul_of_one_le_left (norm_nonneg _)
    apply Real.one_le_exp
    have hc : 0 < c := by assumption
    positivity
  have hp (z : ℂ) (hz : Summable fun x => W x * ‖preparedParentCarryRow d z x‖) :
      HasSum (fun xy : (ℤ × ℤ) × (ℤ × ℤ) =>
        (preparedParentCarryRow d z xy.1 * φ.value (jetShellSite (-xy.1))) *
          (preparedParentCarryRow d z xy.2 * ψ.value (jetShellSite (-xy.2))))
        (φ.value z * ψ.value z) := by
    have hS := summable_mul_of_summable_norm (hn z hz φ) (hn z hz ψ)
    exact (carryRow_test hd hR hπ φ z).mul (carryRow_test hd hR hπ ψ z) hS
  refine (((hp v hv).sub (hp 0 h0)).mul_left (w / 2)).congr_fun fun xy => ?_
  unfold preparedParentCarryPairRow
  dsimp only [v]
  ring

/-- When the first white occurrence is a residual column, only its
actual signed cofactors are used to move the sampling sum through
that column. The forest factors may already be included in the
coordinate low functions. All other columns and the second white
occurrence stay on the same signed parent. -/
theorem preparedParentCarryPairRow_hasSum_residualColumn {R d : ℝ} (hd : 0 < d)
    (hR : R ≤ d) (hπ : 2 * d < Real.pi) (w : ℂ)
    {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (j : Fin (n + 1))
    (φ : Fin (n + 1) → JetLowFunction R 1) (ψ : JetLowFunction R 3) :
    let v := preparedParentCarryWhiteOffset
    let D := fun z : ℂ => (M.updateCol j (fun i => (φ i).value z)).det
    HasSum (fun xy : (ℤ × ℤ) × (ℤ × ℤ) => preparedParentCarryPairRow d w xy *
      (D (jetShellSite (-xy.1)) * ψ.value (jetShellSite (-xy.2))))
      ((w / 2) * (D v * ψ.value v - D 0 * ψ.value 0)) := by
  classical
  intro v D
  let C (i : Fin (n + 1)) :=
    (-1 : ℂ) ^ (i.val + j.val) * (M.submatrix i.succAbove j.succAbove).det
  have hD (z : ℂ) : D z = ∑ i, C i * (φ i).value z := by
    unfold D
    rw [Matrix.det_succ_column _ j]
    apply Finset.sum_congr rfl
    intro i _
    have hM : (M.updateCol j (fun k => (φ k).value z)).submatrix i.succAbove j.succAbove =
        M.submatrix i.succAbove j.succAbove := by
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.succAbove_ne j b)]
    rw [hM, Matrix.updateCol_self]
    unfold C
    ring
  have H (i : Fin (n + 1)) := (preparedParentCarryPairRow_hasSum_lowTest hd hR hπ w (φ i) ψ).mul_left (C i)
  have H' := hasSum_sum (s := Finset.univ)
    (fun i (_ : i ∈ Finset.univ) => H i)
  have htotal :
      (∑ i : Fin (n + 1), C i * (w / 2 * ((φ i).value v * ψ.value v - (φ i).value 0 * ψ.value 0))) =
        w / 2 * (D v * ψ.value v - D 0 * ψ.value 0) := by
    simp only [hD, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine (htotal ▸ H').congr_fun fun xy => ?_
  rw [hD, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end TiltedIsing.Impl.Reference.GMT17NativeShell
