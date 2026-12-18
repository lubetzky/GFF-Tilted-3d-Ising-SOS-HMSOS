-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedPlaneRow
public import TiltedIsing.Impl.RG.ReferencePlanarHistoryLineProduct
import TiltedIsing.Impl.Reference.C3WardVacuumLine
import TiltedIsing.Impl.RG.ReferencePlanarResidualScale
import Mathlib.Tactic

/-! # Fast factors on the central C.3 tree chart -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters

/-- The factor from the transported covariance costs one power of
`√Δ` for each row of the residual determinant. The white-minus-black
line uses the vacuum Gram bound with positions reflected. -/
theorem packet7C3OccupiedResidualIntegral_le
    {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L)
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2) (χ ψ : Fin m → Bool)
    (x y : Fin m → ℝ × ℝ) (S : Finset (ForestPair V)) (b w : Fin m → V)
    (H : ContractionHistory m S.toList.length) :
    let C := packet7C3OccupiedProbeMatrix P s L j z χ ψ x y
    let Γ := P.sqrtDisc * (2 * (192*2/(Real.pi^2*P.sqrtDisc)/2^j))
    ‖∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S b w C t H).det‖ ≤ Γ^(m-S.toList.length) := by
  intro C Γ
  let Q : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k =>
    if χ i = ψ k then -packet7C3WardVacuumPosition P 2 (s*L) j z
      (if χ i then 1 else -1) (-x i - -y k)
    else 0
  have hC : C = (P.sqrtDisc : ℂ) • Q := by
    ext i k
    rw [show C i k = _ from packet7C3OccupiedProbeMatrix_apply P s L hs hL j z χ ψ x y i k]
    simp only [Q, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, neg_sub_neg]
    split_ifs <;> ring
  rw [hC, referencePlanar_residualIntegral_smul, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.sqrtDisc_pos]
  unfold Γ
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg P.sqrtDisc_pos.le _)
  exact packet7C3WardVacuumResidualIntegral_le P 2 (s*L) (by norm_num) (mul_pos hs hL)
    j z hz χ ψ (fun i => -x i) (fun i => -y i) S b w H

/-- For a compatible BBF history each selected fast line pays one
polynomial weight in its actual central coordinate. This bound keeps
the original black and white occurrences of the contraction. -/
theorem packet7C3OccupiedTreeLines_norm_le_on_center
    (G : AdaptedInfraredCutoffData) (j d : ℕ) :
    let P := packet7C3Parameters G
    ∃ K ≥ 0, ∀ (s L : ℝ), 0 < s → 0 < L → 2 ≤ s*L →
      ∀ (z : ℂ), ‖z‖ ≤ 1/2 →
      ∀ {r m t : ℕ} (A : GaussianOccurrenceFamily (Fin (r+1)) (m+m+t))
        (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
        (root : Fin (r+1)) (v : Fin (m+m+t) → ℝ × ℝ)
        (χ ψ : Fin m → Bool) (a : Fin (r+1) → ℝ × ℝ),
    let S := H.1.val
    let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent J (wickSpanningTrees_isTree H.1.property).connected root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
    let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
    let b (i : Fin m) := Fin.castAdd t (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd t (Fin.natAdd m i)
    let offset (i : I) := v (b (ib (k i))) - v (w (iw (k i)))
    let D (i : I) := if A.blackVertex (ib (k i)) = i.val then a i.val + (offset i - a (p i))
      else a (p i) + (offset i - a i.val)
    let x (i : Fin m) := v (b i) + a (A.blackVertex i)
    let y (i : Fin m) := v (w i) + a (A.whiteVertex i)
    (∀ i : I, ‖D i‖ ≤ s*L/2) →
      ‖contractionCovarianceProduct (packet7C3OccupiedProbeMatrix P s L j z χ ψ x y) H.2.val‖ ≤
        ∏ i : I, K/(1 + ‖D i‖)^d := by
  classical
  intro P
  obtain ⟨B,hB,hLine⟩ := packet7C3WardVacuumPosition_norm_le_on_center G 2 (by norm_num) j d
  refine ⟨P.sqrtDisc * B, mul_nonneg P.sqrtDisc_pos.le hB, ?_⟩
  intro s L hs hL hT z hz r m t A H root v χ ψ a S J I p k ib iw b w offset D x y hD
  let line (i l : Fin m) (u : ℝ × ℝ) :=
    if χ i = ψ l then -(P.sqrtDisc : ℂ) * packet7C3WardVacuumPosition P 2 (s*L) j z
      (if χ i then 1 else -1) (-u) else 0
  let C := packet7C3OccupiedProbeMatrix P s L j z χ ψ x y
  have hC : C = fun i l => line i l (x i - y l) := by
    ext i l
    rw [show C i l = _ from packet7C3OccupiedProbeMatrix_apply P s L hs hL j z χ ψ x y i l]
    simp only [line, neg_sub]
  change ‖contractionCovarianceProduct C H.2.val‖ ≤ _
  rw [hC]
  have hExact : contractionCovarianceProduct (fun i l => line i l (x i-y l)) H.2.val =
      ∏ i : I, line (ib (k i)) (iw (k i)) (D i) :=
    referencePlanar_historyLine_covarianceProduct A H root v a line
  rw [hExact, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  simp only [line]
  by_cases hχ : χ (ib (k i)) = ψ (iw (k i))
  · rw [if_pos hχ, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos P.sqrtDisc_pos]
    have hCenter : ‖-D i‖ ≤ s*L/2 := by simpa only [norm_neg] using hD i
    have h := hLine (s*L) hT z hz (if χ (ib (k i)) then 1 else -1) (-D i) hCenter
    rw [norm_neg] at h
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h P.sqrtDisc_pos.le
  · rw [if_neg hχ, norm_zero]
    exact div_nonneg (mul_nonneg P.sqrtDisc_pos.le hB) (pow_nonneg (by positivity) _)

end TiltedIsing.Impl.Reference
