-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalShellGram
public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerUniformShell
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import Mathlib.Tactic

/-! # The merger row bounds `G'` for the outer-to-native correction pairing

The parent split of the unary correction pairs the plane section with
`sourceRGShellPairing O (movingNativeCorrectionSymbol O)` on the outer chart `O` of a 
member, at the outer scale `infraredScale O.shell 0`, which is the scale `s` of the member (the
jet `JetKernel.localize O.shell.p s (coefficientRgCompensatingJet y)` of the parent split is
localized at the same scale). The symbol of this pairing has the rescaled Gevrey jets of
`movingNativeCorrection_physicalJets_of_supportBound`, so the common merger bounds of
`sourceRGShellPairing_mergerBounds_of_rescaledJets` apply, with constants depending on the
geometric support only. Merger row bounds are monotone in the spatial exponent and in the three
constants (`SourceMergerRowBounds.monoConstants`).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Weak51
open scoped InnerProductSpace

/-- The line weight is monotone in the spatial exponent. -/
theorem uvPlaneExit_lineWeight_mono {κ κ' s : ℝ} (hκ : κ' ≤ κ) (x : ℤ × ℤ) :
    jetKernelOneStepLineWeight κ' s x ≤ jetKernelOneStepLineWeight κ s x :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _))

/-- Merger row bounds weaken: a smaller spatial exponent and larger constants. -/
noncomputable def _root_.TiltedIsing.Impl.RG.SourceMergerRowBounds.monoConstants
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ κ' s Ci Ci' Cg Cg' Cp Cp' : ℝ}
    (G : SourceMergerRowBounds g κ s Ci Cg Cp) (hκ0 : 0 ≤ κ') (hκ : κ' ≤ κ)
    (hCi : Ci ≤ Ci') (hCg : Cg ≤ Cg') (hCp : Cp ≤ Cp') :
    SourceMergerRowBounds g κ' s Ci' Cg' Cp' := by
  letI := G.normedGroup
  letI := G.innerSpace
  refine ⟨G.gramSpace, G.left, G.right, G.scale_pos, hκ0, G.int_pos.trans_le hCi,
    G.gram_pos.trans_le hCg, G.gram, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (G.left_le l).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hCg G.scale_pos.le))
  · intro m
    exact (G.right_le m).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hCg G.scale_pos.le))
  · intro l m
    obtain ⟨hs, hb⟩ := G.line l m
    have hle (x : ℤ × ℤ) : ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ' s x ≤
        ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x :=
      mul_le_mul_of_nonneg_left (uvPlaneExit_lineWeight_mono hκ x) (norm_nonneg _)
    have hnn (x : ℤ × ℤ) : 0 ≤ ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ' s x :=
      mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    have hsum : Summable (fun x : ℤ × ℤ =>
        ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ' s x) :=
      Summable.of_nonneg_of_le hnn hle hs
    refine ⟨hsum, ?_⟩
    calc (∑' x, ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ' s x)
        ≤ ∑' x, ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x :=
          hsum.tsum_le_tsum hle hs
      _ ≤ Ci / s := hb
      _ ≤ Ci' / s := div_le_div_of_nonneg_right hCi G.scale_pos.le
  · intro l m
    exact (mul_le_mul_of_nonneg_left (uvPlaneExit_lineWeight_mono hκ _) (norm_nonneg _)).trans
      ((G.point l m).trans (mul_le_mul_of_nonneg_right hCp G.scale_pos.le))

/-- **`G'` for the correction pairing of the parent split.** There are `cap, κ₁, Ci, Cg, Cp > 0`,
depending only on the geometric support, such that for every member of this support at
a scale `s ≤ cap`, every weight `i`, every dressed parameter `y` and every `κ ∈ [0, κ₁]`, the
rescaled pairing `sourceRGShellPairing O (movingNativeCorrectionSymbol O)` of the outer chart
`O = P.O i y` has merger row bounds at `(κ, s, Ci, Cg, Cp)`. -/
theorem uvPlaneExit_outerCorrection_rowBounds (support : ℝ) (hsupport : 0 < support) :
    ∃ cap κ₁ Ci Cg Cp : ℝ, 0 < cap ∧ 0 < κ₁ ∧ 0 < Ci ∧ 0 < Cg ∧ 0 < Cp ∧
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (κ : ℝ), 0 ≤ κ → κ ≤ κ₁ →
      Nonempty (SourceMergerRowBounds (sourceRGRescaledPairing
        (sourceRGShellPairing (P.O i y) (movingNativeCorrectionSymbol (P.O i y))) s.val)
        κ s.val Ci Cg Cp) := by
  obtain ⟨I, M, S, A, R, E, Q, hI, hM, hS, hA, hR, hE, hQ, hPhys⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  obtain ⟨κ₁, Ci, Cg, Cp, hκ₁, hCi, hCg, hCp, hPair⟩ :=
    sourceRGShellPairing_mergerBounds_of_rescaledJets I A R hI hA hR
  refine ⟨min S 1, κ₁, Ci, Cg, Cp, lt_min hS one_pos, hκ₁, hCi, hCg, hCp, ?_⟩
  intro W s b P hs i y κ hκ hκle
  obtain ⟨hinv, _, _, hJets⟩ := hPhys i.val (P.fast i) rfl (P.support_eq i).le
    (hs.trans (min_le_left _ _)) y (P.O i y) (P.chart i y)
  have hscale : infraredScale (P.O i y).shell 0 = s.val := by
    have h := (P.chart i y).1
    simp only [infraredScale, pow_zero, div_one]
    rw [h]
    rfl
  obtain ⟨hBounds, hpoint⟩ := hPair (P.O i y) 0 (movingNativeCorrectionSymbol (P.O i y)) hinv
    (by rw [hscale]; exact hs.trans (min_le_right _ _))
    (fun w => (movingNativeCorrection_regular (P.O i y) w).1)
    (fun w => (movingNativeCorrection_regular (P.O i y) w).2) hJets
  obtain ⟨Q'⟩ := hBounds.1.2
  let Q'' := Q'.shrinkSpatialExponent hκ hκle
  have hpoint' : ∀ l m, ‖(sourceRGShellPairing (P.O i y)
      (movingNativeCorrectionSymbol (P.O i y))).value l m‖ *
      jetKernelOneStepLineWeight κ (infraredScale (P.O i y).shell 0) (l.2 - m.2) ≤
      Cp * (infraredScale (P.O i y).shell 0) ^ (1 + (l.1.2.order + m.1.2.order)) :=
    fun l m => (mul_le_mul_of_nonneg_left (uvPlaneExit_lineWeight_mono hκle _)
      (norm_nonneg _)).trans (hpoint l m)
  have h := SourceMergerRowBounds.ofRescaled Q'' hpoint'
  rw [hscale] at h
  exact ⟨h⟩

end TiltedIsing.Impl.RG.Packet3
