-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumSelectedOccurrence
public import TiltedIsing.Impl.Reference.ContinuumHistoryDisplacement
import TiltedIsing.Impl.Reference.GMT17PureLocalShellSmooth
import TiltedIsing.Impl.RG.InfraredCovarianceSpatialDerivatives
import Mathlib.Tactic

/-! # Differentiating the actual selected position in a planar BBF history -/

public section

open MeasureTheory
open scoped FourierTransform

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem differentiable_shellInverseFourierInterpolation
    {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Differentiable ℝ (shellInverseFourierInterpolation f) := by
  let t : ℝ := -1 / (2 * Real.pi)
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let G := VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
    momentumPairingCLM.toLinearMap₁₂ f
  have heq : shellInverseFourierInterpolation f = fun y => N • G (t • y) := by
    funext y
    rw [shellInverseFourierInterpolation_eq_scaledFourierIntegral]
    congr 2 <;> ext <;> simp [t, div_eq_mul_inv, mul_comm]
  rw [heq]
  intro x
  have hG := (VectorFourier.hasFDerivAt_fourierIntegral momentumPairingCLM
    (hf.integrable_of_hasCompactSupport hc) (infrared_compact_first_moment hf hc)
    (t • x)).differentiableAt
  exact (hG.comp x (differentiableAt_id.const_smul t)).const_smul N

/-- Differentiating a selected black or white position in the signed
BBF density gives the derivative of its one selected line. The
relative-position derivative is taken with the sign of the moved
leg, and the other entries and the full residual determinant retain
their original values (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem absorbedPlanarShell_markedDensity_hasDerivAt_moveSelected
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z‖ < 1) (j : ℕ)
    {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V] {q n d : ℕ}
    (A : GaussianOccurrenceFamily V (q + q + n)) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2 * d))) (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length)
    (U W : Fin q → ℤˣ × (ℝ × ℝ)) (k : Fin S.toList.length)
    (black : Bool) (δ : ℝ × ℝ) :
    let i := jetKernelOneStepHistoryBlackEmbedding H k
    let l := jetKernelOneStepHistoryWhiteEmbedding H k
    let C := absorbedPlanarShellCovariance P c j z U W
    let G := shellInverseFourierInterpolation (P.shellMultiplier c j z (U i).1)
    let x := (U i).2 - (W l).2
    let v := if black then δ else -δ
    let C' (a : ℝ) :=
      if black then absorbedPlanarShellCovariance P c j z
        (Function.update U i ((U i).1, (U i).2 + a • δ)) W
      else absorbedPlanarShellCovariance P c j z U
        (Function.update W l ((W l).1, (W l).2 + a • δ))
    let dC := if (U i).1 = (W l).1 then -fderiv ℝ G x v else 0
    let T := C.updateRow i (fun b => if b = l then C i l + dC else C i b)
    HasDerivAt (fun a => referenceUV_markedDensity A id id e (C' a) u S H)
      (referenceUV_markedDensity A id id e T u S H -
        referenceUV_markedDensity A id id e C u S H) 0 := by
  classical
  intro i l C G x v C' dC T
  let f (a : ℝ) := if (U i).1 = (W l).1 then -G (x + a • v) else 0
  have hf : HasDerivAt f dC 0 := by
    by_cases h : (U i).1 = (W l).1
    · have hG : Differentiable ℝ G := differentiable_shellInverseFourierInterpolation
        (P.contDiff_shellMultiplier c hc j hz _).continuous (P.hasCompactSupport_shellMultiplier c hc j z _)
      have ha : HasDerivAt (fun a : ℝ => x + a • v) v 0 := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have ht := ((hG (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 ha).neg
      rw [show dC = -fderiv ℝ G x v by simp only [dC, h, ite_true]]
      simp only [zero_smul, add_zero] at ht
      apply ht.congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun a => by
        simp only [f, h, ite_true, Pi.neg_apply, Function.comp_apply]
    · simpa only [f, dC, h, ite_false] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  have hpath (a : ℝ) : referenceUV_markedDensity A id id e (C' a) u S H =
      referenceUV_markedDensity A id id e
        (C.updateRow i (fun b => if b = l then f a else C i b)) u S H := by
    cases hb : black
    · let col (m : Fin q) :=
        -absorbedPlanarShellEntry P c j z (U m) ((W l).1, (W l).2 + a • δ)
      have hcol : C' a = C.updateCol l col := by
        ext m b
        by_cases h : b = l
        · subst b
          simp [C', C, col, hb, absorbedPlanarShellCovariance]
        · simp [C', C, col, hb, h, absorbedPlanarShellCovariance]
      have hf0 : col i = f a := by
        simp only [f, col, absorbedPlanarShellEntry, G, x, v, hb, Bool.false_eq_true, ite_false]
        split_ifs
        · rw [smul_neg, sub_add_eq_sub_sub, sub_eq_add_neg ((U i).2 - (W l).2)]
        · simp
      rw [hcol, markedDensity_updateCol_selected_eq_entry A e u S hS H C k col]
      change referenceUV_markedDensity A id id e
        (C.updateRow i (fun b => if b = l then col i else C i b)) u S H = _
      rw [hf0]
    · let row (b : Fin q) :=
        -absorbedPlanarShellEntry P c j z ((U i).1, (U i).2 + a • δ) (W b)
      have hrow : C' a = C.updateRow i row := by
        ext m b
        by_cases h : m = i
        · subst m
          simp [C', C, row, hb, absorbedPlanarShellCovariance, Matrix.updateRow_apply]
        · simp [C', C, row, hb, h, absorbedPlanarShellCovariance, Matrix.updateRow_apply]
      have hf0 : row l = f a := by
        simp only [f, row, absorbedPlanarShellEntry, G, x, v, hb, ite_true]
        split_ifs
        · rw [add_sub_right_comm]
        · simp
      rw [hrow, markedDensity_updateRow_selected_eq_entry A e u S hS H C k row]
      change referenceUV_markedDensity A id id e
        (C.updateRow i (fun b => if b = l then row l else C i b)) u S H = _
      rw [hf0]
  rw [funext hpath]
  exact markedDensity_hasDerivAt_selectedEntry A e u S H C k hf

end TiltedIsing.Impl.Reference.Packet7R1
