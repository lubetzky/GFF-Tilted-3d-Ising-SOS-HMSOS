-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedPinnedRow
import TiltedIsing.Impl.Reference.C3QuarticOccupiedRowVolume
import Mathlib.Tactic

/-! # Pairing one occupied choice with its complete signed history sum -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- For one fixed slot choice, the marked-tree polynomial pairs with
the restored incoming product as the finite sum over precisely its
compatible signed histories. The statement allows any slow support. -/
theorem packet7C3OccupiedTree_pair_eq_sum
    {r m t : ℕ} {f : Fin (r+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) [Fact (0 < s*L)] (j : ℕ) (z : ℂ)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (m+m+t))
    (e : Fin (m+m+t) ≃ JetKernelOneStepInputSlots f)
    (β : ∀ i, Fin (f i) → Bool × Bool) (u : Finset (Fin (2*irDim (2*s) L)))
    (μ : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation] :
    let b (i : Fin m) := e (Fin.castAdd t (Fin.castAdd m i))
    let w (i : Fin m) := e (Fin.castAdd t (Fin.natAdd m i))
    let v (i : Fin t) := e (Fin.natAdd (m+m) i)
    let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let p (x : X) (i : JetKernelOneStepInputSlots f) := x i.1 (.inl i.2)
    let C (x : X) := packet7C3OccupiedProbeMatrix P s L j z
      (fun i => (β (b i).1 (b i).2).1) (fun i => (β (w i).1 (w i).2).1) (p x ∘ b) (p x ∘ w)
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let E (x : X) (i : Fin t) := phiGen (shiftGen
      (packet7C3RetainedPositionProbe (2*s) L (s*L) a (β (v i).1 (v i).2) (p x (v i))))
    let U := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient (s*L) (μ i))
    let M := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ x, gaussianMarkedTreeCoefficient A id id (E x) (C x) u ∂[M; U]) =
      ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        ∫ᵛ x, packet7C3OccupiedSignedRow P s L j z A e β u H.1.val H.2.val x ∂[M; U] := by
  classical
  intro b w v X p C a E U M
  letI restoredFinite (i : Fin (r+1)) :
      IsFiniteMeasure (referenceUV_restoreCoefficient (s*L) (μ i)).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le _ (μ i))
  letI productFinite : IsFiniteMeasure U.variation := referenceUV_coefficientProduct_finite _
  let row (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :=
    packet7C3OccupiedSignedRow P s L j z A e β u H.1.val H.2.val
  have hRow (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :
      U.Integrable (row H) := by
    obtain ⟨hC,B,hB⟩ :=
      packet7C3OccupiedSignedRow_continuous_bounded P s L j z A e β u H.1.val H.1.property H.2.val
    exact Integrable.of_bound hC.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  have hTree (x : X) : gaussianMarkedTreeCoefficient A id id (E x) (C x) u = ∑ H, row H x := by
    rw [gaussianMarkedTreeCoefficient, Fintype.sum_sigma]
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_coe_sort]
    rfl
  simp_rw [hTree]
  exact VectorMeasure.integral_finsetSum _ (fun H _ => hRow H)

end TiltedIsing.Impl.Reference
