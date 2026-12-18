-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarCommonGram
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWindingEnvelope
import Mathlib.Tactic

/-! # Normalized residual comparison

A relative error before Gram normalization gives the same error on the unit
Gram matrices, allowing the factorial-free marked residual estimate.
-/

public section
open MeasureTheory
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Compare normalized BBF residual integrals from a common positive Gram
scale and an entrywise relative covariance error. -/
theorem referencePlanar_residual_unit_sub_le_of_relative
    {V H E : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {q : ℕ} (S : Finset (ForestPair V)) (b w : Fin q → V)
    (hS : S ∈ wickSpanningTrees (V := V))
    (h : ContractionHistory q S.toList.length)
    (A B : Fin q → H) (A' B' : Fin q → E)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hA' : ∀ i, ‖A' i‖ ≤ 1) (hB' : ∀ i, ‖B' i‖ ≤ 1)
    (a e : ℝ) (ha : 0 < a)
    (he : ∀ i j, ‖(a : ℂ) * ⟪A' (contractionResidualBlack h i),
        B' (contractionResidualWhite h j)⟫_ℂ -
      (a : ℂ) * ⟪A (contractionResidualBlack h i),
        B (contractionResidualWhite h j)⟫_ℂ‖ ≤ a * e) :
    let C : Matrix (Fin q) (Fin q) ℂ := fun i j => ⟪A i, B j⟫_ℂ
    let C' : Matrix (Fin q) (Fin q) ℂ := fun i j => ⟪A' i, B' j⟫_ℂ
    let J (D : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S b w D t h).det
    ‖J C' - J C‖ ≤ ((q - S.toList.length : ℕ) : ℝ)^2 * e := by
  apply wickResidualIntegral_sub_le S b w hS h A B A' B' hA hB hA' hB' e
  intro i j
  have hh := he i j
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at hh
  nlinarith

end TiltedIsing.Impl.RG
