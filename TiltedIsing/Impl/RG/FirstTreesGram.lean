-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationNode
public import TiltedIsing.Impl.RG.ForestFormulaTensor
public import TiltedIsing.Impl.RG.GramHadamardNode
import Mathlib.Tactic

/-! # Gram bounds for the actual marked-tree remainder

Step 3 of the proof of Proposition 5.12 [`st:first-node`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. These estimates retain the actual
occurrence deletions and the actual minimum-path interpolation integral.
They introduce no determinant-bound premise into the cumulant formula.
-/

public section
open Classical MeasureTheory
open scoped BigOperators TensorProduct InnerProductSpace
namespace TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The product of Gram norms of exactly the occurrences left by a
contraction history. In particular, contracted occurrences incur no
residual determinant cost. -/
@[expose] noncomputable def firstTreeResidualGramWeight {q r : ℕ}
    (u v : Fin q → E) (h : ContractionHistory q r) : ℝ :=
  (∏ i, ‖u (contractionResidualBlack h i)‖) *
    ∏ j, ‖v (contractionResidualWhite h j)‖

/-- Minimum-path interpolation preserves the Gram bound of every actual
remaining covariance minor, uniformly in all interpolation parameters. -/
theorem firstTreeResidualDeterminant_le {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (u v : Fin q → E) (s : S → ℝ)
    (h : ContractionHistory q S.toList.length) :
    ‖(wickResidualMatrix S b w (fun i j => ⟪u i, v j⟫_ℂ) s h).det‖ ≤
      firstTreeResidualGramWeight u v h := by
  obtain ⟨a, ha, hn⟩ := forestInterpolation_tensor_gram (H := E)
    (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
    (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S s)
  let U := fun i => u (contractionResidualBlack h i) ⊗ₜ[ℂ]
    a (b (contractionResidualBlack h i))
  let W := fun j => v (contractionResidualWhite h j) ⊗ₜ[ℂ]
    a (w (contractionResidualWhite h j))
  have hm : wickResidualMatrix S b w (fun i j => ⟪u i, v j⟫_ℂ) s h =
      Matrix.of (fun i j => ⟪U i, W j⟫_ℂ) := by
    ext i j
    change _ = ⟪u (contractionResidualBlack h i) ⊗ₜ[ℂ] a (b (contractionResidualBlack h i)),
      v (contractionResidualWhite h j) ⊗ₜ[ℂ] a (w (contractionResidualWhite h j))⟫_ℂ
    rw [ha]
    exact mul_comm _ _
  rw [hm]
  simpa only [firstTreeResidualGramWeight, U, W, hn] using
    gramHadamardNode (q - S.toList.length) U W

/-- The interpolation cube has volume one. Thus taking the integral of
the residual determinant costs no additional factor or factorial. -/
theorem firstTreeResidualIntegral_le {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (u v : Fin q → E) (h : ContractionHistory q S.toList.length) :
    ‖∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S b w (fun i j => ⟪u i, v j⟫_ℂ) s h).det‖ ≤
      firstTreeResidualGramWeight u v h := by
  letI : IsFiniteMeasure (volume.restrict
      (Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1))) :=
    ⟨by simp [Real.volume_Icc_pi]⟩
  have hb := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)))
    (Filter.Eventually.of_forall fun s => firstTreeResidualDeterminant_le S b w u v s h)
  simpa [Real.volume_Icc_pi, Measure.real] using hb

end TiltedIsing.Impl.RG
