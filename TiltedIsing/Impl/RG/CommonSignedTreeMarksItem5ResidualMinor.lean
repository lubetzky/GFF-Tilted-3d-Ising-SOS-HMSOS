-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5GramDifference

import TiltedIsing.Impl.RG.ForestFormulaTensor
import Mathlib.Tactic

/-! # The surviving Gram factors of an actual interpolated BBF minor -/

public section

open scoped BigOperators InnerProductSpace TensorProduct

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_wickResidual_gram
    {V H : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V) (u : S → ℝ)
    (h : ContractionHistory q S.toList.length) (L R : Fin q → H) :
    ∃ U W : Fin (q - S.toList.length) → H ⊗[ℂ] EuclideanSpace ℂ V,
      wickResidualMatrix S b w (fun i j => ⟪L i, R j⟫_ℂ) u h =
        Matrix.of (fun i j => ⟪U i, W j⟫_ℂ) ∧
      (∀ i, ‖U i‖ = ‖L (contractionResidualBlack h i)‖) ∧
      (∀ j, ‖W j‖ = ‖R (contractionResidualWhite h j)‖) := by
  obtain ⟨a, ha, hna⟩ := forestInterpolation_tensor_gram (H := H)
    (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
    (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S u)
  let U i := L (contractionResidualBlack h i) ⊗ₜ[ℂ] a (b (contractionResidualBlack h i))
  let W j := R (contractionResidualWhite h j) ⊗ₜ[ℂ] a (w (contractionResidualWhite h j))
  refine ⟨U, W, ?_, fun i => hna _ _, fun j => hna _ _⟩
  ext i j
  change _ = ⟪L (contractionResidualBlack h i) ⊗ₜ[ℂ] a (b (contractionResidualBlack h i)),
      R (contractionResidualWhite h j) ⊗ₜ[ℂ] a (w (contractionResidualWhite h j))⟫_ℂ
  rw [ha]
  exact mul_comm _ _

/-- The residual matrix of a Wick history is formed with its original
forest parameters. Interpolating between two shell covariances at the
same forest point leaves the bounds of every surviving row and column
in place. The endpoints and all intermediate minors may be singular. -/
theorem item5_wickResidualConvex_minor_bound
    {V H K : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {q l : ℕ} (S : Finset (ForestPair V)) (b w : Fin q → V)
    (u : S → ℝ) (h : ContractionHistory q S.toList.length)
    (L R : Fin q → H) (L' R' : Fin q → K)
    (B C : Fin q → ℝ) (hL : ∀ i, ‖L i‖ ≤ B i) (hL' : ∀ i, ‖L' i‖ ≤ B i)
    (hR : ∀ i, ‖R i‖ ≤ C i) (hR' : ∀ i, ‖R' i‖ ≤ C i)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (rows cols : Fin l → Fin (q - S.toList.length)) :
    let M := wickResidualMatrix S b w (fun i j => ⟪L i, R j⟫_ℂ) u h
    let M' := wickResidualMatrix S b w (fun i j => ⟪L' i, R' j⟫_ℂ) u h
    ‖((M + (t : ℂ) • (M' - M)).submatrix rows cols).det‖ ≤
      (∏ i, B (contractionResidualBlack h (rows i))) *
        ∏ j, C (contractionResidualWhite h (cols j)) := by
  intro M M'
  obtain ⟨U, W, hm, hU, hW⟩ := item5_wickResidual_gram S b w u h L R
  obtain ⟨U', W', hm', hU', hW'⟩ := item5_wickResidual_gram S b w u h L' R'
  change ‖((wickResidualMatrix S b w (fun i j => ⟪L i, R j⟫_ℂ) u h +
        (t : ℂ) • (wickResidualMatrix S b w (fun i j => ⟪L' i, R' j⟫_ℂ) u h -
          wickResidualMatrix S b w (fun i j => ⟪L i, R j⟫_ℂ) u h)).submatrix rows cols).det‖ ≤ _
  rw [hm, hm']
  exact item5_convexGram_minor_bound U W U' W'
    (B ∘ contractionResidualBlack h) (C ∘ contractionResidualWhite h)
    (fun i => (hU i).le.trans (hL (contractionResidualBlack h i)))
    (fun i => (hU' i).le.trans (hL' (contractionResidualBlack h i)))
    (fun j => (hW j).le.trans (hR (contractionResidualWhite h j)))
    (fun j => (hW' j).le.trans (hR' (contractionResidualWhite h j))) t ht rows cols

end TiltedIsing.Impl.RG.Packet3
