-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ResidualMinor
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksCofactors
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! # A signed residual entry retains its surviving Gram factors -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators InnerProductSpace

/-- For one entry of the exact residual matrix, integrate the signed
cofactor against its covariance difference. The other Gram factors
survive once each, even at a singular forest point. -/
theorem item5_wickResidualEntry_integral_norm_le
    {V H K : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {q d : ℕ} (S : Finset (ForestPair V)) (b w : Fin q → V) (u : S → ℝ)
    (h : ContractionHistory q S.toList.length)
    (L R : Fin q → H) (L' R' : Fin q → K)
    (B C : Fin q → ℝ) (hL : ∀ i, ‖L i‖ ≤ B i) (hL' : ∀ i, ‖L' i‖ ≤ B i)
    (hR : ∀ i, ‖R i‖ ≤ C i) (hR' : ∀ i, ‖R' i‖ ≤ C i)
    (e : Fin (d + 1) ≃ Fin (q - S.toList.length)) (i j : Fin (d + 1)) :
    let M := (wickResidualMatrix S b w (fun i j => ⟪L i, R j⟫_ℂ) u h).submatrix e e
    let M' := (wickResidualMatrix S b w (fun i j => ⟪L' i, R' j⟫_ℂ) u h).submatrix e e
    ‖∫ t in (0 : ℝ)..1, jetGramEntryMark (M + (t : ℂ) • (M' - M)) (M' - M) i j‖ ≤
      ‖(M' - M) i j‖ * ((∏ k, B (contractionResidualBlack h (e (i.succAbove k)))) *
        ∏ k, C (contractionResidualWhite h (e (j.succAbove k)))) := by
  intro M M'
  let bound := ‖(M' - M) i j‖ *
    ((∏ k, B (contractionResidualBlack h (e (i.succAbove k)))) *
      ∏ k, C (contractionResidualWhite h (e (j.succAbove k))))
  change _ ≤ bound
  suffices hconst : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      ‖jetGramEntryMark (M + (t : ℂ) • (M' - M)) (M' - M) i j‖ ≤ bound by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => hconst t (Set.uIoc_subset_uIcc ht))
  intro t ht
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have hm := item5_wickResidualConvex_minor_bound S b w u h L R L' R' B C hL hL' hR hR' t ht
    (e ∘ i.succAbove) (e ∘ j.succAbove)
  rw [jetGramEntryMark, norm_mul, norm_mul, norm_pow]
  simp only [norm_neg, norm_one, one_pow, one_mul]
  exact mul_le_mul_of_nonneg_left hm (norm_nonneg _)

end TiltedIsing.Impl.RG.Packet3
