-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesEndpointMajorant
public import TiltedIsing.Impl.RG.FirstTreesSpatial
import Mathlib.Tactic

/-! # Spatial weights before contraction endpoints are relaxed

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Each history is weighted at its actual contracted
occurrences, before the independent endpoint overcount. The weighted
matrix here is used only for this positive comparison; its Gram norms
are never substituted for the original covariance's Gram norms.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Total actual contraction length, retaining the successive row and
column deletions of the Berezin tree formula (Step 5 of the proof of Proposition 5.12 [`st:first-trees`]). -/
noncomputable def firstTreeHistoryCost : {r q : ℕ} →
    (Fin q → FieldOccurrence) → (Fin q → FieldOccurrence) →
    ContractionHistory q r → ℝ
  | 0, _, _, _, _ => 0
  | _+1, 0, _, _, h => nomatch h
  | _+1, _+1, black, white, (i,j,h) =>
      occurrenceEdgeCost (black i) (white j) +
        firstTreeHistoryCost (black ∘ i.succAbove) (white ∘ j.succAbove) h

/-- Entrywise spatially weighted covariance used for the endpoint
majorant, at precisely the original black/white occurrences. -/
noncomputable def firstTreeWeightedCovariance {q : ℕ}
    (C : Matrix (Fin q) (Fin q) ℂ)
    (black white : Fin q → FieldOccurrence) (b : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  fun i j => (Real.exp (b*occurrenceEdgeCost (black i) (white j)) : ℂ)*C i j

theorem firstTreeHistoryCost_nonneg {q r : ℕ}
    (black white : Fin q → FieldOccurrence) (h : ContractionHistory q r) :
    0 ≤ firstTreeHistoryCost black white h := by
  induction r generalizing q with
  | zero => exact le_rfl
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i,j,h⟩
      exact add_nonneg (firstTreeOccurrenceEdgeCost_nonneg _ _) (ih _ _ h)

/-- Exact factorization, before compatibility or distinctness is dropped. -/
theorem firstTreeWeightedCovariance_history_norm {q r : ℕ}
    (C : Matrix (Fin q) (Fin q) ℂ)
    (black white : Fin q → FieldOccurrence) (b : ℝ) (h : ContractionHistory q r) :
    ‖contractionCovarianceProduct (firstTreeWeightedCovariance C black white b) h‖ =
      ‖contractionCovarianceProduct C h‖ *
        Real.exp (b*firstTreeHistoryCost black white h) := by
  induction r generalizing q with
  | zero => simp [contractionCovarianceProduct,firstTreeHistoryCost]
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i,j,h⟩
      change ‖(firstTreeWeightedCovariance C black white b) i j *
          contractionCovarianceProduct
            (firstTreeWeightedCovariance
              (C.submatrix i.succAbove j.succAbove)
              (black ∘ i.succAbove) (white ∘ j.succAbove) b) h‖ = _
      rw [norm_mul,ih]
      simp only [firstTreeWeightedCovariance,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),contractionCovarianceProduct,
        norm_mul,firstTreeHistoryCost,mul_add,Real.exp_add]
      ring

/-- Weighted distinct compatible histories are bounded by independent
weighted endpoints, without losing their individual spatial lengths. -/
theorem firstTreeHistory_weighted_endpoint_bound
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (es : List (ForestPair V)) (b w : Fin q → V)
    (C : Matrix (Fin q) (Fin q) ℂ)
    (black white : Fin q → FieldOccurrence) (a : ℝ) :
    (∑ h ∈ compatibleContractionHistories es b w,
      ‖contractionCovarianceProduct C h‖ * Real.exp (a*firstTreeHistoryCost black white h)) ≤
      (es.map fun e => firstTreeEdgeWeight e b w
        (firstTreeWeightedCovariance C black white a)).prod := by
  simp_rw [← firstTreeWeightedCovariance_history_norm]
  exact firstTreeHistoryNormSum_le es b w _

end TiltedIsing.Impl.RG
