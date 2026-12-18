-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumHistoryMass

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumDeletion
public import TiltedIsing.Impl.RG.FirstTreesEndpointMajorant
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # Count tree lines after estimating the original residual minors -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped InnerProductSpace

private theorem vacuumPlanar_weightedHistory_length_le {q r : ℕ} (h : ContractionHistory q r) : r ≤ q := by
  let e : Fin r ↪ Fin q := ⟨(contractionHistoryBlack h).get ∘
    Fin.cast (contractionHistoryBlack_length h).symm,
    (List.nodup_iff_injective_get.mp (contractionHistoryBlack_nodup h)).comp (Fin.cast_injective _)⟩
  simpa using Fintype.card_le_of_embedding e

private theorem vacuumPlanar_weightedHistory_residualEquiv {q r : ℕ} (hr : r ≤ q)
    (g : Fin (q-r) ↪ Fin q) : ∃ e : Fin (q-r) ⊕ Fin r ≃ Fin q, ∀ i, e (.inl i) = g i := by
  classical
  let E := Set.range g
  have hcard : Fintype.card (Eᶜ : Set (Fin q)) = Fintype.card (Fin r) := by
    rw [Fintype.card_compl_set, Fintype.card_fin, Fintype.card_fin]
    have he : Fintype.card E = q - r := by
      simpa only [E, Fintype.card_fin] using Fintype.card_range g
    rw [he]
    omega
  let e := (Equiv.sumCongr (Equiv.ofInjective g g.injective)
    (Fintype.equivOfCardEq hcard.symm)).trans (Equiv.Set.sumCompl E)
  exact ⟨e, fun _ => rfl⟩

/-- Spatial weights may be put on the selected lines while the residual
integral and patch determinant keep their original covariance. -/
theorem vacuumPlanar_weightedHistoryMass_mul_patch_le_of_gram {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {q r : ℕ}
    (b w : Fin q → Fin (r+1)) (C A weighted : Matrix (Fin q) (Fin q) ℂ)
    (hA : ∀ i j, w i ≠ w j → A i j = 0)
    (hrows : ∀ i, ∑ j, ‖A i j‖ ^ 2 ≤ 3)
    (U W : Fin q → H) (hGram : ∀ i j, (C * A) i j = ⟪U i, W j⟫_ℂ)
    (u v : Fin q → ℝ) (hu : ∀ i, max 1 ‖U i‖ ≤ u i) (hv : ∀ j, max 1 ‖W j‖ ≤ v j) :
    (∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
      ∑ h ∈ compatibleContractionHistories S.toList b w,
        ‖contractionCovarianceProduct weighted h‖ * ‖outerResidualIntegral S b w h C‖) * ‖A.det‖ ≤
      firstTreeEndpointSum b w weighted * (((∏ i, u i) * ∏ j, v j) * Real.exp (2 * r)) := by
  classical
  let cap := ((∏ i, u i) * ∏ j, v j) * Real.exp (2 * r)
  have hcap : 0 ≤ cap := mul_nonneg (mul_nonneg
    (Finset.prod_nonneg fun i _ => zero_le_one.trans ((le_max_left _ _).trans (hu i)))
    (Finset.prod_nonneg fun j _ => zero_le_one.trans ((le_max_left _ _).trans (hv j))))
    (Real.exp_nonneg _)
  unfold firstTreeEndpointSum
  change _ ≤ _ * cap
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro S hS
  have hr := wickSpanningTrees_toList_length S hS
  calc
    _ ≤ ∑ h ∈ compatibleContractionHistories S.toList b w,
        ‖contractionCovarianceProduct weighted h‖ * cap := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro h _
      obtain ⟨e, he⟩ := vacuumPlanar_weightedHistory_residualEquiv (vacuumPlanar_weightedHistory_length_le h)
        (contractionResidualBlack h)
      obtain ⟨f, hf⟩ := vacuumPlanar_weightedHistory_residualEquiv (vacuumPlanar_weightedHistory_length_le h)
        (contractionResidualWhite h)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hmass := vacuumPlanar_residualIntegral_mul_patch_le_of_selectedRowMass
        S b w C A h e f he hf hA U W hGram u v hu hv 3 (fun l => hrows (f (.inr l)))
      rw [hr] at hmass
      simpa only [cap, show (1 + 3 : ℝ) * r / 2 = 2 * r by ring] using hmass
    _ = firstTreeHistoryNormSum S.toList b w weighted * cap := by rw [firstTreeHistoryNormSum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (firstTreeHistoryNormSum_le S.toList b w weighted) hcap

end TiltedIsing.Impl.RG.Packet3

