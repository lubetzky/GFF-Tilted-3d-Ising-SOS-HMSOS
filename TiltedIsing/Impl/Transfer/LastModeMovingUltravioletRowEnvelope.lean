-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletColumn
public import TiltedIsing.Impl.RG.FirstStepFamilyEdges
import Mathlib.Tactic

/-! # A common periodized edge budget for the moving forest rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers

/-- The weighted image row used in the lifted regular forest is dominated
by the periodization of the same planar envelope used in first-step
rooted summation. The bound retains the displacement, with all phases
absent from the absolute mass (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingSelectedColumn_weightedMass_le_of_familyEnvelope
    (T : RGTorusShape) (u v : ℝ) (P : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black = (torusEntropyPatches_cutOpenSelectedPattern T u v P).black)
    (hW : Set.range S.white = (torusEntropyPatches_cutOpenSelectedPattern T u v P).white)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hkernel : ∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement F z x)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (j : Fin n) (x : HexCoord) (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)))
    (hmem : ∀ p, S.patch j = some p →
      ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V)
    (a : ℝ) (ha : a ≤ C.rowExponent) :
    let ST := torusEntropyPatches_quotientPatchSupport T u v P S hB hW
    let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T D.weights y)
    let d := firstBalanceBlackCentre S j - torusFirstStepModeCoordinates (-x)
    let mass (γ : torusFirstStepModePeriodLattice T) :=
      firstIntegrationSpatialWeight a (d + γ.val) *
        ‖∑ i, K i j * lastMode_movingFastPairImage T F z y (S.black i) x γ‖
    let budget (γ : torusFirstStepModePeriodLattice T) :=
      firstIntegrationTreeSpatialWeight C.rowExponent (d + γ.val) * D.envelope (d + γ.val)
    Summable mass ∧ (∑' γ, mass γ) ≤ ∑' γ, budget γ := by
  intro ST K d mass budget
  let τ := torusFirstStepOrientationCharacter y
  let R := torusFirstStepModeCoordinates
  have hcentre : (firstTreePatchBlackPosition S j).1 = firstBalanceBlackCentre S j := by
    simp only [firstTreePatchBlackPosition, firstBalanceBlackCentre]
    split <;> rfl
  have hentry (γ : torusFirstStepModePeriodLattice T) :
      ‖∑ i, K i j * lastMode_movingFastPairImage T F z y (S.black i) x γ‖ ≤ D.envelope (d + γ.val) := by
    let b := R (-x) - γ.val
    have hf : firstStepFamilyBlackKernel S D.weights (dressedSourceFastSpatialMatrixElement F z) j
        (d + γ.val) = firstStepFamilyCovariance D.covariance D.weights member
          (firstNodePatchForm S D.weights j) b := by
      rw [firstStepFamilyPatchForm_covariance, firstStepFamilyBlackKernel]
      apply Finset.sum_congr rfl
      intro i _
      rw [hkernel]
      have harg : firstBalanceBlackCentre S j - (d + γ.val) = b := by
        change firstBalanceBlackCentre S j - (firstBalanceBlackCentre S j - R (-x) + γ.val) = _
        dsimp only [b]
        abel
      rw [harg]
    have he := lastMode_movingSelectedColumnImage_eq_planarKernel T u v P S hB hW
      D.weights y hy₀ hy₁ hy₂ j x V hchart hmem F z γ
    change (∑ i, K i j * lastMode_movingFastPairImage T F z y (S.black i) x γ) =
      ((τ (R x))⁻¹ * witnessMovingPhysicalColumnPhase y S j) *
        (τ⁻¹ γ.val * firstStepFamilyBlackKernel S D.weights
          (dressedSourceFastSpatialMatrixElement F z) j (d + γ.val)) at he
    rw [he, hf]
    have hτ : ‖τ⁻¹ γ.val‖ = 1 := torusFirstStepOrientationCharacter_norm y (-γ.val)
    simp only [norm_mul, norm_inv, τ, torusFirstStepOrientationCharacter_norm, inv_one,
      witnessMoving_physicalColumnPhase_norm, hτ, one_mul]
    have hm := firstStepFamilyPatchCovariance_majorant S D member j b
    rw [hcentre, show firstBalanceBlackCentre S j - b = d + γ.val by
      change firstBalanceBlackCentre S j - (R (-x) - γ.val) =
        firstBalanceBlackCentre S j - R (-x) + γ.val
      abel] at hm
    exact hm
  have hweight (x : HexCoord) :
      firstIntegrationSpatialWeight a x ≤ firstIntegrationTreeSpatialWeight C.rowExponent x := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one))
        C.rowExponent_pos.le)
  have hle (γ : torusFirstStepModePeriodLattice T) : mass γ ≤ budget γ :=
    mul_le_mul (hweight _) (hentry γ) (norm_nonneg _) (Real.exp_nonneg _)
  have hs : Summable budget := D.envelope_summable.comp_injective
    (fun γ₁ γ₂ h => Subtype.ext (add_left_cancel (a := d) h))
  have hsum := hs.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hle
  exact ⟨hsum, hsum.tsum_le_tsum hle hs⟩

end TiltedIsing.Impl.Transfer
