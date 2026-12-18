-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesLocalGauge
import Mathlib.Tactic

/-! # Weighted lifted rows of the actual external first-step kernel -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The actual external line is the signed sum of its lifted images.
The positive image row is absolutely summable with the same weighted
planar norm, independently of the lifted endpoints and of the twist. -/
theorem torusFirstStep_externalPair_weightedImage_hasSum (D : TorusFirstStepCutoff) :
    ∃ a : ℝ, 0 < a ∧ ∀ (T : RGTorusShape) (y : Fin 3 → ℂ)
      (j : Fin 2) (x z : HexCoord),
    let Γ := torusFirstStepModePeriodLattice T
    let R := torusFirstStepModeCoordinates
    let τ := torusFirstStepOrientationCharacter y
    let f := firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) j
    let pos (γ : Γ) := R (x - z) + γ.val
    let image (γ : Γ) := ((τ (R x))⁻¹ * τ (R z)) * (τ⁻¹ γ.val * f (pos γ))
    let row (γ : Γ) := firstIntegrationSpatialWeight a (pos γ) * ‖image γ‖
    HasSum image (torusFirstStepActualExternalQuotientValue (T := T) D y j
      (↑(R (x - z)) : HexCoord ⧸ Γ)) ∧
    Summable row ∧ (∑' γ, row γ) ≤ firstStepPlanarWeightedNorm a f := by
  obtain ⟨_, a, _, ha, _, hf, _, _, _⟩ := torusFirstStep_twistedKernels_node D
  refine ⟨a, ha, ?_⟩
  intro T y j x z Γ R τ f pos image row
  have hinj : Function.Injective pos := fun _ _ h => Subtype.ext (add_left_cancel h)
  have hτ (p : HexCoord) : ‖τ p‖ = 1 := torusFirstStepOrientationCharacter_norm y p
  have hτinv (p : HexCoord) : ‖τ⁻¹ p‖ = 1 := torusFirstStepOrientationCharacter_norm y (-p)
  have himage (γ : Γ) : ‖image γ‖ = ‖f (pos γ)‖ := by
    simp only [image, norm_mul, norm_inv, hτ, hτinv, inv_one, one_mul]
  have hf₀ : Summable (fun p => ‖f p‖) :=
    (hf j).of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
      le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _)))
  have hsum : Summable (fun γ => ‖image γ‖) := by
    simpa only [himage, Function.comp_def] using hf₀.comp_injective hinj
  refine ⟨hsum.of_norm.hasSum_iff.mpr ?_, ?_⟩
  · rw [torusFirstTrees_actualExternalPair_eq_gaugedLocalImage]
    simp only [image, pos, firstStepTwistedImageSum,
      AddChar.compAddMonoidHom_apply, AddSubgroup.subtype_apply, tsum_mul_left]
    rfl
  · simp only [row, himage]
    exact ⟨(hf j).comp_injective hinj, tsum_comp_le_tsum_of_inj (hf j)
      (fun p => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hinj⟩

/-- The signed external image is the principal line at its two lifted
endpoints. The twist already carried by the image is part of the equality. -/
theorem torusFirstStep_externalPairImage_eq_principal_at_lifts
    (T : RGTorusShape) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (j : Fin 2) (x z : HexCoord) (px pz : rgPeriodLattice T.basis) :
    let R := torusFirstStepModeCoordinates
    let τ := torusFirstStepOrientationCharacter y
    let f := firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) j
    ((τ (R x))⁻¹ * τ (R z)) * (τ⁻¹ (R (px.val - pz.val)) *
      f (R (x - z) + R (px.val - pz.val))) =
      ((τ (R (x + px.val)))⁻¹ * τ (R (z + pz.val))) *
        f (R ((x + px.val) - (z + pz.val))) := by
  intro R τ f
  have hd : R (x - z) + R (px.val - pz.val) =
      R ((x + px.val) - (z + pz.val)) := by
    rw [← map_add]
    congr 1
    abel
  rw [hd, AddChar.inv_apply, ← map_neg, neg_sub, sub_eq_add_neg pz.val px.val]
  simp only [map_add, map_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, mul_inv_rev]
  ring

end TiltedIsing.Impl.RG
