-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedLift
public import TiltedIsing.Impl.RG.FirstStepFamilyData
import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
import Mathlib.Tactic

/-! # The first-step exterior mass on a principal section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open PhysicalT3Successor

/-- The section lift at either colour and either orientation has the weighted
first-step exterior mass, including its field-unit factor. Positions of other
emitting rows can coincide. -/
theorem uvPrincipalSectionLift_weightedRow_le_of_externalRate
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (y : ι)
    {n m : ℕ} {V : Finset Pt} (ix : Fin m ≃ JetLeg × V)
    (p : Fin 2 → ℝ × ℝ) (c : Fin 2) (x : Fin n → Pt)
    (cScale : ℂ) (reverse : Bool) {b : ℝ} (hb : b ≤ C.externalExponent) :
    let A (i : Fin n) (u : V) := cScale * K.externalKernel y
      (if reverse then u.val - x i else x i - u.val)
    ∀ i, ∑ j, firstIntegrationSpatialWeight b (x i - (ix j).2.val) *
        ‖vacuumPlanarSpatial_sectionLiftWeights V ix p c A i j‖ ≤
      Fintype.card JetLeg * (‖cScale‖ * C.externalMass) := by
  intro A i
  let g (z : Pt) := firstIntegrationSpatialWeight C.externalExponent z * ‖K.externalKernel y z‖
  let d (u : V) : Pt := if reverse then u.val - x i else x i - u.val
  have hd : Function.Injective d := by
    cases reverse
    · exact fun _ _ h => Subtype.ext (sub_right_inj.mp h)
    · exact fun _ _ h => Subtype.ext (sub_left_inj.mp h)
  have hpoint (j : Fin m) :
      firstIntegrationSpatialWeight b (x i - (ix j).2.val) *
        ‖vacuumPlanarSpatial_sectionLiftWeights V ix p c A i j‖ ≤ ‖cScale‖ * g (d (ix j).2) := by
    refine (mul_le_mul_of_nonneg_left (uvSectionLiftWeights_norm_le ix p c A i j)
      (firstIntegrationSpatialWeight_pos _ _).le).trans ?_
    have hw : firstIntegrationSpatialWeight b (x i - (ix j).2.val) ≤
        firstIntegrationSpatialWeight C.externalExponent (d (ix j).2) := by
      have he : firstIntegrationSpatialWeight C.externalExponent (x i - (ix j).2.val) =
          firstIntegrationSpatialWeight C.externalExponent (d (ix j).2) := by
        cases reverse
        · rfl
        · change _ = firstIntegrationSpatialWeight C.externalExponent ((ix j).2.val - x i)
          rw [← neg_sub (x i), firstIntegrationSpatialWeight_neg]
      rw [← he]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))
    rw [show A i (ix j).2 = cScale * K.externalKernel y (d (ix j).2) from rfl, norm_mul]
    simpa only [g, mul_left_comm] using
      mul_le_mul_of_nonneg_right hw (mul_nonneg (norm_nonneg cScale) (norm_nonneg _))
  have hsum : ∑ u : V, g (d u) ≤ C.externalMass := by
    have h := tsum_comp_le_tsum_of_inj (K.external_summable y)
      (fun z => mul_nonneg (firstIntegrationSpatialWeight_pos _ z).le (norm_nonneg _)) hd
    simpa only [tsum_fintype, Function.comp_apply] using h.trans (K.external_mass y)
  calc
    _ ≤ ∑ j, ‖cScale‖ * g (d (ix j).2) := Finset.sum_le_sum fun j _ => hpoint j
    _ = Fintype.card JetLeg * (‖cScale‖ * ∑ u : V, g (d u)) := by
      rw [← ix.symm.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))
      (Nat.cast_nonneg _)

end TiltedIsing.Impl.RG.Packet3
