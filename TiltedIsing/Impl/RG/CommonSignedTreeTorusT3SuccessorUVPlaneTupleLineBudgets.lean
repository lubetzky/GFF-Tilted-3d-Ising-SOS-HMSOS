-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyData
public import TiltedIsing.Impl.RG.TorusFirstTreesProjectedInputs
public import TiltedIsing.Impl.Trees.RootedTree
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRootedReserve
import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
import Mathlib.Tactic

/-! # Weighted row masses for the actual bare-fast and external kernels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge
open scoped ENNReal

/-- The first-step family supplies the degree-radius cost of every free
emission, including the same spatial reserve as the pinned line. -/
theorem uvPlaneTuple_emissionMass_le_of_externalExponent
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (z : ι) {a : ℝ} (ha : a ≤ C.externalExponent) :
    (∑' x, ENNReal.ofReal (firstIntegrationSpatialWeight a x * ‖K.externalKernel z x‖)) ≤
      ENNReal.ofReal C.externalMass := by
  refine (ENNReal.tsum_le_tsum (g := fun x =>
    ENNReal.ofReal (firstIntegrationSpatialWeight C.externalExponent x * ‖K.externalKernel z x‖))
    fun x => ENNReal.ofReal_le_ofReal ?_).trans ?_
  · exact mul_le_mul_of_nonneg_right (firstIntegrationSpatialWeight_mono ha x) (norm_nonneg _)
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun x =>
      mul_nonneg (show 0 ≤ firstIntegrationSpatialWeight C.externalExponent x from Real.exp_nonneg _)
        (norm_nonneg _)) (K.external_summable z)]
    exact ENNReal.ofReal_le_ofReal (K.external_mass z)

/-- The ordinary member envelope pays the spatial reserve on each
selected fast line. The Gram estimate for the bare residual block is
independent of this line mass. -/
theorem uvPlaneTuple_selectedFastMass_le_of_rowExponent
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (z : ι) {a : ℝ} (ha : a ≤ C.rowExponent) :
    (∑' x, ENNReal.ofReal ‖(firstIntegrationSpatialWeight a x : ℂ) * K.covariance.kernel z x‖) ≤
      ENNReal.ofReal C.rowMass := by
  have hw (x : ℤ × ℤ) :
      firstIntegrationSpatialWeight a x ≤ firstIntegrationTreeSpatialWeight C.rowExponent x := by
    refine (firstIntegrationSpatialWeight_mono ha x).trans ?_
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) C.rowExponent_pos.le
  refine (ENNReal.tsum_le_tsum (g := fun x =>
    ENNReal.ofReal (firstIntegrationTreeSpatialWeight C.rowExponent x * K.envelope x)) fun x => ?_).trans ?_
  · apply ENNReal.ofReal_le_ofReal
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ firstIntegrationSpatialWeight a x from Real.exp_nonneg _)]
    exact mul_le_mul (hw x) (K.ordinary_le z x) (norm_nonneg _) (Real.exp_nonneg _)
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun x =>
      mul_nonneg (show 0 ≤ firstIntegrationTreeSpatialWeight C.rowExponent x from Real.exp_nonneg _)
        (K.envelope_nonneg x)) K.envelope_summable]
    exact ENNReal.ofReal_le_ofReal K.envelope_mass

/-- The rooted support factor costs at most twice its rate per primitive
edge. Thus the chosen size reserve in the cold incident patch cap pays
both the rooted series and the emitted-degree reserve. -/
theorem uvPlaneTuple_rootedActivity_le_of_incidentCap
    (A : TorusFirstTreesPlanarInput → ℝ≥0∞) {u η v R C : ℝ}
    (hv : 0 ≤ v) (hR : η + 2 * (u * Real.exp 1) + 2 * v ≤ R)
    (δ : ℝ≥0∞)
    (hδ : ∀ x : HexVertex, (∑' p : TorusFirstTreesPlanarInput, if x ∈ p.support then
      ENNReal.ofReal (Real.exp (R * (p.edges.card : ℝ))) * A p else 0) ≤ δ)
    (x : HexVertex) :
    (∑' p : TorusFirstTreesPlanarInput, if x ∈ p.support then
      ENNReal.ofReal (Real.exp C * Real.exp (η * (p.edges.card : ℝ))) *
        (ENNReal.ofReal (Real.exp ((2 * (u * Real.exp 1)) * (p.edges.card : ℝ))) * A p) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) p.support
      else 0) ≤ ENNReal.ofReal (Real.exp C) * δ := by
  refine le_trans ?_ (mul_le_mul' le_rfl (hδ x))
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro p
  by_cases hp : x ∈ p.support
  · rw [ite_eq_left hp, ite_eq_left hp, firstTreeExpWeight_ofReal v hv]
    have hcard : p.support.card ≤ 2 * p.edges.card := by
      rcases p with p | e
      · rw [TorusFirstTreesPlanarInput.support, TorusFirstTreesPlanarInput.edges,
          rgPlanarPatternSupportFinset_card, rgPlanarPatternEdges_card]
      · simp only [TorusFirstTreesPlanarInput.support, TorusFirstTreesPlanarInput.edges,
          Finset.card_singleton, mul_one]
        exact (Finset.card_insert_le _ _).trans (by simp)
    have he : v * (p.support.card : ℝ) ≤ (2*v) * (p.edges.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (show (p.support.card : ℝ) ≤ 2 * (p.edges.card : ℝ)
        by exact_mod_cast hcard) hv
      linarith only [h]
    let n := (p.edges.card : ℝ)
    have hexp :
        ENNReal.ofReal (Real.exp (η*n)) *
          ENNReal.ofReal (Real.exp ((2*(u*Real.exp 1))*n)) *
          ENNReal.ofReal (Real.exp (v * (p.support.card : ℝ))) ≤
            ENNReal.ofReal (Real.exp (R*n)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (η + 2 * (u * Real.exp 1) + 2 * v) * n := by dsimp only [n]; nlinarith only [he]
        _ ≤ _ := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg _)
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    calc
      _ = (ENNReal.ofReal (Real.exp C) * A p) *
          (ENNReal.ofReal (Real.exp (η*n)) *
            ENNReal.ofReal (Real.exp ((2*(u*Real.exp 1))*n)) *
            ENNReal.ofReal (Real.exp (v * (p.support.card : ℝ)))) := by dsimp only [n]; ac_rfl
      _ ≤ _ := (mul_le_mul' le_rfl hexp).trans_eq (by dsimp only [n]; ac_rfl)
  · rw [ite_eq_right hp, ite_eq_right hp, mul_zero]

end TiltedIsing.Impl.RG.Packet3
