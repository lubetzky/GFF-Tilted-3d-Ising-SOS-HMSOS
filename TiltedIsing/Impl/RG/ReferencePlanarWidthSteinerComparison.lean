-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthCoefficientTransfer
public import TiltedIsing.Impl.RG.ReferencePlanarUniformComparison

/-! # Fixed-width Steiner-weight transfer

The torus-to-plane transfer for the Gaussian of any fixed positive width uses
exactly the same local comparison of Steiner weights as the unit-width case.
-/

public section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace TiltedIsing.Impl.RG

/-- At fixed positive width, an eventual torus Steiner-weighted bound passes
to the planar coefficient. -/
theorem referencePlanar_widthCoefficient_steinerWeight_lintegral_le {r q f : ℕ}
    [Nonempty (Fin (r+q))] (w : ℝ) (hw : 0 < w)
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (κ : ℝ) (hκ : 0 ≤ κ) (b : ℝ≥0∞)
    (hb : ∀ᶠ k in atTop, ∫⁻ y, referencePlanar_torusSteinerWeight k κ y
      ∂(referenceUV_torusCoefficient (r := r)
        (w * (referencePlanar_side k / w))
        (mul_pos hw (div_pos (referencePlanar_side_pos k) hw))
        (referencePlanar_widthTorusPotential (referencePlanar_side k / w) w
          (div_pos (referencePlanar_side_pos k) hw) hw) χ α M h n j).variation ≤ b) :
    ∫⁻ y, referencePlanar_steinerWeight κ y
      ∂(referencePlanar_widthCoefficient (r := r) w χ α h n j).variation ≤ b := by
  have : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  exact referencePlanar_widthCoefficient_lintegral_le w hw M h n hM χ α j _
    (referencePlanar_steinerWeight_measurable κ) _ (referencePlanar_steinerWeight_bdd κ)
    (referencePlanar_steinerWeight_eventually_le κ hκ) b hb

/-- The fixed-width weighted coefficient is bounded by the limit inferior of
its torus counterparts. This form permits Fatou's lemma to be applied to the
subsequent sums over orders and field labels. -/
theorem referencePlanar_widthCoefficient_steinerWeight_le_liminf {r q f : ℕ}
    [Nonempty (Fin (r+q))] (w : ℝ) (hw : 0 < w)
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    ∫⁻ y, referencePlanar_steinerWeight κ y
        ∂(referencePlanar_widthCoefficient (r := r) w χ α h n j).variation ≤
      liminf (fun k => ∫⁻ y, referencePlanar_torusSteinerWeight k κ y
        ∂(referenceUV_torusCoefficient (r := r)
          (w * (referencePlanar_side k / w))
          (mul_pos hw (div_pos (referencePlanar_side_pos k) hw))
          (referencePlanar_widthTorusPotential (referencePlanar_side k / w) w
            (div_pos (referencePlanar_side_pos k) hw) hw) χ α M h n j).variation) atTop := by
  have : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  refine referencePlanar_lintegral_variation_le_liminf _ _
    (referencePlanar_widthCoefficient_tendsto w hw M h n hM χ α j) _
    (referencePlanar_steinerWeight_measurable κ) _
    (fun R => Set.univ.pi fun _ => Metric.closedBall (0 : ℝ × ℝ) R)
    (fun R => MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet)
    (fun R R' hRR' => Set.pi_mono fun _ _ =>
      Metric.closedBall_subset_closedBall (by exact_mod_cast hRR')) ?_
    (referencePlanar_steinerWeight_bdd κ) (referencePlanar_steinerWeight_eventually_le κ hκ)
  refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
  obtain ⟨R, hR⟩ := exists_nat_ge (∑ i, ‖y i‖)
  refine ⟨R, fun i _ => mem_closedBall_zero_iff.mpr ?_⟩
  exact (Finset.single_le_sum (fun i _ => norm_nonneg (y i)) (Finset.mem_univ i)).trans hR

end TiltedIsing.Impl.RG
