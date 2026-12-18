-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTuplePin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTreeLength
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTreeLength
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWeightedTupleBound
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import Mathlib.Tactic

/-! # The original selected lines of a plane fast history carry the length reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3.UVPlaneFastTupleHistory

open Classical Grassmann Lozenge
open scoped ENNReal

variable {r : ℕ} {P : Fin (r+1) → TorusFirstTreesPlanarInput}

/-- The sum of the actual selected fast-line lengths at a bare plane
history, before either of the two subsequent shell contractions. -/
@[expose] noncomputable def selectedLength (h : UVPlaneFastTupleHistory P) : ℝ :=
  let label := firstTreeInputSlotLabel (vacuumBarePlanarWords P)
  let role := firstTreeChoiceRole (fun l => !(label l).2) h.1.val
  let b := firstTreeRoleBlackSlot role h.1.property
  let w := firstTreeRoleWhiteSlot role h.1.property
  let d i j := torusFirstStepModeCoordinates (label (b i)).1 -
    torusFirstStepModeCoordinates (label (w j)).1
  vacuumPlanarContractionLength (fun i j => momentumNorm ((d i j).1, (d i j).2)) h.2.2.val

/-- The fast history length comprises every original primitive's internal
tree as well as the actual selected lines. -/
@[expose] noncomputable def length (h : UVPlaneFastTupleHistory P) : ℝ :=
  (∑ i, vacuumInputConnectingLength (P i)) + h.selectedLength

/-- Spend the fast part of the plane length reserve before summing any
histories. The fast matrix inside the residual integral remains the
bare covariance. The reserve on each primitive is paid separately
from the reserve on the selected fast lines. -/
theorem lengthWeight_mul_mass_le_of_sizeReserve
    (h : UVPlaneFastTupleHistory P) (fast : Pt → ℂ)
    {t s sMax c δ : ℝ} (hs : 0 ≤ s) (hMax : s ≤ sMax) (hc : 0 ≤ c) (hδ : 0 < δ) :
    ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.length))) * h.mass fast fast t ≤
      (∏ i, ENNReal.ofReal (Real.exp (c^2 * sMax / (2*δ)) *
        Real.exp (δ * ((P i).edges.card : ℝ)))) *
        h.mass fast (fun x => (firstIntegrationSpatialWeight (c * Real.sqrt s) x : ℂ) * fast x) t := by
  let label := firstTreeInputSlotLabel (vacuumBarePlanarWords P)
  let role := firstTreeChoiceRole (fun l => !(label l).2) h.1.val
  let b := firstTreeRoleBlackSlot role h.1.property
  let w := firstTreeRoleWhiteSlot role h.1.property
  let disp i j := torusFirstStepModeCoordinates (label (b i)).1 -
    torusFirstStepModeCoordinates (label (w j)).1
  let d : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℝ :=
    fun i j => momentumNorm ((disp i j).1, (disp i j).2)
  let C : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j => fast (disp i j)
  let Cw : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j =>
    (firstIntegrationSpatialWeight (c * Real.sqrt s) (disp i j) : ℂ) * fast (disp i j)
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (vacuumBarePlanarWords P))
    (firstTreeBalancedRoleEnum role h.1.property)
  let hist := h.2.2.val
  let residual := ‖outerResidualIntegral h.2.1.val f.blackVertex f.whiteVertex hist C‖
  let reserve i := Real.exp (c^2 * sMax / (2*δ)) * Real.exp (δ * ((P i).edges.card : ℝ))
  have hpos (i : Fin (r+1)) : 0 ≤ s * vacuumInputConnectingLength (P i) :=
    mul_nonneg hs (vacuumInputConnectingLength_nonneg _)
  have hd (i j : Fin (firstTreeRoleCount role .fastBlack)) : 0 ≤ d i j := momentumNorm_nonneg _
  have hl : 0 ≤ s * h.selectedLength :=
    mul_nonneg hs (vacuumPlanarContractionLength_nonneg d hist hd)
  have hsum := vacuumPlanar_sqrt_sum_le Finset.univ
    (fun i => s * vacuumInputConnectingLength (P i)) hpos
  rw [← Finset.mul_sum] at hsum
  have hres :
      Real.exp (c * Real.sqrt (s * h.length)) ≤
        (∏ i, reserve i) * Real.exp (c * Real.sqrt (s * h.selectedLength)) := by
    have hleft :
        Real.exp (c * Real.sqrt (s * h.length)) ≤
          (∏ i, Real.exp (c * Real.sqrt (s * vacuumInputConnectingLength (P i)))) *
            Real.exp (c * Real.sqrt (s * h.selectedLength)) := by
      rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← mul_add]
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hc
      rw [length, mul_add]
      refine (vacuumPlanar_sqrt_add_le (mul_nonneg hs (Finset.sum_nonneg
        fun _ _ => vacuumInputConnectingLength_nonneg _)) hl).trans ?_
      exact add_le_add_left hsum _
    refine hleft.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    exact Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _) fun i _ =>
      vacuumInputConnectingLength_exp_le_of_sizeReserve (P i) hs hMax hc hδ
  have hline : Real.exp (c * Real.sqrt (s * h.selectedLength)) *
      ‖contractionCovarianceProduct C hist‖ ≤ ‖contractionCovarianceProduct Cw hist‖ := by
    have he : (fun i j => (Real.exp (c * Real.sqrt (s * d i j)) : ℂ) * C i j) = Cw := by
      funext i j
      simp only [Cw, d, C, firstIntegrationSpatialWeight, Real.sqrt_mul hs, mul_assoc]
    rw [← he]
    exact vacuumPlanar_contractionLength_weight_le_weightedProduct C d hist hd hc hs
  have hweighted : Real.exp (c * Real.sqrt (s * h.length)) *
      ‖contractionCovarianceProduct C hist‖ ≤ (∏ i, reserve i) * ‖contractionCovarianceProduct Cw hist‖ :=
    ((mul_le_mul_of_nonneg_right hres (norm_nonneg _)).trans_eq (mul_assoc _ _ _)).trans
      (mul_le_mul_of_nonneg_left hline (Finset.prod_nonneg fun _ _ => by positivity))
  change ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.length))) *
    (ENNReal.ofReal (t ^ h.degree) *
      ENNReal.ofReal (‖contractionCovarianceProduct C hist‖ * residual)) ≤
    (∏ i, ENNReal.ofReal (reserve i)) *
      (ENNReal.ofReal (t ^ h.degree) *
        ENNReal.ofReal (‖contractionCovarianceProduct Cw hist‖ * residual))
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity : ∀ i ∈ Finset.univ, 0 ≤ reserve i),
    ENNReal.ofReal_mul (norm_nonneg (contractionCovarianceProduct C hist)),
    ENNReal.ofReal_mul (norm_nonneg (contractionCovarianceProduct Cw hist))]
  have hw := ENNReal.ofReal_le_ofReal hweighted
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => by positivity : 0 ≤ ∏ i, reserve i)] at hw
  calc
    _ = (ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.length))) *
        ENNReal.ofReal ‖contractionCovarianceProduct C hist‖) *
        (ENNReal.ofReal (t ^ h.degree) * ENNReal.ofReal residual) := by ac_rfl
    _ ≤ (ENNReal.ofReal (∏ i, reserve i) * ENNReal.ofReal ‖contractionCovarianceProduct Cw hist‖) *
        (ENNReal.ofReal (t ^ h.degree) * ENNReal.ofReal residual) := mul_le_mul' hw le_rfl
    _ = _ := by ac_rfl

end TiltedIsing.Impl.RG.Packet3.UVPlaneFastTupleHistory
