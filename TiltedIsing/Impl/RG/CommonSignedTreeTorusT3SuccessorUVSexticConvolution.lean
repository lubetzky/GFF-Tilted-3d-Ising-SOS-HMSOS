-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPinnedLongMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorPinnedUVOutgoing
import TiltedIsing.Impl.RG.TorusFirstStepImageOutputBudget
import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
import Mathlib.Tactic

/-! # The six original emission lines with one outgoing occurrence pinned -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal

/-- The oriented displacement in an original plane emission line. -/
@[expose] def uvPlaneEmissionDisplacement (white : Bool) (source target : Pt) : Pt :=
  if white then target - source else source - target

private def emissionDisplacementEquiv (white : Bool) (source : Pt) : Pt ≃ Pt :=
  if white then Equiv.subRight source else (Equiv.subRight source).trans (Equiv.neg Pt)

private theorem emissionDisplacementEquiv_apply (white : Bool) (source target : Pt) :
    emissionDisplacementEquiv white source target =
      uvPlaneEmissionDisplacement white source target := by
  cases white <;> simp [emissionDisplacementEquiv, uvPlaneEmissionDisplacement, neg_sub]

private theorem first_le_prod_five (w : Fin 5 → ℝ) (hw : ∀ i, 1 ≤ w i) :
    w 0 ≤ ∏ i, w i := by
  classical
  calc
    _ ≤ w 0 * ∏ i ∈ (Finset.univ : Finset (Fin 5)).erase 0, w i :=
      le_mul_of_one_le_right (zero_le_one.trans (hw 0)) (Finset.one_le_prod₀ fun i _ => hw i)
    _ = _ := Finset.mul_prod_erase _ w (Finset.mem_univ 0)

private theorem sextic_weight_le (p : Fin 6 → Pt) (c : Fin 6 → Bool)
    (x : Fin 5 → Pt) (κ s W : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hspan : firstIntegrationSpatialWeight (κ * Real.sqrt s) (p 1 - p 0) ≤ W) :
    jetPositionWeight κ s ![0,x 0] ≤
      W * ∏ i, firstIntegrationSpatialWeight (κ * Real.sqrt s)
        (uvPlaneEmissionDisplacement (c i) (p i) (Fin.cons (α := fun _ => Pt) 0 x i)) := by
  let a := κ * Real.sqrt s
  let w := firstIntegrationSpatialWeight a
  let d (i : Fin 6) := uvPlaneEmissionDisplacement (c i) (p i) (Fin.cons (α := fun _ => Pt) 0 x i)
  have ha : 0 ≤ a := mul_nonneg hκ (Real.sqrt_nonneg _)
  have hw (z : Pt) : 1 ≤ w z := Real.one_le_exp (mul_nonneg ha (Real.sqrt_nonneg _))
  have horientation (b : Bool) (y z : Pt) : w (uvPlaneEmissionDisplacement b y z) = w (z - y) := by
    cases b
    · change w (y - z) = w (z - y)
      rw [← neg_sub z y]
      exact firstIntegrationSpatialWeight_neg _ _
    · rfl
  have hroot : w (d 0) = w (p 0) := by
    change w (uvPlaneEmissionDisplacement (c 0) (p 0) 0) = _
    rw [horientation, zero_sub]
    exact firstIntegrationSpatialWeight_neg _ _
  change jetPositionWeight κ s ![0,x 0] ≤ W * ∏ i, w (d i)
  refine (pinnedPairWeight_le κ s hκ hs (x 0)).trans ?_
  have hx : x 0 = (p 0 + (x 0 - p 1)) + (p 1 - p 0) := by abel
  have hadd : w (x 0) ≤ w (p 0) * w (x 0 - p 1) * w (p 1 - p 0) := by
    calc
      w (x 0) = w ((p 0 + (x 0 - p 1)) + (p 1 - p 0)) := congrArg w hx
      _ ≤ w (p 0 + (x 0 - p 1)) * w (p 1 - p 0) :=
        firstIntegrationSpatialWeight_add_le a ha _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (firstIntegrationSpatialWeight_add_le a ha _ _) (Real.exp_nonneg _)
  have hfirst : w (d 1) = w (x 0 - p 1) := horientation _ _ _
  rw [← hroot, ← hfirst] at hadd
  refine hadd.trans ?_
  rw [Fin.prod_univ_succ]
  have hp := first_le_prod_five (fun i => w (d i.succ)) (fun i => hw (d i.succ))
  calc
    _ ≤ (w (d 0) * (∏ i : Fin 5, w (d i.succ))) * W :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)) hspan
        (Real.exp_nonneg _)
        (mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _))
    _ = _ := mul_comm _ _

private theorem ofReal_weightedProd (w f : Fin 6 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ENNReal.ofReal (∏ i, w i) * (∏ i, ENNReal.ofReal (f i)) =
      ∏ i, ENNReal.ofReal (w i * f i) := by
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hw i), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (ENNReal.ofReal_mul (hw i)).symm

private theorem sextic_displacement_product_tsum
    (p : Fin 6 → Pt) (c : Fin 6 → Bool) (g : Pt → ℝ≥0∞) (W : ℝ≥0∞) :
    let d (x : Fin 5 → Pt) (i : Fin 6) :=
      uvPlaneEmissionDisplacement (c i) (p i) (Fin.cons (α := fun _ => Pt) 0 x i)
    (∑' x : Fin 5 → Pt, W * ∏ i, g (d x i)) =
      W * g (uvPlaneEmissionDisplacement (c 0) (p 0) 0) * (∑' z, g z)^5 := by
  intro d
  let E := Equiv.piCongrRight (fun i : Fin 5 => emissionDisplacementEquiv (c i.succ) (p i.succ))
  let gpin := g (uvPlaneEmissionDisplacement (c 0) (p 0) 0)
  have he (x : Fin 5 → Pt) (i : Fin 5) : E x i = d x i.succ :=
    emissionDisplacementEquiv_apply _ _ _
  calc
    _ = ∑' x : Fin 5 → Pt, (W * gpin) * ∏ i, g (E x i) := by
      apply tsum_congr
      intro x
      rw [Fin.prod_univ_succ, ← mul_assoc]
      simp only [he]
      rfl
    _ = _ := by
      rw [ENNReal.tsum_mul_left, E.tsum_eq (fun x : Fin 5 → Pt => ∏ i, g (x i)),
        torusFirstStep_imageProduct_tsum]
      simp [gpin]

/-- At a fixed sextic source and specified outgoing order, the two-field
weight is paid by the internal primitive span and the emission lines.
The remaining five emission coordinates are independently summed. -/
theorem uvPlaneSextic_pinnedConvolution_le
    (P : TorusFirstTreesPlanarInput) (v : Fin 6 → ↥(P.support : Set HexVertex))
    (f : Pt → ℂ) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let p (i : Fin 6) := torusFirstStepModeCoordinates (v i).val.1
    let d (x : Fin 5 → Pt) (i : Fin 6) :=
      uvPlaneEmissionDisplacement (v i).val.2 (p i) (Fin.cons (α := fun _ => Pt) 0 x i)
    let g z := ENNReal.ofReal (firstIntegrationSpatialWeight (κ * Real.sqrt s) z * ‖f z‖)
    (∑' x : Fin 5 → Pt, ENNReal.ofReal (jetPositionWeight κ s ![0,x 0]) *
      ∏ i, ENNReal.ofReal ‖f (d x i)‖) ≤
      ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * vacuumInputConnectingLength P))) *
        g (uvPlaneEmissionDisplacement (v 0).val.2 (p 0) 0) * (∑' z, g z)^5 := by
  intro p d g
  let W := Real.exp (κ * Real.sqrt (s * vacuumInputConnectingLength P))
  let w := firstIntegrationSpatialWeight (κ * Real.sqrt s)
  have hspan : w (p 1 - p 0) ≤ W := by
    unfold w W firstIntegrationSpatialWeight
    rw [mul_assoc, ← Real.sqrt_mul hs]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (physicalT3_uvPrimitiveSlotSpan_le_connectingLength P (v 1) (v 0)) hs)) hκ)
  calc
    _ ≤ ∑' x : Fin 5 → Pt, ENNReal.ofReal W * ∏ i, g (d x i) := by
      apply ENNReal.tsum_le_tsum
      intro x
      have h := sextic_weight_le p (fun i => (v i).val.2) x κ s W hκ hs hspan
      change jetPositionWeight κ s ![0,x 0] ≤ W * ∏ i, w (d x i) at h
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl).trans_eq ?_
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]
      exact congrArg (ENNReal.ofReal W * ·)
        (ofReal_weightedProd (fun i => w (d x i)) (fun i => ‖f (d x i)‖) (fun _ => Real.exp_nonneg _))
    _ = _ := sextic_displacement_product_tsum p (fun i => (v i).val.2) g (ENNReal.ofReal W)

end TiltedIsing.Impl.RG.Packet3
