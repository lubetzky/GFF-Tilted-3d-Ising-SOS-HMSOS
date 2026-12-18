-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTuplePin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSexticConvolution
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSexticConvolution
import TiltedIsing.Impl.RG.TorusFirstStepImageOutputBudget
import Mathlib.Tactic

/-! # Ordered outgoing assignments of a pinned fast plane history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge
open scoped ENNReal

/-- Pin the first ordered outgoing occurrence and sum every other position.
Each free line consumes exactly one lattice mass with its original
orientation. Equal primitive start sites are allowed. -/
theorem uvPlaneTuple_pinnedOutgoingProduct_tsum {n : ℕ}
    (source : Fin (n+1) → HexVertex) (pin : Pt) (g : Pt → ℝ≥0∞) :
    let disp i := uvPlaneEmissionDisplacement (source i).2 (torusFirstStepModeCoordinates (source i).1)
    (∑' x : Fin n → Pt, ∏ i, g (disp i (Fin.cons (α := fun _ => Pt) pin x i))) =
      g (disp 0 pin) * (∑' y, g y)^n := by
  intro disp
  have hline (i : Fin (n+1)) : (∑' x, g (disp i x)) = ∑' y, g y := by
    let e := emissionDisplacementEquiv (source i).2 (torusFirstStepModeCoordinates (source i).1)
    have he (x : Pt) : e x = disp i x := emissionDisplacementEquiv_apply _ _ _
    simp_rw [← he]
    exact e.tsum_eq g
  calc
    _ = ∑' x : Fin n → Pt, g (disp 0 pin) * ∏ i : Fin n, g (disp i.succ (x i)) := by
      exact tsum_congr (fun x => Fin.prod_univ_succ (fun i => g (disp i (Fin.cons (α := fun _ => Pt) pin x i))))
    _ = _ := by
      rw [ENNReal.tsum_mul_left, torusFirstStep_imageProduct_tsum (fun i : Fin n => fun y => g (disp i.succ y))]
      simp_rw [hline]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- At one original fast history the entire free outgoing assignment mass
can be absorbed into its degree radius, leaving one profile at the pin. -/
theorem UVPlaneFastTupleHistory.pinnedOutgoingMass_le_of_profileMass
    {r n : ℕ} {P : Fin (r+1) → TorusFirstTreesPlanarInput}
    (h : UVPlaneFastTupleHistory P) (hd : h.degree = n+1)
    (fast selected : Pt → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (pin : Pt) (g : Pt → ℝ≥0∞) (M : ℝ) (hM : (∑' y, g y) ≤ ENNReal.ofReal M) :
    let v (i : Fin (n+1)) := (h.emitter (Fin.cast hd.symm i)).2
    let disp i := uvPlaneEmissionDisplacement (v i).2 (torusFirstStepModeCoordinates (v i).1)
    (∑' x : Fin n → Pt, h.mass fast selected t *
      ∏ i, g (disp i (Fin.cons (α := fun _ => Pt) pin x i))) ≤
      h.mass fast selected (t * max 1 M) * g (disp 0 pin) := by
  intro v disp
  let C := ENNReal.ofReal (max 1 M)
  have hC : 1 ≤ C := by
    unfold C
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hpow : (∑' y, g y)^n ≤ C^h.degree := by
    rw [hd, pow_succ]
    exact (pow_le_pow_left' (hM.trans (ENNReal.ofReal_le_ofReal (le_max_right 1 M))) n).trans
      (le_mul_of_one_le_right bot_le hC)
  have hrescale :
      h.mass fast selected (t * max 1 M) = C^h.degree * h.mass fast selected t := by
    unfold UVPlaneFastTupleHistory.mass
    rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg ht _),
      ENNReal.ofReal_pow (le_trans zero_le_one (le_max_left _ _))]
    change (ENNReal.ofReal (t^h.degree) * C^h.degree) * _ = C^h.degree * (ENNReal.ofReal (t^h.degree) * _)
    ac_rfl
  rw [ENNReal.tsum_mul_left, uvPlaneTuple_pinnedOutgoingProduct_tsum v pin g, hrescale]
  calc
    _ = (∑' y, g y)^n * (h.mass fast selected t * g (disp 0 pin)) := by ac_rfl
    _ ≤ C^h.degree * (h.mass fast selected t * g (disp 0 pin)) := mul_le_mul' hpow le_rfl
    _ = _ := by rw [mul_assoc]

end TiltedIsing.Impl.RG.Packet3
