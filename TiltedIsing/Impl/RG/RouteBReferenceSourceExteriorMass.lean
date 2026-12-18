-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceEndpointGeometry
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedExterior

/-! # Exterior projection of the sourced Item 5 endpoint -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem routeB_weightedSourceExteriorMass_le (F : Raw) (n : ℕ)
    (W : (Fin n → JetLeg) × (Fin n → Pt) → ℝ≥0∞)
    (hW : ∀ (π : Equiv.Perm (Fin n)) (a : Fin n → JetLeg) (x : Fin n → Pt),
      W (a ∘ π, x ∘ π) = W (a,x)) :
    (∑' z, W z * ‖jetAntisymmetrize F n z.1 z.2‖ₑ) ≤
      ∑' z, W z * ‖F n z.1 z.2‖ₑ := by
  let Z := (Fin n → JetLeg) × (Fin n → Pt)
  let E (π : Equiv.Perm (Fin n)) : Z ≃ Z :=
    (jetOccurrencePermute π).prodCongr (jetOccurrencePermute π)
  let T (z : Z) := W z * ‖F n z.1 z.2‖ₑ
  let v : ℝ≥0∞ := (n.factorial : ℝ≥0∞)⁻¹
  have hPerm (π : Equiv.Perm (Fin n)) (z : Z) : W (E π z) = W z := hW π z.1 z.2
  have hPoint (z : Z) :
      W z * ‖jetAntisymmetrize F n z.1 z.2‖ₑ ≤ v * ∑ π, T (E π z) := by
    refine (mul_le_mul' le_rfl (jetAntisymmetrize_enorm_le F n z.1 z.2)).trans_eq ?_
    simp only [T, hPerm, ← Finset.mul_sum, v]
    ac_rfl
  calc
    _ ≤ ∑' z, v * ∑ π, T (E π z) := ENNReal.tsum_le_tsum hPoint
    _ = _ := by
      rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      simp only [fun π => (E π).tsum_eq T, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, v]
      rw [ENNReal.inv_mul_cancel (by exact_mod_cast n.factorial_ne_zero) (by simp), one_mul]

/-- Antisymmetrizing the fields cannot increase the exact endpoint
sector mass. The source positions and their anchoring stay fixed. -/
theorem routeB_jointSectorMass_antisymmetrize_le (U : SourceWord → Raw) (κ b s : ℝ)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (n m : ℕ) :
    jointSectorMass (fun e => jetAntisymmetrize (U e)) κ b s n m ≤
      jointSectorMass U κ b s n m := by
  unfold jointSectorMass
  refine iSup_mono fun u => ENNReal.tsum_le_tsum fun e => ?_
  let W (p : (Fin n → JetLeg) × (Fin n → Pt)) :=
    ENNReal.ofReal ((b^n / n.factorial) * s ^ (-engineeringDimension n (m+1)) *
      s ^ jetWordOrder p.1 *
      Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append p.2 (anchor ∘ e.val))))
  let F := U (List.ofFn e.val)
  have hRow (K : Raw) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      ENNReal.ofReal (‖K n a x‖ * (b^n / n.factorial) * s ^ (-engineeringDimension n (m+1)) *
        s ^ jetWordOrder a *
        Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e.val)))) =
      W (a,x) * ‖K n a x‖ₑ := by
    dsimp only [W]
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp only [hRow]
  rw [← ENNReal.tsum_prod, ← ENNReal.tsum_prod]
  exact routeB_weightedSourceExteriorMass_le F n W fun π a x => by
    have hTree := item6_positionTreeLength_append_comp_perm s x (anchor ∘ e.val) π
      (Equiv.refl (Fin (m+1)))
    simp only [Equiv.coe_refl, Function.comp_id] at hTree
    simp only [W, jetWordOrder_comp, hTree]

/-- With the UV divisor bounded below by one half, doubling the field
price pays the normalization on every source sector at the same scale. -/
theorem routeB_jointSectorMass_normalize_le (U : SourceWord → Raw) (κ b s : ℝ)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (n m : ℕ) (q : ℂ) (hq : ‖q⁻¹‖ ≤ 2) :
    jointSectorMass (fun e => sourceRGRawNormalize q (U e)) κ b s n m ≤
      jointSectorMass U κ (2*b) s n m := by
  have hPow : ‖q⁻¹‖ ^ (n/2) ≤ (2 : ℝ)^n :=
    (pow_le_pow_left₀ (norm_nonneg _) hq _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _))
  unfold jointSectorMass
  refine iSup_mono fun u => ENNReal.tsum_le_tsum fun e =>
    ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun x => ?_
  apply ENNReal.ofReal_le_ofReal
  simp only [sourceRGRawNormalize, norm_mul, norm_pow]
  have hFactor :
      ‖q⁻¹‖^(n/2) * ‖U (List.ofFn e.val) n a x‖ * (b^n / n.factorial) ≤
        ‖U (List.ofFn e.val) n a x‖ * ((2*b)^n / n.factorial) := calc
    _ ≤ (2 : ℝ)^n * ‖U (List.ofFn e.val) n a x‖ * (b^n / n.factorial) := by gcongr
    _ = _ := by rw [mul_pow]; ring
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hFactor (Real.rpow_nonneg hs _)) (pow_nonneg hs _))
    (Real.exp_pos _).le

end TiltedIsing.Impl.RG.Packet3
