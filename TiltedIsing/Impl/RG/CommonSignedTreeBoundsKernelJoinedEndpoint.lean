-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkSteiner
public import TiltedIsing.Impl.RG.JetKernelInitialEmbedding

import TiltedIsing.Impl.RG.JetKernelInitialEndpointBound
import TiltedIsing.Impl.RG.CoefficientRgEndpointScaleShift
import Mathlib.Tactic

/-! # The endpoint budget at the joined spatial weight -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- The dimensionless address mass in the spatial cover weight.
The degree factorial and every scale power of the kernel norm are kept. -/
@[expose] noncomputable def wickJoinedNormAt {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κ b s : ℝ) : ENNReal :=
  ∑' n : ℕ, ENNReal.ofReal (b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
    (Nat.factorial (n + 2) : ENNReal)⁻¹ *
    ∑' a : Fin (n + 2) → JetLeg, ∑' z : RGAnchoredPositionTuple (n + 1),
      ENNReal.ofReal (s ^ jetWordOrder a *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))) *
        ‖K.value (n + 2) a z.val‖ₑ

private theorem physicalJoinedSectorMass_eq
    (W : RenormalizedQuasiparticleInteraction) (κ s : ℝ) (n : ℕ) :
    (∑' a : Fin (n + 2) → JetLeg, ∑' z : RGAnchoredPositionTuple (n + 1),
      ENNReal.ofReal (s ^ jetWordOrder a *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))) *
        ‖W.toJetKernel.value (n + 2) a z.val‖ₑ) =
    ∑ α : Fin (n + 2) → Fin 4, ∑' z : RGAnchoredPositionTuple (n + 1),
      ENNReal.ofReal (‖W.kernel (n + 2) α z.val‖ *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))) := by
  have he (a : Fin (n + 2) → JetLeg) :
      (∑' z : RGAnchoredPositionTuple (n + 1),
        ENNReal.ofReal (s ^ jetWordOrder a *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))) *
          ‖W.toJetKernel.value (n + 2) a z.val‖ₑ) =
      if (∀ i, (a i).2 = JetMultiIndex.zero) then
        ∑' z : RGAnchoredPositionTuple (n + 1),
          ENNReal.ofReal (‖W.kernel (n + 2) (fun i => (a i).1) z.val‖ *
            Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))) else 0 := by
    by_cases ha : ∀ i, (a i).2 = JetMultiIndex.zero
    · have ho : jetWordOrder a = 0 := by
        simp [jetWordOrder, ha, JetMultiIndex.order, JetMultiIndex.zero]
      simp only [if_pos ha, ho, pow_zero, one_mul]
      apply tsum_congr
      intro z
      rw [show W.toJetKernel.value (n + 2) a z.val =
        W.kernel (n + 2) (fun i => (a i).1) z.val by simp [RenormalizedQuasiparticleInteraction.toJetKernel, ha]]
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]
    · have hz (z : RGAnchoredPositionTuple (n + 1)) :
          W.toJetKernel.value (n + 2) a z.val = 0 := by
        simp [RenormalizedQuasiparticleInteraction.toJetKernel, ha]
      simp [ha, hz]
  rw [tsum_fintype]
  simp_rw [he]
  exact jetWord_sum_prescribed_derivatives (M := ENNReal) (n + 2)
    (fun _ => JetMultiIndex.zero) (fun α => ∑' z : RGAnchoredPositionTuple (n + 1),
      ENNReal.ofReal (‖W.kernel (n + 2) α z.val‖ *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))))

/-- Controls the full zero-jet endpoint in the joined spatial
cover weight. The degree reserve is spent directly on the physical
endpoint, without going through a norm that retains only its diameter. -/
theorem wickJoinedNormAt_toJetKernel_le_endpointNorm
    (W : RenormalizedQuasiparticleInteraction) (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) (b : ℝ) (hb : 0 ≤ b) (hbε : b ≤ ε.val⁻¹) :
    wickJoinedNormAt W.toJetKernel κ.val b s.val ≤
      conditionalRGInfraredEndpointNorm ε s κ W.kernel := by
  unfold wickJoinedNormAt conditionalRGInfraredEndpointNorm
  simp only [Real.rpow_eq_pow]
  refine ENNReal.summable.tsum_le_tsum_of_inj (fun n : ℕ => n + 2)
    (by intro a b h; dsimp at h; omega) (fun _ _ => bot_le) ?_ ENNReal.summable
  intro n
  by_cases heven : Even (n + 2)
  · rw [dite_eq_left ⟨by omega, heven⟩, physicalJoinedSectorMass_eq]
    have hmass : (∑ α : Fin (n + 2) → Fin 4, ∑' z : RGAnchoredPositionTuple (n + 1),
      ENNReal.ofReal (‖W.kernel (n + 2) α z.val‖ *
        Real.exp (κ.val * wickSpatialLength (wickSpatialSites s.val z.val)))) ≤
      ⨆ root : (ℤ × ℤ), ∑' α : Fin (n + 2) → Fin 4, ∑' x : Fin (n + 2) → (ℤ × ℤ),
        if x 0 = root then ENNReal.ofReal
          (‖W.kernel (n + 2) α x‖ * (1 + s.val * conditionalRGTupleDiameter x) ^ 2 *
            Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val x)) else 0 := by
      apply le_trans _ (le_iSup _ (0 : (ℤ × ℤ)))
      rw [tsum_fintype]
      apply Finset.sum_le_sum
      intro α _
      have hh := tsum_subtype {x : Fin (n + 2) → (ℤ × ℤ) | x 0 = 0} (fun x => ENNReal.ofReal
        (‖W.kernel (n + 2) α x‖ * (1 + s.val * conditionalRGTupleDiameter x) ^ 2 *
          Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val x)))
      simp only [Set.indicator_apply, Set.mem_setOf_eq] at hh
      rw [← hh]
      apply ENNReal.tsum_le_tsum
      intro z
      apply ENNReal.ofReal_le_ofReal
      have hd := conditionalRGTupleDiameter_nonneg z.val
      have hlen := conditionalRGPositionTreeLength_nonneg s.val z.val
      have hgeom := wickSpatialLength_sites_le_endpointLength (by omega : 0 < n + 2)
        s.val s.property.le z.val
      have he : Real.exp (κ.val * wickSpatialLength (wickSpatialSites s.val z.val)) ≤
          Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val z.val) := by
        apply Real.exp_le_exp.mpr
        exact (mul_le_mul_of_nonneg_left hgeom κ.property.le).trans
          (mul_le_mul_of_nonneg_right (by linarith [κ.property]) hlen)
      have hm : 1 ≤ (1 + s.val * conditionalRGTupleDiameter z.val) ^ 2 := by
        apply one_le_pow₀
        linarith [mul_nonneg s.property.le hd]
      calc
        _ ≤ ‖W.kernel (n + 2) α z.val‖ *
            Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val z.val) :=
          mul_le_mul_of_nonneg_left he (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) hm)
          (Real.exp_nonneg _)
    apply mul_le_mul' _ hmass
    have hd : b ^ (n + 2) ≤ ε.val ^ (-((n + 2 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg ε.property.1.le, Real.rpow_natCast]
      simpa only [inv_pow] using pow_le_pow_left₀ hb hbε (n + 2)
    have hf : (Nat.factorial (n + 2) : ENNReal)⁻¹ ≤ (Nat.factorial (n + 1) : ENNReal)⁻¹ := by
      apply ENNReal.inv_le_inv.mpr
      exact_mod_cast (Nat.factorial_le (show n + 1 ≤ n + 2 by omega))
    have hf' : (Nat.factorial (n + 1) : ENNReal)⁻¹ =
        ENNReal.ofReal ((Nat.factorial (n + 1) : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg s.property.le _))) hf).trans_eq ?_
    rw [hf', ← ENNReal.ofReal_mul (mul_nonneg
      (Real.rpow_nonneg ε.property.1.le _) (Real.rpow_nonneg s.property.le _))]
    congr 1
    push_cast
    simp only [div_eq_mul_inv]
  · rw [dite_eq_right (fun h => heven h.2)]
    have hz (a : Fin (n + 2) → JetLeg) (z : RGAnchoredPositionTuple (n + 1)) :
        W.toJetKernel.value (n + 2) a z.val = 0 :=
      W.toJetKernel.support _ _ (fun h => heven h.2.1) _
    simp only [hz, enorm_zero, mul_zero, tsum_zero, le_refl]

end TiltedIsing.Impl.RG.Packet3
