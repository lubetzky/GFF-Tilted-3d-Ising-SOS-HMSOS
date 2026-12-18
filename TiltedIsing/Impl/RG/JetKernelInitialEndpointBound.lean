-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelInitialTrimBound
public import TiltedIsing.Impl.RG.JetKernelEndpointWeight
import Mathlib.Tactic

/-!
# The initial endpoint bound on the actual physical interaction

 The initial
interaction is embedded with zero jets, and the norm on the right is
`conditionalRGInfraredEndpointNorm`, with its full label/root sums,
nonroot factorial, Euclidean diameter and minimum-tree weight.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The zero-jet embedding introduces no derivative-word multiplicity
in the initial moment mass. -/
theorem RenormalizedQuasiparticleInteraction.toJetKernel_initialMomentMass
    (W : RenormalizedQuasiparticleInteraction) (κ s : ℝ) (n : ℕ) :
    W.toJetKernel.initialMomentMass κ s n =
      ∑ α : Fin (n + 2) → Fin 4, ∑' z : RGAnchoredPositionTuple (n + 1),
        ENNReal.ofReal (‖W.kernel (n + 2) α z.val‖ * jetInitialMomentWeight κ s z.val) := by
  unfold JetKernel.initialMomentMass
  rw [tsum_fintype]
  have he (a : Fin (n + 2) → JetLeg) :
      (∑' z : RGAnchoredPositionTuple (n + 1), ‖W.toJetKernel.value (n + 2) a z.val‖ₑ *
        ENNReal.ofReal (s ^ jetWordOrder a * jetInitialMomentWeight κ s z.val)) =
      if (∀ i, (a i).2 = JetMultiIndex.zero) then
        ∑' z : RGAnchoredPositionTuple (n + 1),
          ENNReal.ofReal (‖W.kernel (n + 2) (fun i => (a i).1) z.val‖ *
            jetInitialMomentWeight κ s z.val) else 0 := by
    by_cases ha : ∀ i, (a i).2 = JetMultiIndex.zero
    · have ho : jetWordOrder a = 0 := by
        simp [jetWordOrder, ha, JetMultiIndex.order, JetMultiIndex.zero]
      simp only [if_pos ha, ho, pow_zero, one_mul]
      apply tsum_congr
      intro z
      rw [show W.toJetKernel.value (n + 2) a z.val =
        W.kernel (n + 2) (fun i => (a i).1) z.val by simp [toJetKernel, ha]]
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    · have hz (z : RGAnchoredPositionTuple (n + 1)) :
          W.toJetKernel.value (n + 2) a z.val = 0 := by simp [toJetKernel, ha]
      simp [ha, hz]
  simp_rw [he]
  exact jetWord_sum_prescribed_derivatives (M := ENNReal) (n + 2)
    (fun _ => JetMultiIndex.zero) (fun α => ∑' z : RGAnchoredPositionTuple (n + 1),
      ENNReal.ofReal (‖W.kernel (n + 2) α z.val‖ * jetInitialMomentWeight κ s z.val))

set_option backward.isDefEq.respectTransparency false in
/-- The actual initial moment norm is bounded by the manuscript's
endpoint norm whenever the degree reserve is at most epsilon inverse. -/
theorem RenormalizedQuasiparticleInteraction.initialMomentNorm_le_endpointNorm
    (W : RenormalizedQuasiparticleInteraction) (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε.val⁻¹) :
    W.toJetKernel.initialMomentNorm κ.val ρ s.val ≤
      conditionalRGInfraredEndpointNorm ε s κ W.kernel := by
  have hs : 0 < s.val := s.property
  have hκ : 0 < κ.val := κ.property
  unfold JetKernel.initialMomentNorm conditionalRGInfraredEndpointNorm
  simp only [Real.rpow_eq_pow]
  refine ENNReal.summable.tsum_le_tsum_of_inj (fun n : ℕ => n + 2)
    (by intro a b h; dsimp at h; omega) (fun _ _ => bot_le) ?_ ENNReal.summable
  intro n
  by_cases heven : Even (n + 2)
  · rw [dif_pos ⟨by omega, heven⟩]
    have hdegree : ρ ^ (n + 2) ≤ ε.val ^ (-((n + 2 : ℕ) : ℝ)) := by
      rw [Real.rpow_neg ε.property.1.le, Real.rpow_natCast]
      simpa only [inv_pow] using pow_le_pow_left₀ hρ hρε (n + 2)
    have hmass : W.toJetKernel.initialMomentMass κ.val s.val n ≤
        ⨆ root : ℤ × ℤ, ∑' α : Fin (n + 2) → Fin 4, ∑' x : Fin (n + 2) → ℤ × ℤ,
          if x 0 = root then ENNReal.ofReal
            (‖W.kernel (n + 2) α x‖ * (1 + s.val * conditionalRGTupleDiameter x) ^ 2 *
              Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val x)) else 0 := by
      apply le_trans _ (le_iSup _ (0 : ℤ × ℤ))
      rw [W.toJetKernel_initialMomentMass, tsum_fintype]
      apply Finset.sum_le_sum
      intro α _
      have hh := tsum_subtype {x : Fin (n + 2) → ℤ × ℤ | x 0 = 0}
        (fun x => ENNReal.ofReal
          (‖W.kernel (n + 2) α x‖ * (1 + s.val * conditionalRGTupleDiameter x) ^ 2 *
            Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val x)))
      simp only [Set.indicator_apply, Set.mem_setOf_eq] at hh
      rw [← hh]
      apply ENNReal.tsum_le_tsum
      intro z
      apply ENNReal.ofReal_le_ofReal
      have hd := jetPositionDiameter_le_sourceDiameter (by omega : 0 < n + 2) z.val
      have hm : (1 + s.val * (jetPositionDiameter z.val : ℝ)) ^ 2 ≤
          (1 + s.val * conditionalRGTupleDiameter z.val) ^ 2 := by
        apply pow_le_pow_left₀ (by
          have := NNReal.coe_nonneg (jetPositionDiameter z.val)
          positivity)
        exact add_le_add_right (mul_le_mul_of_nonneg_left hd s.property.le) 1
      have hw := jetPositionWeight_le_sourceTreeWeight (by omega : 0 < n + 2)
        κ.val s.val κ.property.le s.property.le z.val
      unfold jetInitialMomentWeight
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hm hw (Real.exp_pos _).le (sq_nonneg _))
        (norm_nonneg _)
    have hf : (Nat.factorial (n + 1) : ENNReal)⁻¹ =
        ENNReal.ofReal ((Nat.factorial (n + 1) : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    rw [hf, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul (ENNReal.ofReal_le_ofReal ?_) hmass bot_le bot_le
    simp only [show n + 2 - 1 = n + 1 from by omega, div_eq_mul_inv]
    norm_num only [Nat.cast_add, Nat.cast_ofNat] at hdegree ⊢
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdegree (Real.rpow_nonneg s.property.le _)) (by positivity)
  · rw [dif_neg (fun h => heven h.2)]
    have hz (a : Fin (n + 2) → JetLeg) (z : RGAnchoredPositionTuple (n + 1)) :
        W.toJetKernel.value (n + 2) a z.val = 0 :=
      W.toJetKernel.support _ _ (fun h => heven h.2.1) _
    simp [JetKernel.initialMomentMass, hz]

/-- The initial bound on the actual zero-jet physical endpoint, with
literal `3 cS E(V0)` and constants independent of degree and range. -/
theorem jetInitialEndpoint_trim_bound :
    ∃ cS c : ℝ, 1 ≤ cS ∧ 0 < c ∧ ∀ κ : {x : ℝ // 0 < x}, κ.val ≤ c →
      ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 →
      ∀ (ε : ConditionalRGDegreeParameter) (ρ : ℝ), 0 ≤ ρ → ρ ≤ ε.val⁻¹ →
      ∀ W : RenormalizedQuasiparticleInteraction,
        (W.toJetKernel.trim D 0).normAt κ.val ρ (infraredScale D 0) ≤
          ENNReal.ofReal (3 * cS) * conditionalRGInfraredEndpointNorm ε
            ⟨infraredScale D 0, div_pos D.dStar.property (by positivity)⟩ κ W.kernel := by
  obtain ⟨cS, c, hcS, hc, hb⟩ := JetKernel.trim_initialMomentNorm_le
  refine ⟨cS, c, hcS, hc, ?_⟩
  intro κ hκ D hD ε ρ hρ hρε W
  apply (hb κ.val κ.property.le hκ D 0 hD ρ W.fermiPoint W.toJetKernel).trans
  exact mul_le_mul_right (W.initialMomentNorm_le_endpointNorm ε
    ⟨infraredScale D 0, div_pos D.dStar.property (by positivity)⟩ κ ρ hρ hρε) _

end TiltedIsing.Impl.RG
