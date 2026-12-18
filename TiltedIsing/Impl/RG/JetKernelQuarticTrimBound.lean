-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuarticTaylorMass
public import TiltedIsing.Impl.RG.JetKernelTrimWordSupport
import Mathlib.Tactic

/-!
# The complete quartic finite-word trimming bound
 Both flavor and derivative words and every output
position are summed. There are exactly six telescope branches; a
prescribed derivative word contributes no additional multiplicity.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Full quartic coefficient mass bound, with the literal factor six.
The right side is the zero-jet input mass, before degree normalization. -/
theorem JetKernel.quarticTrimCoefficient_mass_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ M : ℝ, 0 < M ∧ ∀ (D : InfraredShellData) (h : ℕ),
        JetSamplingKernel.Valid D (h + 1) →
        ∀ (p : Fin 2 → ℝ × ℝ) (K : JetKernel p),
        (∑ a : Fin 4 → JetLeg, ∑' x : RGAnchoredPositionTuple 3,
          ‖K.quarticTrimCoefficient D (h + 1) a x.val‖ₑ *
            ENNReal.ofReal ((infraredScale D (h + 1)) ^ jetWordOrder a *
              jetPositionWeight κ (infraredScale D (h + 1)) x.val)) ≤
          ENNReal.ofReal (6 * C * M) * ∑ α : Fin 4 → Fin 4,
            ∑' z : RGAnchoredPositionTuple 3,
              ENNReal.ofReal (jetPositionWeight κ (infraredScale D h) z.val) *
                ‖K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val‖ₑ := by
  obtain ⟨C, c, hC, hc, hb⟩ := jetQuarticTaylorTerm_mass_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro κ hκ hκc
  obtain ⟨M, hM, hm⟩ := hb κ hκ hκc
  refine ⟨M, hM, ?_⟩
  intro D h hd p K
  let t := infraredScale D (h + 1)
  let F := fun (α : Fin 4 → Fin 4) (je : Fin 3 × Fin 2) =>
    jetQuarticTaylorTerm (fun z => K.value 4
      (fun i => (α i, JetMultiIndex.zero)) z.val) D (h + 1) je.1 je.2
  let w := fun x : RGAnchoredPositionTuple 3 =>
    ENNReal.ofReal (t * jetPositionWeight κ t x.val)
  have hcoeff (a : Fin 4 → JetLeg) (x : RGAnchoredPositionTuple 3) :
      K.quarticTrimCoefficient D (h + 1) a x.val =
        ∑ je : Fin 3 × Fin 2, if (∀ i, (a i).2 = jetQuarticTaylorWord je.1 je.2 i)
          then F (fun i => (a i).1) je x else 0 := by
    rw [Fintype.sum_prod_type]
    rfl
  have hleft :
      (∑ a : Fin 4 → JetLeg, ∑' x : RGAnchoredPositionTuple 3,
        ‖K.quarticTrimCoefficient D (h + 1) a x.val‖ₑ *
          ENNReal.ofReal (t ^ jetWordOrder a * jetPositionWeight κ t x.val)) =
        ∑ a : Fin 4 → JetLeg, ∑' x : RGAnchoredPositionTuple 3, w x *
          ‖∑ je : Fin 3 × Fin 2,
            if (∀ i, (a i).2 = jetQuarticTaylorWord je.1 je.2 i)
              then F (fun i => (a i).1) je x else 0‖ₑ := by
    apply Finset.sum_congr rfl
    intro a _
    apply tsum_congr
    intro x
    rw [← hcoeff]
    by_cases ha : jetWordOrder a = 1
    · simp only [ha, pow_one, w, mul_comm]
    · rw [K.quarticTrimCoefficient_eq_zero_of_order_ne_one D (h + 1) a ha x.val]
      simp
  rw [hleft]
  calc
    _ ≤ ∑ je : Fin 3 × Fin 2, ∑ α : Fin 4 → Fin 4,
        ∑' x : RGAnchoredPositionTuple 3, w x * ‖F α je x‖ₑ :=
      jetWord_prescribed_mass_le 4
        (fun je : Fin 3 × Fin 2 => jetQuarticTaylorWord je.1 je.2) F w
    _ ≤ ∑ _je : Fin 3 × Fin 2, ∑ α : Fin 4 → Fin 4,
        ENNReal.ofReal (C * M) * ∑' z : RGAnchoredPositionTuple 3,
          ENNReal.ofReal (jetPositionWeight κ (infraredScale D h) z.val) *
            ‖K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val‖ₑ := by
      apply Finset.sum_le_sum
      intro je _
      apply Finset.sum_le_sum
      intro α _
      exact hm D h hd _ je.1 je.2
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul]
      rw [show 6 * C * M = 6 * (C * M) by ring,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
      simp only [mul_assoc, mul_comm, mul_left_comm]

end TiltedIsing.Impl.RG
