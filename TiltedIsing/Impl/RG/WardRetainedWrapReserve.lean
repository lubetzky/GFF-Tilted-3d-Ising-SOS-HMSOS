-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import TiltedIsing.Impl.Reference.PositionPlaneTrimMass
import TiltedIsing.Impl.Reference.PositionWrapEventually
import Mathlib.Tactic

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- At a retained configuration where wrapping changes the positions
or their boundary sign, the spare Steiner exponent pays the winding
factor for both the wrapped and planar readout maps. -/
theorem wardRetainedWrap_weight_le_of_change {f m : ℕ}
    (T R κ κ' : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] (hR : 0 < R)
    (hκ : 0 ≤ κ) (hReserve : κ ≤ κ') (pin : Fin f ⊕ Fin m)
    (x : (Fin f ⊕ Fin m) → ℝ × ℝ)
    (hChange : referenceUV_wrapReanchor T pin x ≠ referenceUV_reanchor pin x ∨
      referenceUV_liftSign (referenceUV_wrapImages T pin x) ≠ 1) :
    let W := referenceUV_torusSteinerWeight (R*T) κ
    let d := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4))))
    W (R • referenceUV_wrapReanchor T pin x) ≤ d*referencePlanar_steinerWeight κ' (R • x) ∧
    W (R • referenceUV_reanchor pin x) ≤ d*referencePlanar_steinerWeight κ' (R • x) := by
  classical
  intro W d
  letI : Nonempty (Fin f ⊕ Fin m) := ⟨pin⟩
  have hFar : ∃ i, T/4 < ‖x i - x pin‖ := by
    by_contra! hc
    obtain ⟨he, hi⟩ := referencePlanar_wrapReanchor_eq_of_close T pin x hc
    apply hChange.elim
    · exact fun h => h he
    · intro h
      rw [hi, referenceUV_liftSign_zero] at h
      exact h rfl
  obtain ⟨i, hi⟩ := hFar
  let X := Finset.univ.image (fun k => R • x k)
  have hLen : Real.sqrt (R*(T/4)) ≤ referenceUV_steinerLength X := by
    have hs : {R • x i, R • x pin} ⊆ X := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ pin)
    have ht : X.Nonempty := ⟨R • x pin, Finset.mem_image_of_mem _ (Finset.mem_univ pin)⟩
    refine le_trans ?_ (referenceUV_steinerLength_mono ht hs)
    rw [referenceUV_steinerLength_pair, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hR.le]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hi.le hR.le)
  have hPay : referencePlanar_steinerWeight κ (R • x) ≤ d*referencePlanar_steinerWeight κ' (R • x) := by
    change ENNReal.ofReal (referenceUV_steinerWeight κ X) ≤
      d*ENNReal.ofReal (referenceUV_steinerWeight κ' X)
    rw [show d = ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4)))) from rfl,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    unfold referenceUV_steinerWeight
    rw [← mul_left_comm, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hLen (show 0 ≤ 2*(κ'-κ) by linarith)]
  refine ⟨(referencePlanar_scaledTorusSteinerWeight_wrap_le_planar T R κ hκ pin x).trans hPay, ?_⟩
  have hr : R • referenceUV_reanchor pin x = referenceUV_reanchor pin (R • x) := by
    funext k
    exact smul_sub R _ _
  rw [hr]
  exact (referencePlanar_torusSteinerWeight_le_planar (R*T) κ hκ _).trans
    ((nativePositionPlanarSteinerWeight_reanchor_le κ hκ pin _).trans hPay)

end TiltedIsing.Impl.RG.Weak51.WardMerger
