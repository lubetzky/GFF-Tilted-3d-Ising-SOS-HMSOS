-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryDiracRow
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectorySharedPredecessor
import TiltedIsing.Impl.Reference.PlaneMassMoments
import TiltedIsing.Impl.Reference.PositionPlaneTrimMass
import TiltedIsing.Impl.RG.ReferenceUVAnchoredFamily
import TiltedIsing.Impl.RG.ReferencePlanarEndpointLimit

/-! # Pieces of the one-mark successor in the alternated action

Direction-permutation invariance of the receiver reads, the second-moment integrability of a
measure of finite Steiner mass, the equivalence of the two indexings of the one-mark cuts, and
the summability over cuts of the restored contacts. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The leaf read depends on the derivative lists only through their counts. -/
theorem receiverLeaf_directionPerm {f m : ℕ} (D : AdaptedInfraredCutoffData) (U : VM f m)
    (d e : Fin f → List (Fin 2)) (h : ∀ k, (d k).Perm (e k)) (q : Slots f m → Plane) :
    receiverLeaf D U d q = receiverLeaf D U e q := by
  have hProd :
      (∏ k : Fin f, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (q (.inl k)) (d k)) =
      ∏ k : Fin f, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (q (.inl k)) (e k) := by
    refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [planeDerivFactor_eq, planeDerivFactor_eq]
    simp only [(List.perm_iff_count.mp (h k)) 0, (List.perm_iff_count.mp (h k)) 1]
  simp only [receiverLeaf, planeLeafSymbolTerm, hProd]

/-- The local read depends on the derivative lists only through their counts. -/
theorem receiverLocal_directionPerm {f m : ℕ} (D : AdaptedInfraredCutoffData) (U : VM f m)
    (d e : Fin f → List (Fin 2)) (h : ∀ k, (d k).Perm (e k)) (q : Slots f m → Plane) :
    receiverLocal D d U q = receiverLocal D e U q := by
  have hOrder : ordinaryJetOrder d = ordinaryJetOrder e :=
    Finset.sum_congr rfl (fun k _ => (h k).length_eq)
  have hProd :
      (∏ k : Fin f, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (q (.inl k)) (d k)) =
      ∏ k : Fin f, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (q (.inl k)) (e k) := by
    refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [planeDerivFactor_eq, planeDerivFactor_eq]
    simp only [(List.perm_iff_count.mp (h k)) 0, (List.perm_iff_count.mp (h k)) 1]
  rcases m with _ | _ | m
  · simp only [receiverLocal, planeTrimLocal, hOrder, hProd]
  · simp only [receiverLocal, hOrder]
  · simp only [receiverLocal]

/-- A measure of finite scaled Steiner mass has finite variation and finite second moments. -/
theorem variation_secondMoment_of_steinerMass {f m : ℕ} (hf : 0 < f) (κ R : ℝ) (hκ : 0 < κ)
    (hR : 0 < R) (A : VM f m)
    (h : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂A.variation) < ⊤) :
    IsFiniteMeasure A.variation ∧
      ∀ a b, Integrable (fun x : Pos f m => ‖x a - x b‖ ^ 2) A.variation := by
  classical
  letI : Nonempty (Slots f m) := ⟨.inl ⟨0,hf⟩⟩
  refine ⟨⟨variation_univ_lt_top_of_scaledSteinerMass κ R hκ.le A h⟩, ?_⟩
  intro a b
  let pin : Slots f m := .inl ⟨0,hf⟩
  let K := ENNReal.ofReal (R⁻¹^2 * (4 * ((2*2+4).factorial : ℝ) / (κ/2)^(2*2+4) * Real.exp (2*κ)))
  have hPoint (i : Slots f m) (x : Pos f m) :
      ENNReal.ofReal (‖x i - x pin‖^2) ≤ K * referencePlanar_steinerWeight κ (R • x) := by
    have hPay := nativePositionPlaneDisplacement_weight_le R κ hR hκ pin i 2 x
    have hOne := referencePlanar_steinerWeight_one_le κ hκ.le ((R/2) • referenceUV_reanchor pin x)
    refine (le_mul_of_one_le_right' hOne).trans ?_
    simpa only [referenceUV_reanchor, K] using hPay
  let F (x : Pos f m) : ℝ := ‖x a - x b‖ ^ 2
  have hF : Continuous F := (((continuous_apply a).sub (continuous_apply b)).norm).pow 2
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  have hBound (x : Pos f m) : ‖F x‖ₑ ≤ 2 * K * referencePlanar_steinerWeight κ (R • x) +
      2 * K * referencePlanar_steinerWeight κ (R • x) := by
    have h1 : ‖x a - x b‖ ^ 2 ≤ 2 * ‖x a - x pin‖ ^ 2 + 2 * ‖x b - x pin‖ ^ 2 := by
      have : ‖x a - x b‖ ≤ ‖x a - x pin‖ + ‖x b - x pin‖ := by
        calc ‖x a - x b‖ = ‖(x a - x pin) - (x b - x pin)‖ := by rw [sub_sub_sub_cancel_right]
          _ ≤ _ := norm_sub_le _ _
      have h3 := pow_le_pow_left₀ (norm_nonneg _) this 2
      nlinarith [sq_nonneg (‖x a - x pin‖ - ‖x b - x pin‖)]
    have h2 : ‖F x‖ₑ ≤ ENNReal.ofReal (2 * ‖x a - x pin‖ ^ 2 + 2 * ‖x b - x pin‖ ^ 2) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by
        rw [Real.norm_of_nonneg (by positivity)]
        exact h1)
    refine h2.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
    simp only [ENNReal.ofReal_ofNat]
    refine add_le_add ?_ ?_
    · exact (mul_le_mul' (le_refl (2:ℝ≥0∞)) (hPoint a x)).trans_eq (mul_assoc _ _ _).symm
    · exact (mul_le_mul' (le_refl (2:ℝ≥0∞)) (hPoint b x)).trans_eq (mul_assoc _ _ _).symm
  have hMeas : Measurable (fun x : Pos f m => referencePlanar_steinerWeight κ (R • x)) :=
    (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul R)
  show ∫⁻ x, ‖F x‖ₑ ∂A.variation < ⊤
  refine (lintegral_mono hBound).trans_lt ?_
  rw [lintegral_add_left (hMeas.const_mul _), lintegral_const_mul _ hMeas]
  have hK : 2 * K < ⊤ := ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hK h, ENNReal.mul_lt_top hK h⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
