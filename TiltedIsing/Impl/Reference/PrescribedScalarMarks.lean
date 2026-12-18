-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PrescribedScalarShift
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalReference
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # Change of the pure scalar at prescribed histories -/

public section

open Finset Metric Set

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 Packet7R1

private theorem prescribedScalar_difference_of_coordinate_bounds
    {I : Type*} [Fintype I] [DecidableEq I] (f : ((I → ℂ) × (I → ℂ)) → ℂ)
    (a b : (I → ℂ) × (I → ℂ)) (S : Set ((I → ℂ) × (I → ℂ)))
    (hS : Convex ℝ S) (ha : a ∈ S) (hb : b ∈ S) (Q Z : I → ℝ)
    (hF : ∀ w ∈ S, DifferentiableAt ℂ f w)
    (hQ : ∀ w ∈ S, ∀ k, ‖fderiv ℂ f w (Pi.single k 1, 0)‖ ≤ Q k)
    (hZ : ∀ w ∈ S, ∀ k, ‖fderiv ℂ f w (0, Pi.single k 1)‖ ≤ Z k) :
    ‖f b - f a‖ ≤ ∑ k, (Q k * ‖b.1 k - a.1 k‖ + Z k * ‖b.2 k - a.2 k‖) := by
  let v := b - a
  let p (t : ℂ) := a + t • v
  have hIn (t : ℂ) (ht : t ∈ segment ℝ (0 : ℂ) 1) : p t ∈ S := by
    obtain ⟨u, w, hu, hw, huw, rfl⟩ := ht
    have he : p (u • (0 : ℂ) + w • (1 : ℂ)) = u • a + w • b := by
      change a + (u • (0 : ℂ) + w • (1 : ℂ)) • (b - a) = _
      rw [smul_zero, zero_add, smul_assoc, one_smul, show u = 1 - w by linarith,
        sub_smul, one_smul, smul_sub]
      abel
    rw [he]
    exact hS ha hb hu hw huw
  have hDeriv (t : ℂ) (ht : t ∈ segment ℝ (0 : ℂ) 1) :
      HasDerivAt (fun x => f (p x)) (fderiv ℂ f (p t) v) t :=
    (hF _ (hIn t ht)).hasFDerivAt.comp_hasDerivAt t
      (by simpa only [id_eq, one_smul, p] using ((hasDerivAt_id t).smul_const v).const_add a)
  have hVec : v = ∑ k : I,
      (v.1 k • ((Pi.single k (1 : ℂ)), (0 : I → ℂ)) +
       v.2 k • ((0 : I → ℂ), Pi.single k (1 : ℂ))) := by
    apply Prod.ext
    · simpa only [Prod.fst_sum, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
        using pi_eq_sum_univ' v.1
    · simpa only [Prod.snd_sum, Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
        using pi_eq_sum_univ' v.2
  have hNorm (t : ℂ) (ht : t ∈ segment ℝ (0 : ℂ) 1) :
      ‖fderiv ℂ f (p t) v‖ ≤ ∑ k, (Q k * ‖b.1 k - a.1 k‖ + Z k * ‖b.2 k - a.2 k‖) := by
    rw [hVec, map_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [map_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [map_smul, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hQ _ (hIn t ht) k) (norm_nonneg _)
    · rw [map_smul, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hZ _ (hIn t ht) k) (norm_nonneg _)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hDeriv t ht).hasDerivWithinAt) hNorm (convex_segment (0 : ℂ) 1)
    (left_mem_segment ℝ (0 : ℂ) 1) (right_mem_segment ℝ (0 : ℂ) 1)
  have h0 : p 0 = a := by simp [p]
  have h1 : p 1 = b := by simp [p, v]
  simpa only [h0, h1, sub_zero, norm_one, mul_one] using h

/-- A signed change of both prescribed histories charges a quartic
coordinate once and a ratio coordinate twice in the activity. -/
theorem selectedPrescribedScalar_difference (support : ℝ) (hsupport : 0 < support) :
    ∃ S e₀ η Q Z : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < η ∧ 0 < Q ∧ 0 < Z ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights × DressedSourceParameter s.val b) (e : ℝ),
          0 < e → e ≤ e₀ →
          ∀ J (q z q' z' : Fin (J+1) → ℂ),
            ‖q‖ < 4*e → ‖q'‖ < 4*e → ‖z‖ < η → ‖z'‖ < η →
            let D := packet7C3SelectedChart P i
            ‖criticalComplexPrefixScalar D J (q',z') - criticalComplexPrefixScalar D J (q,z)‖ ≤
              ∑ k : Fin (J+1), memory (3/4) J k.val *
                (Q*e*‖q' k - q k‖ + Z*e^2*‖z' k - z k‖) := by
  obtain ⟨S,e₀,η,_,Q,Z,hS,he₀,hη,_,hQ,hZ,H⟩ := physicalItem4_referenceMarks_on_member support hsupport
  refine ⟨S,e₀,η,Q,Z,hS,he₀,hη,hQ,hZ,?_⟩
  intro W s b P hcap i e he he₀' J q z q' z' hq hq' hz hz' D
  obtain ⟨hAna, hMark⟩ := H W s b P hcap i.1 i.2 e he he₀' J
  let A := movingNativeChart (P.O i.1 i.2)
  let S := ball (0 : Fin (J+1) → ℂ) (4*e) ×ˢ ball (0 : Fin (J+1) → ℂ) η
  let f (u : (Fin (J+1) → ℂ) × (Fin (J+1) → ℂ)) := physicalT2ReferenceScalar A J u.1 u.2
  have h := prescribedScalar_difference_of_coordinate_bounds f (q,z) (q',z') S
    ((convex_ball _ _).prod (convex_ball _ _))
    ⟨mem_ball_zero_iff.mpr hq, mem_ball_zero_iff.mpr hz⟩
    ⟨mem_ball_zero_iff.mpr hq', mem_ball_zero_iff.mpr hz'⟩
    (fun k => Q*e*memory (3/4) J k.val) (fun k => Z*e^2*memory (3/4) J k.val)
    (fun w hw => (hAna w hw).differentiableAt)
    (fun w hw k => ((hMark w hw).2.2 k).1.trans
      (mul_le_mul_of_nonneg_left (physicalItem4_referenceDecay_le J k.val) (by positivity)))
    (fun w hw k => ((hMark w hw).2.2 k).2.trans
      (mul_le_mul_of_nonneg_left (physicalItem4_referenceDecay_le J k.val) (by positivity)))
  simp only [f, physicalItem4_referenceScalar_eq_prefix] at h
  refine h.trans_eq (sum_congr rfl fun k _ => ?_)
  ring

end TiltedIsing.Impl.Reference
