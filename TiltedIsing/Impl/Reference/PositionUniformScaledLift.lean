-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledContactSigns

public import TiltedIsing.Impl.Reference.SquareChartCoherentLift
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledContactSigns

/-! # The coherent Taylor lift at large period -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem coherentLift_image_eq_zero_of_largePeriod {I : Type*} [Fintype I]
    (x : I → ℝ × ℝ) (pin : I) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (T : ℝ) [Fact (0 < T)],
      ((∑ i, Real.sqrt ‖x i - x pin‖) + ε)^2 + (∑ i, ‖x i - x pin‖) < T →
      ∀ (u : I → ℝ × ℝ),
      u pin = 0 →
      (∀ i, referenceUV_toSquareTorus T (u i) = referenceUV_relativeTorusPositions T pin x i) →
      referenceUV_steinerLength (Finset.univ.image u) ≤
        referenceUV_steinerLength (Finset.univ.image (referenceUV_relativeTorusPositions T pin x)) + ε →
      ∀ i, referenceUV_liftImageIndex T (x i - x pin) (u i) = 0 := by
  classical
  let : Nonempty I := ⟨pin⟩
  let S := ∑ i, Real.sqrt ‖x i - x pin‖
  let M := ∑ i, ‖x i - x pin‖
  intro T _ hT u hpin hq hlen i
  let q := referenceUV_relativeTorusPositions T pin x
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have hqS : referenceUV_steinerLength (Finset.univ.image q) ≤ S := by
    have h := referenceUV_steinerLength_tuple_dist_le q
      (fun _ => (0 : ReferenceUVSquareTorus T))
    rw [Finset.image_const Finset.univ_nonempty, referenceUV_steinerLength_singleton,
      Real.dist_eq, sub_zero, abs_le] at h
    refine h.2.trans (Finset.sum_le_sum fun i _ => ?_)
    rw [dist_zero_right]
    exact Real.sqrt_le_sqrt (referenceUV_toSquareTorus_norm_le T _)
  have hu : ‖u i‖ ≤ (S+ε)^2 := by
    have hdist := referenceUV_sqrt_dist_le_steinerLength
      (Finset.mem_image_of_mem u (Finset.mem_univ i))
      (Finset.mem_image_of_mem u (Finset.mem_univ pin))
    rw [hpin, dist_zero_right] at hdist
    exact (Real.sq_sqrt (norm_nonneg _)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (hdist.trans (hlen.trans (add_le_add hqS le_rfl))) 2)
  let n := referenceUV_liftImageIndex T (x i - x pin) (u i)
  change n = 0
  by_contra hn
  have he : u i = x i - x pin + referenceUV_imageDisplacement T n :=
    referenceUV_add_image_of_quotient_eq T _ _ (hq i)
  have hdiff : referenceUV_imageDisplacement T n = u i - (x i - x pin) := by rw [he]; abel
  have hx : ‖x i - x pin‖ ≤ M :=
    Finset.single_le_sum (f := fun j => ‖x j - x pin‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  exact (not_le_of_gt hT) <| calc
    T ≤ ‖referenceUV_imageDisplacement T n‖ := period_le_norm_nonzero_image T Fact.out n hn
    _ ≤ ‖u i‖ + ‖x i - x pin‖ := by rw [hdiff]; exact norm_sub_le _ _
    _ ≤ (S+ε)^2 + M := add_le_add hu hx

/-- One period threshold works for every first-order trim lift on a fixed
scaled Steiner sublevel. Both the displacement and image sign agree. -/
theorem eventually_scaledCoherentLift_eq_reanchor_on_steinerSublevel
    {f m : ℕ} (pin : Fin f ⊕ Fin m) (r : ℝ) (hr : 0 < r) (B : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ [Fact (0 < T)] [Fact (0 < r*T)]
      (x u : (Fin f ⊕ Fin m) → ℝ × ℝ),
      referenceUV_steinerLength (Finset.univ.image (r • x)) ≤ B →
      u pin = 0 →
      (∀ i, referenceUV_toSquareTorus T (u i) = referenceUV_relativeTorusPositions T pin x i) →
      referenceUV_steinerLength (Finset.univ.image (r • u)) ≤
        referenceUV_steinerLength (Finset.univ.image
          (referenceUV_relativeTorusPositions (r*T) pin (r • x))) + 1 →
      u = referenceUV_reanchor pin x ∧
        referenceUV_liftSign (fun i => referenceUV_liftImageIndex T (x i - x pin) (u i)) = 1 := by
  have hPeriod : Tendsto (fun T : ℝ => r * T) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hr).2 tendsto_id
  let n : ℝ := f + m
  let D := max B 0
  filter_upwards [hPeriod.eventually (eventually_gt_atTop ((n*D+1)^2+n*D^2))]
    with T hT hPos hScale x u hBound hpin hquot hlen
  let y := r • x
  have hD : 0 ≤ D := le_max_right _ _
  have hDist (i : Fin f ⊕ Fin m) : Real.sqrt ‖y i - y pin‖ ≤ D := by
    rw [← dist_eq_norm]
    exact (referenceUV_sqrt_dist_le_steinerLength
      (Finset.mem_image_of_mem y (Finset.mem_univ i))
      (Finset.mem_image_of_mem y (Finset.mem_univ pin))).trans
        (hBound.trans (le_max_left _ _))
  have hS : (∑ i, Real.sqrt ‖y i - y pin‖) ≤ n*D :=
    (Finset.sum_le_sum fun i _ => hDist i).trans_eq (by simp [n])
  have hM : (∑ i, ‖y i - y pin‖) ≤ n*D^2 := by
    calc
      _ ≤ ∑ _ : Fin f ⊕ Fin m, D^2 := Finset.sum_le_sum fun i _ => ?_
      _ = _ := by simp [n]
    exact (Real.sq_sqrt (norm_nonneg (y i-y pin))).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hDist i) 2)
  have hquot' (i : Fin f ⊕ Fin m) : referenceUV_toSquareTorus (r*T) ((r • u) i) =
      referenceUV_relativeTorusPositions (r*T) pin (r • x) i := by
    let n := referenceUV_liftImageIndex T (x i - x pin) (u i)
    have he : u i = (x i - x pin) + referenceUV_imageDisplacement T n :=
      referenceUV_add_image_of_quotient_eq T _ _ (hquot i)
    have hImage : r • referenceUV_imageDisplacement T n =
        referenceUV_imageDisplacement (r*T) n := by
      apply Prod.ext <;> simp [referenceUV_imageDisplacement, mul_assoc]
    change referenceUV_toSquareTorus (r*T) (r • u i) =
      referenceUV_toSquareTorus (r*T) (r • x i - r • x pin)
    rw [he, smul_add, hImage, referenceUV_toSquareTorus_add_image, smul_sub]
  have hThreshold : ((∑ i, Real.sqrt ‖y i-y pin‖) + 1)^2 + (∑ i, ‖y i-y pin‖) < r*T := by
    refine lt_of_le_of_lt ?_ hT
    apply add_le_add _ hM
    have hS₀ : 0 ≤ (∑ i, Real.sqrt ‖y i-y pin‖) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    exact pow_le_pow_left₀ (show 0 ≤ (∑ i, Real.sqrt ‖y i-y pin‖) + 1 by linarith)
      (show (∑ i, Real.sqrt ‖y i-y pin‖) + 1 ≤ n*D+1 by linarith) 2
  have hZero := coherentLift_image_eq_zero_of_largePeriod y pin (by norm_num : (0 : ℝ) ≤ 1)
    (r*T) hThreshold (r • u) (by simp [hpin]) hquot' hlen
  have hu : u = referenceUV_reanchor pin x := by
    funext i
    have he := referenceUV_add_image_of_quotient_eq (r*T) _ _ (hquot' i)
    have hImageZero : referenceUV_imageDisplacement (r*T) 0 = 0 := by
      ext <;> simp [referenceUV_imageDisplacement]
    rw [hZero i, hImageZero, add_zero] at he
    have hCompare : r • u i = r • (x i - x pin) := by
      simpa only [Pi.smul_apply, smul_sub] using he
    have := congrArg (fun z : ℝ × ℝ => r⁻¹ • z) hCompare
    simpa [referenceUV_reanchor, smul_smul, hr.ne'] using this
  refine ⟨hu, ?_⟩
  rw [hu]
  simp [referenceUV_reanchor, referenceUV_liftImageIndex, referenceUV_liftSign,
    referenceDensityTorusImageSign]

end TiltedIsing.Impl.Reference.Packet7R1
