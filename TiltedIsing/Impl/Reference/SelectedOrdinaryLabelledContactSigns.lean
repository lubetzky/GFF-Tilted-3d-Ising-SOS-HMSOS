-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledQuarticLift
import all TiltedIsing.Impl.RG.ReferenceUVBubbleSmoothing
import TiltedIsing.Impl.Reference.ContinuumIncomingLimit
import TiltedIsing.Impl.RG.ReferenceUVTorusWrappedMeasure
import Mathlib.Tactic

/-! # Large-period stability of the local Taylor chart -/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem period_le_norm_nonzero_image (T : ℝ) (hT : 0 < T) (n : ℤ × ℤ)
    (hn : n ≠ 0) : T ≤ ‖referenceUV_imageDisplacement T n‖ := by
  have hint (k : ℤ) (hk : k ≠ 0) : T ≤ ‖T * (k : ℝ)‖ := by
    have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hk
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hT]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hk' hT.le
  by_cases h₁ : n.1 = 0
  · have h₂ : n.2 ≠ 0 := fun h₂ => hn (Prod.ext h₁ h₂)
    exact (hint n.2 h₂).trans (norm_snd_le (referenceUV_imageDisplacement T n))
  · exact (hint n.1 h₁).trans (norm_fst_le (referenceUV_imageDisplacement T n))

/-- At a fixed tuple, every sufficiently large period has zero image
on a pinned coherent lift within a fixed additive Steiner reserve.
The threshold is independent of how the admissible lift was chosen. -/
theorem eventually_coherentLift_image_eq_zero {I : Type*} [Fintype I]
    (x : I → ℝ × ℝ) (pin : I) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ᶠ T : ℝ in atTop, ∀ [Fact (0 < T)] (u : I → ℝ × ℝ),
      u pin = 0 →
      (∀ i, referenceUV_toSquareTorus T (u i) = referenceUV_relativeTorusPositions T pin x i) →
      referenceUV_steinerLength (Finset.univ.image u) ≤
        referenceUV_steinerLength (Finset.univ.image (referenceUV_relativeTorusPositions T pin x)) + ε →
      ∀ i, referenceUV_liftImageIndex T (x i - x pin) (u i) = 0 := by
  classical
  let : Nonempty I := ⟨pin⟩
  let S := ∑ i, Real.sqrt ‖x i - x pin‖
  let M := ∑ i, ‖x i - x pin‖
  filter_upwards [eventually_gt_atTop ((S+ε)^2+M)] with T hT _ u hpin hq hlen i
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

/-- With total-variation convergence of the signed coefficients, the
coherent chart's signed contact amplitude tends to the plane mass.
The conclusion allows the input coefficients to vary with the period. -/
theorem coherentLift_contact_tendsto_of_variation
    {f m : ℕ} (pin : Fin f ⊕ Fin m) {ε : ℝ} (hε : 0 ≤ ε) :
    let X := (Fin f ⊕ Fin m) → ℝ × ℝ
    ∀ (μ : ℝ → VectorMeasure X ℂ) (ν : VectorMeasure X ℂ)
      [∀ T, IsFiniteMeasure (μ T).variation] [IsFiniteMeasure ν.variation],
      Tendsto (fun T => VectorMeasure.etvDist (μ T) ν) atTop (𝓝 0) →
      ∀ (u : ℝ → X → X),
        (∀ᶠ T in atTop, Measurable (u T)) →
        (∀ᶠ T in atTop, ∀ [Fact (0 < T)] (x : X),
          u T x pin = 0 ∧
          (∀ i, referenceUV_toSquareTorus T (u T x i) =
            referenceUV_relativeTorusPositions T pin x i) ∧
          referenceUV_steinerLength (Finset.univ.image (u T x)) ≤
            referenceUV_steinerLength (Finset.univ.image (referenceUV_relativeTorusPositions T pin x)) + ε) →
        Tendsto (fun T =>
          ∫ᵛ x, referenceUV_liftSign (fun i => referenceUV_liftImageIndex T (x i - x pin) (u T x i))
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ T]) atTop (𝓝 (ν univ)) := by
  intro X μ ν _ _ hν u hu hgeom
  let F (T : ℝ) (x : X) := referenceUV_liftSign
    (fun i => referenceUV_liftImageIndex T (x i - x pin) (u T x i))
  have hF : ∀ᶠ T in atTop, Measurable (F T) := by
    filter_upwards [hu] with T hT
    exact (measurable_of_countable referenceUV_liftSign).comp
      (Measurable.of_eval fun i => (referenceUV_liftImageIndex_measurable T).comp
        (((measurable_pi_apply i).sub (measurable_pi_apply pin)).prodMk
          ((measurable_pi_apply i).comp hT)))
  have hC : ∀ᶠ T in atTop, ∀ x, ‖F T x‖ ≤ 1 := Eventually.of_forall fun T x => by
    rcases referenceUV_wrapSign_one_or_neg_one
        (fun i => referenceUV_liftImageIndex T (x i - x pin) (u T x i)) with h | h
    · simp [F, h]
    · simp [F, h]
  have hpoint (x : X) : Tendsto (fun T => F T x) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_coherentLift_image_eq_zero x pin hε, hgeom,
      eventually_gt_atTop (0 : ℝ)] with T himg hg hT
    let : Fact (0 < T) := ⟨hT⟩
    obtain ⟨hpin, hq, hlen⟩ := hg x
    simp [F, himg (u T x) hpin hq hlen, referenceUV_liftSign,
      referenceDensityTorusImageSign]
  have h := tendsto_receivingIntegral_of_variation (μ := ν) μ hν F (fun _ => (1 : ℂ))
    hF hC (ae_of_all _ hpoint)
  simpa only [F, VectorMeasure.integral_const, ContinuousLinearMap.mul_apply', one_mul] using h

end TiltedIsing.Impl.Reference.Packet7R1
