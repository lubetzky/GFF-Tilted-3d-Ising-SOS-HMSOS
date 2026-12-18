-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceNormalSeries
public import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import TiltedIsing.Impl.RG.JetKernelTruncation
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Lifting scalar-path analyticity to the full kernel chart

Lemma 5.22 [`lem:reference-history-derivatives`]. The full kernel norm is the weighted absolute sum
of the actual anchored coefficients. Coefficientwise analyticity and
a common norm bound give analyticity in that chart on a scalar disc.
-/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Metric Set
open scoped BigOperators ENNReal Topology

private abbrev ReferenceCoefficientIndex :=
  Σ n : ℕ, (Fin (n + 2) → JetLeg) × RGAnchoredPositionTuple (n + 1)

private noncomputable def referenceWeightedCoefficient
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    (U : JetKernel p) (i : ReferenceCoefficientIndex) : ℂ :=
  (jetKernelTreeFullCoefficientWeight Q i.1 i.2.1 i.2.2.val : ℂ) *
    U.value (i.1 + 2) i.2.1 i.2.2.val

private theorem referenceWeightedCoefficient_mass
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    (U : JetKernel p) (i : ReferenceCoefficientIndex) :
    ENNReal.ofReal ‖referenceWeightedCoefficient Q U i‖ = U.coefficientNormMass Q.κ Q.ρ Q.s i := by
  let a := Q.ρ ^ (i.1 + 2) * Q.s ^ ((i.1 + 2 : ℝ) / 2 - 2)
  let b := ((i.1 + 2).factorial : ℝ)⁻¹
  let w := Q.s ^ jetWordOrder i.2.1 * jetPositionWeight Q.κ Q.s i.2.2.val
  have ha : 0 ≤ a := mul_nonneg (pow_nonneg Q.rho_pos.le _) (Real.rpow_nonneg Q.scale_pos.le _)
  have hb : 0 < b := inv_pos.mpr (by positivity)
  have hw : 0 ≤ w := mul_nonneg (pow_nonneg Q.scale_pos.le _) (Real.exp_pos _).le
  have hshift : (fun j => i.2.2.val j - i.2.2.val 0) = i.2.2.val := by
    funext j
    have h0 : i.2.2.val 0 = (0 : ℤ × ℤ) := i.2.2.property
    rw [h0, sub_zero]
  unfold referenceWeightedCoefficient jetKernelTreeFullCoefficientWeight
  simp only [hshift]
  change ENNReal.ofReal ‖((a * b * w : ℝ) : ℂ) * U.value (i.1 + 2) i.2.1 i.2.2.val‖ =
    ENNReal.ofReal a * ((i.1 + 2).factorial : ENNReal)⁻¹ *
      ENNReal.ofReal (‖U.value (i.1 + 2) i.2.1 i.2.2.val‖ * w)
  have hfac : ENNReal.ofReal b = ((i.1 + 2).factorial : ENNReal)⁻¹ := by
    unfold b
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg ha hb.le) hw),
    ← hfac, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (mul_nonneg ha hb.le)]
  congr 1
  ring

private noncomputable def referenceWeightedChartEmbedding
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters) :
    JetKernelTreeFullSpace p Q →ₗᵢ[ℂ] lp (fun _ : ReferenceCoefficientIndex => ℂ) 1 := by
  let U (K : JetKernelTreeFullSpace p Q) := referenceWeightedCoefficient Q K.val
  have hsum (K : JetKernelTreeFullSpace p Q) :
      (∑' i, ENNReal.ofReal ‖U K i‖) = K.val.normAt Q.κ Q.ρ Q.s := by
    simp_rw [U, referenceWeightedCoefficient_mass]
    exact (K.val.normAt_eq_coefficientMass Q.κ Q.ρ Q.s).symm
  have hp : 0 < (1 : ENNReal).toReal := by simp
  have hmem (K : JetKernelTreeFullSpace p Q) : Memℓp (U K) 1 := by
    refine (memℓp_gen_iff hp).mpr ?_
    have hf : (∑' i, ENNReal.ofReal ‖U K i‖) ≠ ⊤ := by
      rw [hsum K]
      exact K.property.ne
    have h := ENNReal.summable_toReal hf
    simpa only [ENNReal.toReal_one, Real.rpow_one, ENNReal.toReal_ofReal (norm_nonneg _)] using h
  refine
    { toFun := fun K => ⟨U K, hmem K⟩
      map_add' := fun K L => by ext i; exact mul_add _ _ _
      map_smul' := fun c K => by
        ext i
        change _ * (c * _) = c * (_ * _)
        ring
      norm_map' := fun K => ?_ }
  rw [lp.norm_eq_tsum_rpow hp]
  simp only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one]
  change (∑' i, ‖U K i‖) = (K.val.normAt Q.κ Q.ρ Q.s).toReal
  rw [← hsum K]
  have h := ENNReal.tsum_toReal_eq (f := fun i => ENNReal.ofReal ‖U K i‖)
    (fun _ => ENNReal.ofReal_ne_top)
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h.symm

private theorem referenceWeightedChartEmbedding_apply
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    (K : JetKernelTreeFullSpace p Q) (i : ReferenceCoefficientIndex) :
    referenceWeightedChartEmbedding Q K i = referenceWeightedCoefficient Q K.val i := rfl

private theorem referenceChart_analyticAt_of_embedding
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →ₗᵢ[ℂ] F)
    {H : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hH : AnalyticOnNhd ℂ (fun u => L (H u)) U) :
    AnalyticOnNhd ℂ H U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro u hu
  have h := (hH u hu).differentiableAt.hasDerivAt.tendsto_slope
  have he (v : ℂ) : slope (fun t => L (H t)) u v = L (slope H u v) := by
    simp only [slope_def_module, map_smul, map_sub]
  have ht := h.congr' (Eventually.of_forall he)
  obtain ⟨a, ha⟩ := L.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto ht
    (Eventually.of_forall fun v => mem_range_self (slope H u v))
  rw [← ha] at ht
  have hh : Tendsto (slope H u) (𝓝[≠] u) (𝓝 a) :=
    (L.isometry.tendsto_nhds_iff (g := slope H u) (b := a)).mpr ht
  exact (hasDerivAt_iff_tendsto_slope.mpr hh).differentiableAt.differentiableWithinAt

/-- The actual full-chart path is analytic wherever its individual
coefficients are analytic and its common full norm bound holds on
surrounding circles. The result uses the same kernel as the input path. -/
theorem coefficientRgReferenceChart_analytic_of_coefficients
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    (H : ℂ → JetKernelTreeFullSpace p Q) (c : ℂ) {R M : ℝ}
    (hcoeff : ∀ n a x, AnalyticOnNhd ℂ (fun u => (H u).val.value (n + 2) a x) (ball c R))
    (hbound : ∀ u ∈ ball c R, ‖H u‖ ≤ M) :
    AnalyticOnNhd ℂ H (ball c R) := by
  let L := referenceWeightedChartEmbedding (p := p) Q
  apply referenceChart_analyticAt_of_embedding L isOpen_ball
  intro u hu
  let r := (R - dist u c) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr (mem_ball.mp hu))
  have hsub : closedBall u r ⊆ ball c R := by
    intro v hv
    have hb := mem_closedBall.mp hv
    dsimp only [r] at hb
    exact mem_ball.mpr (by linarith [dist_triangle v u c, mem_ball.mp hu])
  let S (i : ReferenceCoefficientIndex) :
      ℂ →L[ℂ] lp (fun _ : ReferenceCoefficientIndex => ℂ) 1 :=
    lp.singleContinuousLinearMap ℂ (fun _ : ReferenceCoefficientIndex => ℂ) 1 i
  let F (i : ReferenceCoefficientIndex) (v : ℂ) :=
    S i (referenceWeightedCoefficient Q (H v).val i)
  have hF i : DifferentiableOn ℂ (F i) (closedBall u r) := by
    intro v hv
    have hh : AnalyticAt ℂ (fun t => referenceWeightedCoefficient Q (H t).val i) v :=
      analyticAt_const.mul (hcoeff i.1 i.2.1 i.2.2.val v (hsub hv))
    exact ((S i).analyticAt _ |>.comp hh).differentiableAt.differentiableWithinAt
  have hp : 0 < (1 : ENNReal).toReal := by simp
  have hnorm (v : ℂ) (i : ReferenceCoefficientIndex) : ‖F i v‖ = ‖L (H v) i‖ := by
    have hL : L (H v) i = referenceWeightedCoefficient Q (H v).val i :=
      referenceWeightedChartEmbedding_apply Q (H v) i
    rw [hL]
    exact lp.norm_single (E := fun _ : ReferenceCoefficientIndex => ℂ) (p := 1) one_pos i (referenceWeightedCoefficient Q (H v).val i)
  have hb (v : ℂ) (hv : v ∈ sphere u r) (T : Finset ReferenceCoefficientIndex) :
      ∑ i ∈ T, ‖F i v‖ ≤ M := by
    simp_rw [hnorm]
    have h := (lp.memℓp (L (H v))).summable hp
    have hs : Summable (fun i => ‖L (H v) i‖) := by
      simpa only [ENNReal.toReal_one, Real.rpow_one] using h
    refine (hs.sum_le_tsum T (fun i _ => norm_nonneg _)).trans ?_
    have hnormSum : ‖L (H v)‖ = ∑' i, ‖L (H v) i‖ := by
      rw [lp.norm_eq_tsum_rpow hp]
      simp only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one]
    rw [← hnormSum, L.norm_map]
    exact hbound v (hsub (sphere_subset_closedBall hv))
  obtain ⟨b, hbs, _, hFb⟩ := coefficientRgReference_normalMajorant_of_circle F u hr hF hb
  have hP := coefficientRgReference_series_analytic_of_circle F u hr hF hb
  have heq (v : ℂ) (hv : v ∈ ball u (r / 2)) : (∑' i, F i v) = L (H v) := by
    have hs := hbs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hFb i v (ball_subset_closedBall hv))
    ext i
    let E := lp.evalCLM ℂ (fun _ : ReferenceCoefficientIndex => ℂ) 1 i
    change E (∑' j, F j v) = (L (H v)) i
    rw [E.map_tsum hs.of_norm, tsum_eq_single i]
    · exact (lp.single_apply_self (E := fun _ : ReferenceCoefficientIndex => ℂ) 1 i (referenceWeightedCoefficient Q (H v).val i)).trans
        (referenceWeightedChartEmbedding_apply Q (H v) i).symm
    · intro j hj
      exact lp.single_apply_ne (E := fun _ : ReferenceCoefficientIndex => ℂ) 1 j _ (Ne.symm hj)
  have hu' : u ∈ ball u (r / 2) := mem_ball_self (half_pos hr)
  exact (hP u hu').congr (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu') heq)

end TiltedIsing.Impl.RG
