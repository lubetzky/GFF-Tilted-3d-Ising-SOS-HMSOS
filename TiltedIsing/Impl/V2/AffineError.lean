-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.AffineSchwartz
import all TiltedIsing.Impl.V2.AffineSchwartz
import all TiltedIsing.Impl.V2.AffinePairing
import TiltedIsing.Impl.RG.HeightCurrentGaussian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

public section

namespace TiltedIsing.V2

open MeasureTheory Set Filter
open scoped SchwartzMap ContDiff ENNReal
open TiltedIsing.Impl.Height TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open TiltedIsing.Impl.Transfer

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "EProd" => coordinateChangeEuclideanProductMeasurableEquiv

private noncomputable def decayWeight (n : ℕ) (t : DiagonalPoint) : ℝ :=
  ((1 + ‖t‖) ^ n)⁻¹

private theorem decayWeight_nonneg (n : ℕ) (t : DiagonalPoint) : 0 ≤ decayWeight n t := by
  unfold decayWeight
  positivity

private theorem decayWeight_mono {m n : ℕ} (h : m ≤ n) (t : DiagonalPoint) :
    decayWeight n t ≤ decayWeight m t := by
  unfold decayWeight
  gcongr
  exact le_add_of_nonneg_right (norm_nonneg t)

private theorem decayWeight_mul_pow {m n : ℕ} (t : DiagonalPoint) :
    decayWeight (m + n) t * (1 + ‖t‖) ^ n = decayWeight m t := by
  dsimp [decayWeight]
  rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

private theorem decayWeight_integrable {n : ℕ} (hn : 3 ≤ n) :
    Integrable (decayWeight n) := by
  have hi : Integrable (decayWeight 3) := inv_add_norm_cube_integrable
  refine hi.mono' (by unfold decayWeight; fun_prop) ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (decayWeight_nonneg n t)]
  exact decayWeight_mono hn t

private theorem affineTranslateAverage_sub_bound (f : 𝓢(Plane, ℝ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (k : ℕ+) (t : DiagonalPoint),
      ‖affineTranslateAverageV2_1 k f ((EProd).symm t) - f ((EProd).symm t)‖ ≤
        (D / (k : ℝ)) * decayWeight 5 t := by
  let F := diagonalSchwartz f
  obtain ⟨D, hD, hnear⟩ := schwartz_nearby_bound F
  refine ⟨D, hD, fun k t => ?_⟩
  let Δ (r : ℝ) : DiagonalPoint := (r / (k : ℝ), r / (k : ℝ))
  let H := fun r => F (t - Δ r) - F t
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast k.pos
  have hΔ : Continuous Δ := by unfold Δ; fun_prop
  have hi : IntervalIntegrable H volume 0 1 :=
    ((F.continuous.comp (continuous_const.sub hΔ)).sub continuous_const).intervalIntegrable _ _
  have hpair : affineTranslateAverageV2_1 k f ((EProd).symm t) - f ((EProd).symm t) =
      ∫ r in (0 : ℝ)..1, H r := by
    have hiF : IntervalIntegrable (fun r => F (t - Δ r)) volume 0 1 :=
      (F.continuous.comp (continuous_const.sub hΔ)).intervalIntegrable _ _
    change _ = ∫ r in (0 : ℝ)..1, F (t - Δ r) - F t
    rw [intervalIntegral.integral_sub hiF intervalIntegrable_const]
    simp [affineTranslateAverageV2_1, F, diagonalSchwartz_apply, Δ]
  rw [hpair, intervalIntegral.integral_of_le zero_le_one]
  refine (norm_integral_le_of_norm_le (integrable_const ((D / (k : ℝ)) * decayWeight 5 t))
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => ?_))).trans_eq ?_
  · have hnorm : ‖Δ r‖ = r / (k : ℝ) := by
      simp only [Δ, Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg
        (div_nonneg hr.1.le (by linarith : (0 : ℝ) ≤ k)), max_self]
    have hΔle : ‖Δ r‖ ≤ 1 := by
      rw [hnorm]
      exact (div_le_one (by linarith : (0 : ℝ) < k)).2 (hr.2.trans hk)
    have ht : t ∈ Metric.closedBall t 1 := by simp
    have hz : t - Δ r ∈ Metric.closedBall t 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hΔle
    have hmvt := (convex_closedBall t 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => F.differentiable.differentiableAt)
      (fun z hz => (hnear t z (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)).2) ht hz
    change ‖H r‖ ≤ _
    refine hmvt.trans ?_
    rw [sub_sub_cancel_left, norm_neg, hnorm]
    have hrk : r / (k : ℝ) ≤ 1 / (k : ℝ) := div_le_div_of_nonneg_right hr.2 (by linarith)
    calc
      _ ≤ D * decayWeight 5 t * (1 / (k : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hrk (mul_nonneg hD (decayWeight_nonneg _ _))
      _ = _ := by ring
  · simp

private theorem integral_weightedSquare_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w b : α → ℝ} (hw : Measurable w) (hb : Measurable b)
    (hn : ∀ x, 0 ≤ w x) (hbn : ∀ x, 0 ≤ b x)
    (hwi : Integrable w μ) (hbi : Integrable (fun x => w x * b x ^ 2) μ) :
    Integrable (fun x => w x * b x) μ ∧
      (∫ x, w x * b x ∂μ) ^ 2 ≤ (∫ x, w x ∂μ) * ∫ x, w x * b x ^ 2 ∂μ := by
  let u := fun x => Real.sqrt (w x)
  let v := fun x => Real.sqrt (w x) * b x
  have hu : Measurable u := Real.continuous_sqrt.measurable.comp hw
  have hv : Measurable v := hu.mul hb
  have husq (x : α) : u x ^ 2 = w x := Real.sq_sqrt (hn x)
  have hvsq (x : α) : v x ^ 2 = w x * b x ^ 2 := by
    rw [show v x ^ 2 = u x ^ 2 * b x ^ 2 by unfold v u; ring, husq]
  have huv (x : α) : u x * v x = w x * b x := by
    rw [show u x * v x = u x ^ 2 * b x by unfold u v; ring, husq]
  have hu₂ := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).2 (by simpa [husq] using hwi)
  have hv₂ := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).2 (by simpa [hvsq] using hbi)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two (f := u) (g := v)
    (ae_of_all μ fun x => Real.sqrt_nonneg (w x))
    (ae_of_all μ fun x => mul_nonneg (Real.sqrt_nonneg _) (hbn x))
    (by simpa using hu₂) (by simpa using hv₂)
  simp only [huv, Real.rpow_two, ← Real.sqrt_eq_rpow, husq, hvsq] at h
  refine ⟨?_, ?_⟩
  · have hi := hu₂.integrable_mul hv₂
    change Integrable (fun x => u x * v x) μ at hi
    simpa only [huv] using hi
  · have hnn : 0 ≤ ∫ x, w x * b x ∂μ := integral_nonneg fun x => mul_nonneg (hn x) (hbn x)
    have hpos : 0 ≤ (∫ x, w x ∂μ) * ∫ x, w x * b x ^ 2 ∂μ :=
      mul_nonneg (integral_nonneg hn) (integral_nonneg fun x => mul_nonneg (hn x) (sq_nonneg _))
    rw [← Real.sqrt_mul (integral_nonneg hn)] at h
    have hs := (sq_le_sq₀ hnn (Real.sqrt_nonneg _)).2 h
    rwa [Real.sq_sqrt hpos] at hs

private theorem affineCellHeight_joint_measurable
    (ν : StationaryErgodicLozengeLaw) (k : ℕ+) :
    Measurable (fun p : DiagonalPoint × PlaneHoneycombMatching =>
      affineCellHeightV2_1 ν p.2 ((k : ℝ) • p.1)) := by
  let S (t : DiagonalPoint) : HexCoord := (⌊((k : ℝ) • t).1⌋, ⌊((k : ℝ) • t).2⌋)
  have hS : Measurable S := by unfold S; fun_prop
  let a (x : HexCoord) (M : PlaneHoneycombMatching) :=
    quantitativeCoordinateChangeG ν M (diagonalPointOfHexCoord x)
  have ha : Measurable (Function.uncurry a) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro M
      exact continuous_of_discreteTopology
    · intro x
      unfold a quantitativeCoordinateChangeG
      exact ((diagonalLiftHeight_measurable _).add_const _).add_const _
  have hprod : Measurable (fun p : DiagonalPoint × PlaneHoneycombMatching => (S p.1, p.2)) :=
    (hS.comp measurable_fst).prodMk measurable_snd
  change Measurable (fun p : DiagonalPoint × PlaneHoneycombMatching => a (S p.1) p.2)
  have h := ha.comp hprod
  exact h

private theorem cellHeight_weighted_square (ν : StationaryErgodicLozengeLaw) (k : ℕ+) :
    Integrable (fun p : DiagonalPoint × PlaneHoneycombMatching =>
      decayWeight 5 p.1 * (affineCellHeightV2_1 ν p.2 ((k : ℝ) • p.1)) ^ 2)
      (volume.prod ν.measure) := by
  let : IsProbabilityMeasure ν.measure := ν.probability
  let B := 30 + |lozengeOrientationDensity ν 0| + |lozengeOrientationDensity ν 1|
  let K := B * ((k : ℝ) + 1)
  let w := decayWeight 5
  have hk : (0 : ℝ) ≤ k := by positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC (t : DiagonalPoint) (M : PlaneHoneycombMatching) :
      ‖affineCellHeightV2_1 ν M ((k : ℝ) • t)‖ ≤ K * (1 + ‖t‖) := by
    refine (centered_surface_growth ν M _).trans ?_
    have hn := norm_diagonalFloor_le ((k : ℝ) • t)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk] at hn
    refine (mul_le_mul_of_nonneg_left hn hB).trans ?_
    dsimp [K]
    rw [mul_assoc]
    gcongr
    nlinarith [norm_nonneg t]
  have hck := affineCellHeight_joint_measurable ν k
  have hW : Integrable (fun t => K ^ 2 * decayWeight 3 t) :=
    (decayWeight_integrable (by decide)).const_mul _
  have hw : Measurable w := by unfold w decayWeight; fun_prop
  apply (hW.comp_fst ν.measure).mono' ((hw.comp measurable_fst).mul (hck.pow_const 2)).aestronglyMeasurable
  filter_upwards with p
  change ‖w p.1 * affineCellHeightV2_1 ν p.2 ((k : ℝ) • p.1) ^ 2‖ ≤ K ^ 2 * decayWeight 3 p.1
  rw [norm_mul, Real.norm_of_nonneg (decayWeight_nonneg _ _), norm_pow]
  calc
    _ ≤ w p.1 * (K * (1 + ‖p.1‖)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC _ _) 2)
        (decayWeight_nonneg _ _)
    _ = K ^ 2 * (decayWeight 5 p.1 * (1 + ‖p.1‖) ^ 2) := by dsimp only [w]; ring
    _ = _ := by rw [decayWeight_mul_pow (m := 3) (n := 2)]

private theorem affine_error_eq_integral
    (ν : StationaryErgodicLozengeLaw) (k : ℕ+) (f : 𝓢(Plane, ℝ)) (M : PlaneHoneycombMatching) :
    affinePairingV2_1 ν k f M -
        testPairing (hmsosDiagonalHeightLaw ν : Measure _) k f (matchingHeight M) =
      ∫ t : DiagonalPoint, affineCellHeightV2_1 ν M ((k : ℝ) • t) *
        (affineTranslateAverageV2_1 k f ((EProd).symm t) - f ((EProd).symm t)) := by
  let F : DiagonalPoint → ℝ := fun t => f ((EProd).symm t)
  let C (t : DiagonalPoint) := affineCellHeightV2_1 ν M ((k : ℝ) • t)
  let G (t : DiagonalPoint) := affineTranslateAverageV2_1 k f ((EProd).symm t)
  have hi : Integrable (fun t => C t * F t) := (integrable_affine_products ν k f M).2.2.1
  have hj : Integrable (fun t => C t * G t) := by
    have h := (integrable_affine_products ν k f M).2.1.integral_prod_left
    convert h using 1
    funext t
    simp only [G, affineTranslateAverageV2_1, MeasurableEquiv.apply_symm_apply,
      intervalIntegral.integral_of_le zero_le_one, integral_const_mul, C]
  have hc (g : Plane → ℝ) (hg : Integrable (fun t : DiagonalPoint => C t * g ((EProd).symm t))) :
      (∫ t : DiagonalPoint, C t * g ((EProd).symm t)) =
        testPairing (hmsosDiagonalHeightLaw ν : Measure _) k g (matchingHeight M) := by
    have hg' := coordinateChangeEuclideanProduct_measurePreserving.integrable_comp_of_integrable hg
    change Integrable (fun u : Plane => C (EProd u) * g ((EProd).symm (EProd u))) at hg'
    simp only [MeasurableEquiv.symm_apply_apply, C, centered_affineCellHeightV2_1] at hg'
    rw [← coordinateChangeEuclideanProduct_measurePreserving.integral_comp'
      (fun t => C t * g ((EProd).symm t))]
    simp only [MeasurableEquiv.symm_apply_apply, C, centered_affineCellHeightV2_1]
    simpa only [testPairing, smul_eq_mul, coefficientRgCenteredHeight,
      heightTestCell_eq_hmsosTestCell, hmsosTestCell] using integral_heightSpectralCellSite k g
      (fun x => coefficientRgCenteredHeight (hmsosDiagonalHeightLaw ν) x (matchingHeight M))
      (by simpa only [smul_eq_mul] using hg')
  rw [affinePairingV2_1_eq_testPairing_translateAverage ν k f M, ← hc _ hj, ← hc (⇑f) hi]
  simp_rw [mul_sub]
  exact (integral_sub hj hi).symm

private theorem cellHeight_moment_log (ν : StationaryErgodicLozengeLaw) (k : ℕ+)
    (C : ℝ) (hC : 0 < C) (hm : ∀ t, coordinateChangeGSecondMoment ν t ≤ C * Real.log (2 + ‖t‖))
    (t : DiagonalPoint) :
    (∫ M, (affineCellHeightV2_1 ν M ((k : ℝ) • t)) ^ 2 ∂ν.measure) ≤
      C * (Real.log (3 + (k : ℝ)) + 1) * (1 + ‖t‖) := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast k.pos
  let z := diagonalPointOfHexCoord (⌊((k : ℝ) • t).1⌋, ⌊((k : ℝ) • t).2⌋)
  have hz := norm_diagonalFloor_le ((k : ℝ) • t)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ k)] at hz
  have hlog : Real.log (2 + ‖z‖) ≤ Real.log ((3 + (k : ℝ)) * (1 + ‖t‖)) := by
    apply Real.log_le_log (by positivity)
    change ‖z‖ ≤ _ at hz
    nlinarith [norm_nonneg t]
  have hlog' : Real.log (2 + ‖z‖) ≤ (Real.log (3 + (k : ℝ)) + 1) * (1 + ‖t‖) := by
    rw [Real.log_mul (by positivity) (by positivity)] at hlog
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖t‖ by positivity)
    have hpos : 0 ≤ Real.log (3 + (k : ℝ)) := Real.log_nonneg (by linarith)
    have hmul := mul_nonneg hpos (norm_nonneg t)
    nlinarith [norm_nonneg t]
  calc
    _ = coordinateChangeGSecondMoment ν z := by
      simp only [coordinateChangeGSecondMoment, sq_abs, z, affineCellHeightV2_1]
    _ ≤ C * Real.log (2 + ‖z‖) := hm z
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- The squared affine-to-cell error on a Schwartz test is integrable and has
logarithmic-over-quadratic decay in the mesh parameter. -/
theorem affinePairingV2_1_meanSquare_error
    (ν : StationaryErgodicLozengeLaw) (hν : HmsosDiagonalHeightSecondMoment ν)
    (f : 𝓢(Plane, ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ+,
      let E := fun M : PlaneHoneycombMatching =>
        affinePairingV2_1 ν k f M -
          testPairing (hmsosDiagonalHeightLaw ν : Measure _) k f (matchingHeight M)
      MemLp E 2 ν.measure ∧
      (∫ M, (E M) ^ 2 ∂ν.measure) ≤
        B * ((Real.log (3 + (k : ℝ)) + 1) / (k : ℝ) ^ 2) := by
  let : IsProbabilityMeasure ν.measure := ν.probability
  obtain ⟨D, hD, hdiff⟩ := affineTranslateAverage_sub_bound f
  obtain ⟨A, hA, hmoment⟩ := hν
  let w := decayWeight 5
  have hw : Measurable w := by unfold w decayWeight; fun_prop
  have hwi := decayWeight_integrable (n := 5) (by decide)
  have hw₁ : Integrable (fun t => decayWeight 4 t) := decayWeight_integrable (by decide)
  let W := ∫ t, w t
  let V := ∫ t, decayWeight 4 t
  have hW : 0 ≤ W := integral_nonneg (decayWeight_nonneg _)
  have hV : 0 ≤ V := integral_nonneg (decayWeight_nonneg _)
  refine ⟨D ^ 2 * W * A * V, by positivity, fun k => ?_⟩
  dsimp only
  let E := fun M : PlaneHoneycombMatching =>
    affinePairingV2_1 ν k f M -
      testPairing (hmsosDiagonalHeightLaw ν : Measure _) k f (matchingHeight M)
  let S (t : DiagonalPoint) (M : PlaneHoneycombMatching) := affineCellHeightV2_1 ν M ((k : ℝ) • t)
  let T (M : PlaneHoneycombMatching) := ∫ t, w t * (S t M) ^ 2
  have hT : Integrable T ν.measure := (cellHeight_weighted_square ν k).integral_prod_right
  have hk : (0 : ℝ) < k := by exact_mod_cast k.pos
  have hMe : Measurable E := by
    have hcell := TiltedIsing.Impl.RG.Weak51.packet10_heightPairing_measurable
      (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ)) k (⇑f)
    exact (affinePairingV2_1_measurable ν k f.continuous).sub
      (hcell.comp measurable_matchingHeightField)
  have hbound : ∀ᵐ M ∂ν.measure, E M ^ 2 ≤ (D / (k : ℝ)) ^ 2 * W * T M := by
    filter_upwards [(cellHeight_weighted_square ν k).swap.prod_right_ae] with M hTi
    have hm : Measurable (fun t => S t M) := (affineCellHeightV2_1_measurable ν M).comp
      (show Measurable (fun t : DiagonalPoint => (k : ℝ) • t) by fun_prop)
    change Integrable (fun t => w t * (S t M) ^ 2) at hTi
    have h := integral_weightedSquare_le hw hm.norm (decayWeight_nonneg _) (fun _ => norm_nonneg _)
      hwi (by simpa only [Real.norm_eq_abs, sq_abs] using hTi)
    have he : ‖E M‖ ≤ (D / (k : ℝ)) * ∫ t, w t * ‖S t M‖ := by
      dsimp only [E]
      rw [affine_error_eq_integral, ← integral_const_mul]
      apply norm_integral_le_of_norm_le (h.1.const_mul _)
      filter_upwards with t
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hdiff k t) (norm_nonneg _)).trans_eq (by ring)
    have he' := pow_le_pow_left₀ (norm_nonneg _) he 2
    rw [Real.norm_eq_abs, sq_abs, mul_pow] at he'
    refine he'.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [T, W, Real.norm_eq_abs, sq_abs] using h.2)
      (sq_nonneg _)
  have hEi : Integrable (fun M => E M ^ 2) ν.measure :=
    (hT.const_mul _).mono' (hMe.pow_const 2).aestronglyMeasurable
      (hbound.mono fun M h => by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (E M))] using h)
  refine ⟨(memLp_two_iff_integrable_sq hMe.aestronglyMeasurable).2 hEi, ?_⟩
  have hIntT : (∫ M, T M ∂ν.measure) ≤ A * (Real.log (3 + (k : ℝ)) + 1) * V := by
    dsimp only [T]
    rw [← integral_integral_swap (f := fun t M => w t * S t M ^ 2)
      (cellHeight_weighted_square ν k)]
    simp_rw [integral_const_mul]
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun t => ?_) (hw₁.const_mul _)
      (Eventually.of_forall fun t => ?_)
    · exact mul_nonneg (decayWeight_nonneg _ _) (integral_nonneg fun _ => sq_nonneg _)
    · refine (mul_le_mul_of_nonneg_left (cellHeight_moment_log ν k A hA
          (fun t => (hmoment t).2.1) t) (decayWeight_nonneg _ _)).trans_eq ?_
      change decayWeight 5 t * (A * (Real.log (3 + (k : ℝ)) + 1) * (1 + ‖t‖)) =
        A * (Real.log (3 + (k : ℝ)) + 1) * decayWeight 4 t
      calc
        _ = A * (Real.log (3 + (k : ℝ)) + 1) *
            (decayWeight 5 t * (1 + ‖t‖) ^ 1) := by ring
        _ = _ := by rw [decayWeight_mul_pow (m := 4) (n := 1)]
  calc
    _ ≤ ∫ M, (D / (k : ℝ)) ^ 2 * W * T M ∂ν.measure :=
      integral_mono_ae hEi (hT.const_mul _) hbound
    _ ≤ ((D / (k : ℝ)) ^ 2 * W) * (A * (Real.log (3 + (k : ℝ)) + 1) * V) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hIntT (by positivity)
    _ = _ := by ring

end TiltedIsing.V2

end
