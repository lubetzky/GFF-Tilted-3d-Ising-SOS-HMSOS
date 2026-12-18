-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopCoefficientIntegral
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopTableCorrelation
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPairedFourier
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopFourierAlias
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopFourierProjection
import all TiltedIsing.Impl.Reference.GMT17NativePlaneLine
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Averaging the paired contribution over half periods

The sine-square weight and the sum of the four shifted shell masses
are invariant under both half-period translations. Normalized Haar
integration converts the square of the sum to four times the original
shell mass times the sum. The remaining integrand has central support.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Set MeasureTheory UnitAddTorus TiltedIsing.Impl.RG

noncomputable local instance pairedIntegralUnitCircleMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance pairedIntegralUnitCircleHaar : Measure.IsAddHaarMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance pairedIntegralUnitCircleProbability : IsProbabilityMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem halfUnit_add_self :
    ((1 / 2 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
  rw [← AddCircle.coe_add, show (1 / 2 : ℝ) + 1 / 2 = 0 + 1 by ring,
    AddCircle.coe_add_period, AddCircle.coe_zero]

private theorem halfPeriodX_add_self : halfPeriodX + halfPeriodX = 0 := by
  funext i
  fin_cases i
  · exact halfUnit_add_self
  · exact zero_add (0 : UnitAddCircle)

private theorem halfPeriodY_add_self : halfPeriodY + halfPeriodY = 0 := by
  funext i
  fin_cases i
  · exact zero_add (0 : UnitAddCircle)
  · exact halfUnit_add_self

private noncomputable def topShellOnTorus (t : UnitAddTorus (Fin 2)) : ℝ :=
  shellLift 0 (planeTopMomentumRepresentative t)

private noncomputable def topShellHalfSum (t : UnitAddTorus (Fin 2)) : ℝ :=
  topShellOnTorus t + topShellOnTorus (t + halfPeriodX) + topShellOnTorus (t + halfPeriodY) +
    topShellOnTorus (t + halfPeriodY + halfPeriodX)

private theorem topShellHalfSum_x (t : UnitAddTorus (Fin 2)) :
    topShellHalfSum (t + halfPeriodX) = topShellHalfSum t := by
  unfold topShellHalfSum
  rw [show t + halfPeriodX + halfPeriodX = t by
    rw [add_assoc, halfPeriodX_add_self, add_zero]]
  rw [show t + halfPeriodX + halfPeriodY = t + halfPeriodY + halfPeriodX by abel]
  rw [show t + halfPeriodY + halfPeriodX + halfPeriodX = t + halfPeriodY by
    rw [add_assoc (t + halfPeriodY), halfPeriodX_add_self, add_zero]]
  ring

private theorem topShellHalfSum_y (t : UnitAddTorus (Fin 2)) :
    topShellHalfSum (t + halfPeriodY) = topShellHalfSum t := by
  unfold topShellHalfSum
  rw [show t + halfPeriodY + halfPeriodY = t by
    rw [add_assoc, halfPeriodY_add_self, add_zero]]
  ring

/-- The signed two-cross table uses this horizontal trigonometric weight. -/
noncomputable def planeTopPairedMomentumWeight (p : ℝ × ℝ) : ℝ :=
  Real.sin p.1 ^ 4 * (1 - Real.sin p.2 ^ 2) /
    (Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2) ^ 2

private theorem planeTopPairedMomentumWeight_bounds (p : ℝ × ℝ) :
    0 ≤ planeTopPairedMomentumWeight p ∧ planeTopPairedMomentumWeight p ≤ 1 := by
  unfold planeTopPairedMomentumWeight
  rw [show Real.sin p.1 ^ 4 = (Real.sin p.1 ^ 2) ^ 2 by ring]
  let A := Real.sin p.1 ^ 2
  let B := Real.sin p.2 ^ 2
  change 0 ≤ A ^ 2 * (1 - B) / (A + B) ^ 2 ∧ A ^ 2 * (1 - B) / (A + B) ^ 2 ≤ 1
  have hA : 0 ≤ A := sq_nonneg _
  have hB : 0 ≤ B := sq_nonneg _
  have hB₁ : B ≤ 1 := by
    change Real.sin p.2 ^ 2 ≤ 1
    nlinarith [Real.sin_sq_add_cos_sq p.2, sq_nonneg (Real.cos p.2)]
  refine ⟨by positivity [sub_nonneg.mpr hB₁], ?_⟩
  by_cases h : A + B = 0
  · simp [h]
  · have hd : 0 < (A + B) ^ 2 := sq_pos_of_ne_zero h
    apply (div_le_iff₀ hd).mpr
    calc
      A ^ 2 * (1 - B) ≤ A ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ 1 * (A + B) ^ 2 := by
        simpa only [one_mul, mul_one] using
          pow_le_pow_left₀ hA (show A ≤ A + B by linarith) 2

private theorem planeTopPairedMomentumWeight_x (t : UnitAddTorus (Fin 2)) :
    planeTopPairedMomentumWeight (planeTopMomentumRepresentative (t + halfPeriodX)) =
      planeTopPairedMomentumWeight (planeTopMomentumRepresentative t) := by
  simp only [planeTopPairedMomentumWeight, planeTopMomentumRepresentative,
    halfPeriodX, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, radian_half_sine]
  ring

private theorem planeTopPairedMomentumWeight_y (t : UnitAddTorus (Fin 2)) :
    planeTopPairedMomentumWeight (planeTopMomentumRepresentative (t + halfPeriodY)) =
      planeTopPairedMomentumWeight (planeTopMomentumRepresentative t) := by
  simp only [planeTopPairedMomentumWeight, planeTopMomentumRepresentative,
    halfPeriodY, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, radian_half_sine]
  ring

private theorem centralRep_measurable : Measurable infraredCentralRep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 (-(1 / 2 : ℝ))).measurable

private theorem topMomentumRepresentative_measurable : Measurable planeTopMomentumRepresentative := by
  exact (measurable_const.mul (centralRep_measurable.comp (measurable_pi_apply 0))).prodMk
    (measurable_const.mul (centralRep_measurable.comp (measurable_pi_apply 1)))

private theorem topShellOnTorus_measurable : Measurable topShellOnTorus :=
  ((cutoffLift_gevrey 0).1.continuous.sub (cutoffLift_gevrey 1).1.continuous).measurable.comp
    topMomentumRepresentative_measurable

private theorem topShellOnTorus_nonneg (t : UnitAddTorus (Fin 2)) : 0 ≤ topShellOnTorus t :=
  topShellLift_nonneg _

private theorem topShellOnTorus_le_one (t : UnitAddTorus (Fin 2)) : topShellOnTorus t ≤ 1 := by
  let p := planeTopMomentumRepresentative t
  change cutoffLift 0 p - cutoffLift 1 p ≤ 1
  have h₁ := cutoffLift_range 0 p
  have h₂ := cutoffLift_range 1 p
  linarith [h₁.2, h₂.1]

/-- The paired plane integral has an integrable coefficient density. -/
theorem topPairedPlaneIntegrand_integrable :
    Integrable (fun p =>
      planeTopPairedMomentumWeight p * (1 - topInnerAlias p) * shellLift 0 p) := by
  have hW : Measurable planeTopPairedMomentumWeight := by unfold planeTopPairedMomentumWeight; fun_prop
  have hc (j : ℕ) : Continuous (cutoffLift j) := (cutoffLift_gevrey j).1.continuous
  have ha : Measurable topInnerAlias := by unfold topInnerAlias; fun_prop
  have hf : Measurable (shellLift 0) := ((hc 0).sub (hc 1)).measurable
  let Q : Set (ℝ × ℝ) := Set.Icc (-Real.pi, -Real.pi) (Real.pi, Real.pi)
  have hq : IsCompact Q := isCompact_Icc
  have hb : Integrable (Set.indicator Q (fun _ => (1 : ℝ))) :=
    (integrableOn_const (hq.measure_lt_top (μ := volume)).ne).integrable_indicator measurableSet_Icc
  refine hb.mono' ((hW.mul (measurable_const.sub ha)).mul hf).aestronglyMeasurable ?_
  filter_upwards with p
  by_cases h : p ∈ Q
  · have hlo := h.1
    have hhi := h.2
    have hp₁ : |p.1| ≤ Real.pi := abs_le.mpr ⟨hlo.1, hhi.1⟩
    have hp₂ : |p.2| ≤ Real.pi := abs_le.mpr ⟨hlo.2, hhi.2⟩
    have hs := topShellLift_folded_sum p hp₁ hp₂
    have hS₀ : 0 ≤ 1 - topInnerAlias p := by
      rw [← hs]
      exact add_nonneg (add_nonneg (add_nonneg (topShellLift_nonneg _) (topShellLift_nonneg _))
        (topShellLift_nonneg _)) (topShellLift_nonneg _)
    have hS₁ : 1 - topInnerAlias p ≤ 1 := by linarith [topInnerAlias_nonneg p]
    have hF : shellLift 0 p ≤ 1 := by
      have h₁ := cutoffLift_range 0 p
      have h₂ := cutoffLift_range 1 p
      unfold shellLift
      linarith [h₁.2, h₂.1]
    obtain ⟨hW₀, hW₁⟩ := planeTopPairedMomentumWeight_bounds p
    rw [indicator_of_mem h, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg hW₀ hS₀) (topShellLift_nonneg p))]
    exact mul_le_one₀ (mul_le_one₀ hW₁ hS₀ hS₁) (topShellLift_nonneg p) hF
  · have ho : 2 * Real.pi / 3 ≤ |p.1| ∨ 2 * Real.pi / 3 ≤ |p.2| := by
      by_contra h'
      push Not at h'
      apply h
      exact ⟨⟨by linarith [(abs_lt.mp h'.1).1, Real.pi_pos],
        by linarith [(abs_lt.mp h'.2).1, Real.pi_pos]⟩,
        ⟨by linarith [(abs_lt.mp h'.1).2, Real.pi_pos],
          by linarith [(abs_lt.mp h'.2).2, Real.pi_pos]⟩⟩
    rw [shellLift, cutoffLift_zero_of_axis _ ho, cutoffLift_zero_of_axis _ ho,
      sub_zero, mul_zero, norm_zero, indicator_of_notMem h]

private theorem topPairedHalfSum_integral :
    (∫ t, planeTopPairedMomentumWeight (planeTopMomentumRepresentative t) *
        topShellHalfSum t ^ 2) =
      4 * ∫ t, planeTopPairedMomentumWeight (planeTopMomentumRepresentative t) *
        topShellHalfSum t * topShellOnTorus t := by
  let W (t : UnitAddTorus (Fin 2)) := planeTopPairedMomentumWeight (planeTopMomentumRepresentative t)
  let g (t : UnitAddTorus (Fin 2)) := W t * topShellHalfSum t
  let f := topShellOnTorus
  have hplane : Measurable planeTopPairedMomentumWeight := by
    unfold planeTopPairedMomentumWeight
    fun_prop
  have hW : Measurable W := hplane.comp topMomentumRepresentative_measurable
  have hf : Measurable f := topShellOnTorus_measurable
  have hm (a : UnitAddTorus (Fin 2)) : Measurable (fun t => f (t + a)) :=
    hf.comp (measurable_id.add_const a)
  have hg : Measurable g := by
    unfold g topShellHalfSum
    exact hW.mul (((hf.add (hm halfPeriodX)).add (hm halfPeriodY)).add
      ((hm halfPeriodX).comp (measurable_id.add_const halfPeriodY)))
  have hi : Integrable (fun t => g t * f t) := by
    refine (integrable_const (4 : ℝ)).mono' (hg.mul hf).aestronglyMeasurable ?_
    filter_upwards with t
    obtain ⟨hW₀, hW₁⟩ := planeTopPairedMomentumWeight_bounds (planeTopMomentumRepresentative t)
    have hS₀ : 0 ≤ topShellHalfSum t :=
      add_nonneg (add_nonneg (add_nonneg (topShellOnTorus_nonneg _) (topShellOnTorus_nonneg _))
        (topShellOnTorus_nonneg _)) (topShellOnTorus_nonneg _)
    have hS₁ : topShellHalfSum t ≤ 4 := by
      unfold topShellHalfSum
      linarith [topShellOnTorus_le_one t, topShellOnTorus_le_one (t + halfPeriodX),
        topShellOnTorus_le_one (t + halfPeriodY),
        topShellOnTorus_le_one (t + halfPeriodY + halfPeriodX)]
    rw [show g t = W t * topShellHalfSum t from rfl, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg hW₀ hS₀) (topShellOnTorus_nonneg t))]
    calc
      W t * topShellHalfSum t * f t ≤ 1 * 4 * 1 := by
        exact mul_le_mul (mul_le_mul hW₁ hS₁ hS₀ zero_le_one)
          (topShellOnTorus_le_one t) (topShellOnTorus_nonneg t) (by norm_num)
      _ = _ := by norm_num
  have hx (t : UnitAddTorus (Fin 2)) : g (t + halfPeriodX) = g t := by
    simp only [g, W, planeTopPairedMomentumWeight_x, topShellHalfSum_x]
  have hy (t : UnitAddTorus (Fin 2)) : g (t + halfPeriodY) = g t := by
    simp only [g, W, planeTopPairedMomentumWeight_y, topShellHalfSum_y]
  have hshift (a : UnitAddTorus (Fin 2)) (ha : ∀ t, g (t + a) = g t) :
      Integrable (fun t => g t * f (t + a)) ∧
      (∫ t, g t * f (t + a)) = ∫ t, g t * f t := by
    have he : (fun t => g t * f (t + a)) = (fun t => g (t + a) * f (t + a)) :=
      funext fun t => by rw [ha]
    rw [he]
    exact ⟨(measurePreserving_add_right volume a).integrable_comp_of_integrable hi,
      integral_add_right_eq_self (fun t => g t * f t) a⟩
  obtain ⟨hi₁, h₁⟩ := hshift halfPeriodX hx
  obtain ⟨hi₂, h₂⟩ := hshift halfPeriodY hy
  obtain ⟨hi₃, h₃⟩ := hshift (halfPeriodY + halfPeriodX) fun t => by rw [← add_assoc, hx, hy]
  have he (t : UnitAddTorus (Fin 2)) : W t * topShellHalfSum t ^ 2 =
      g t * f t + g t * f (t + halfPeriodX) + g t * f (t + halfPeriodY) +
        g t * f (t + (halfPeriodY + halfPeriodX)) := by
    rw [← add_assoc]
    dsimp only [g, f, topShellHalfSum]
    ring
  change (∫ t, W t * topShellHalfSum t ^ 2) = 4 * ∫ t, g t * f t
  simp_rw [he]
  have hi₀₁ : Integrable (fun t => g t * f t + g t * f (t + halfPeriodX)) := hi.add hi₁
  have hi₀₁₂ : Integrable (fun t => g t * f t + g t * f (t + halfPeriodX) +
      g t * f (t + halfPeriodY)) := hi₀₁.add hi₂
  rw [integral_add hi₀₁₂ hi₃, integral_add hi₀₁ hi₂, integral_add hi hi₁, h₁, h₂, h₃]
  ring

private theorem topPairedHaar_eq_plane :
    (∫ t, planeTopPairedMomentumWeight (planeTopMomentumRepresentative t) *
        topShellHalfSum t * topShellOnTorus t) =
      ((2 * Real.pi) ^ 2)⁻¹ * ∫ p : ℝ × ℝ,
        planeTopPairedMomentumWeight p * (1 - topInnerAlias p) * shellLift 0 p := by
  let F (p : ℝ × ℝ) :=
    planeTopPairedMomentumWeight p * (1 - topInnerAlias p) * shellLift 0 p
  have he : (fun t => planeTopPairedMomentumWeight (planeTopMomentumRepresentative t) *
      topShellHalfSum t * topShellOnTorus t) = (fun t => F (planeTopMomentumRepresentative t)) := by
    funext t
    rw [show topShellHalfSum t = 1 - topInnerAlias (planeTopMomentumRepresentative t)
      from planeTopHalfShell_sum t]
    rfl
  rw [he, UnitAddTorus.integral_preimage _ (fun _ => -(1 / 2 : ℝ)),
    ← integral_indicator (MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc))]
  have hrep :
      (∫ q : Fin 2 → ℝ,
        Set.indicator {q | ∀ i, q i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}
          (fun q => F (planeTopMomentumRepresentative (fun i => (q i : UnitAddCircle)))) q) =
      ∫ q : Fin 2 → ℝ, F ((2 * Real.pi) • (q 0, q 1)) := by
    apply integral_congr_ae
    filter_upwards with q
    by_cases hq : ∀ i, q i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)
    · rw [indicator_of_mem (show q ∈
        {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} from hq)]
      unfold planeTopMomentumRepresentative
      rw [infraredCentralRep_coe (hq 0).1 (by linarith [(hq 0).2]),
        infraredCentralRep_coe (hq 1).1 (by linarith [(hq 1).2])]
      rfl
    · rw [indicator_of_notMem (show q ∉
        {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} from hq)]
      push Not at hq
      obtain ⟨i, hi⟩ := hq
      have hhalf : (1 / 2 : ℝ) ≤ |q i| := by
        by_contra h
        have h' := abs_lt.mp (lt_of_not_ge h)
        exact hi ⟨h'.1, by linarith [h'.2]⟩
      have ho : 2 * Real.pi / 3 ≤ |((2 * Real.pi) • (q 0, q 1) : ℝ × ℝ).1| ∨
          2 * Real.pi / 3 ≤ |((2 * Real.pi) • (q 0, q 1) : ℝ × ℝ).2| := by
        have hπ : 0 < 2 * Real.pi := by positivity
        have hmul := mul_le_mul_of_nonneg_left hhalf hπ.le
        rcases Fin.eq_zero_or_eq_succ i with he | ⟨i, he⟩
        · subst he
          left
          change 2 * Real.pi / 3 ≤ |(2 * Real.pi) * q 0|
          rw [abs_mul, abs_of_pos hπ]
          linarith [Real.pi_pos]
        · have hi : i = 0 := Subsingleton.elim _ _
          subst i
          subst he
          change 2 * Real.pi * (1 / 2) ≤ 2 * Real.pi * |q 1| at hmul
          right
          change 2 * Real.pi / 3 ≤ |(2 * Real.pi) * q 1|
          rw [abs_mul, abs_of_pos hπ]
          linarith [Real.pi_pos]
      simp only [F, shellLift, cutoffLift_zero_of_axis _ ho, sub_zero, mul_zero]
  rw [hrep]
  have hprod : (∫ q : Fin 2 → ℝ, F ((2 * Real.pi) • (q 0, q 1))) =
      ∫ q : ℝ × ℝ, F ((2 * Real.pi) • q) :=
    (measurePreserving_finTwoArrow (volume : Measure ℝ)).integral_comp
      MeasurableEquiv.finTwoArrow.measurableEmbedding (fun q : ℝ × ℝ => F ((2 * Real.pi) • q))
  rw [hprod]
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [Measure.integral_comp_smul_of_nonneg _ _ _ (hR := by positivity), hdim]
  rfl

/-- The two-cross displacement table is the convergent plane integral
with one factor of the top shell and one factor of its half-period sum. -/
theorem topPairedSignTable_eq_planeIntegral :
    (1 / (2 * 16 ^ 2) : ℂ) *
        (topPairedSignTable.map (fun dc =>
          (dc.2 : ℂ) * ∑' x, planeTopCorrelationTerm dc.1.1 dc.1.2 x)).sum =
      ((-1 / 2 : ℝ) * ((2 * Real.pi) ^ 2)⁻¹ * ∫ p : ℝ × ℝ,
        planeTopPairedMomentumWeight p * (1 - topInnerAlias p) * shellLift 0 p : ℝ) := by
  rw [topPairedSignTable_eq_torusIntegral]
  apply congrArg Complex.ofReal
  have he (t : UnitAddTorus (Fin 2)) :
      (-1 / 2 : ℝ) * Real.sin (planeTopMomentumRepresentative t).1 ^ 2 *
        Real.cos (planeTopMomentumRepresentative t).2 ^ 2 *
        ‖planeTopHorizontalProjected t‖ ^ 2 =
      (-1 / 8 : ℝ) * (planeTopPairedMomentumWeight (planeTopMomentumRepresentative t) *
        topShellHalfSum t ^ 2) := by
    rw [planeTopHorizontalProjected_norm_sq,
      ← show topShellHalfSum t = 1 - topInnerAlias (planeTopMomentumRepresentative t)
        from planeTopHalfShell_sum t]
    simp only [planeTopPairedMomentumWeight, mul_pow, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
    have hcos := Real.sin_sq_add_cos_sq (planeTopMomentumRepresentative t).2
    rw [show Real.cos (planeTopMomentumRepresentative t).2 ^ 2 =
      1 - Real.sin (planeTopMomentumRepresentative t).2 ^ 2 by linarith]
    ring
  simp_rw [he]
  rw [integral_const_mul, topPairedHalfSum_integral, topPairedHaar_eq_plane]
  ring

end TiltedIsing.Impl.Reference.GMT17Native
