-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Frozen.V2.Defs.IsWindowCutoff
import TiltedIsing.Frozen.V2.Defs.LocalField
import TiltedIsing.Frozen.V2.Defs.WindowMode
import TiltedIsing.Frozen.V2.Defs.ModeWeight
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology
open scoped ENNReal ContDiff ComplexConjugate

namespace TiltedIsing.V2

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Mode := (ℤ × ℤ) × Bool
private abbrev ModeArray := lp (fun _ : Mode => ℝ) 2
private abbrev Torus := UnitAddTorus (Fin 2)

-- Match the Haar normalization in Mathlib.Analysis.Fourier.AddCircleMulti.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def period (j : ℕ) : ℝ := 4 * ((j : ℝ) + 2)

private theorem period_pos (j : ℕ) : 0 < period j := by
  unfold period
  positivity

private def periodBox (L : ℝ) : Set Plane :=
  {u | ∀ i, u i ∈ Ioc (-L / 2) (L / 2)}

private theorem measurableSet_periodBox (L : ℝ) : MeasurableSet (periodBox L) := by
  have he : periodBox L = ⋂ i : Fin 2, (fun u : Plane => u i) ⁻¹' Ioc (-L / 2) (L / 2) := by
    ext u
    simp [periodBox]
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage (by fun_prop)

private def unitOrigin : Fin 2 → ℝ := fun _ => -1 / 2

private def torusPoint (L : ℝ) (t : Torus) : Plane :=
  L • WithLp.toLp 2 (UnitAddTorus.measurableEquivPiIoc unitOrigin t).val

private theorem measurable_torusPoint (L : ℝ) : Measurable (torusPoint L) := by
  unfold torusPoint
  exact (continuous_const_smul L).measurable.comp
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
      (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc unitOrigin).measurable))

private theorem torusPoint_mem (L : ℝ) (hL : 0 < L) (t : Torus) :
    torusPoint L t ∈ periodBox L := by
  intro i
  have hi := (UnitAddTorus.measurableEquivPiIoc unitOrigin t).property i
  change -1 / 2 < _ ∧ _ ≤ -1 / 2 + 1 at hi
  change -L / 2 < L * _ ∧ L * _ ≤ L / 2
  constructor
  · calc
      -L / 2 = L * (-1 / 2) := by ring
      _ < _ := mul_lt_mul_of_pos_left hi.1 hL
  · calc
      _ ≤ L * (-1 / 2 + 1) := mul_le_mul_of_nonneg_left hi.2 hL.le
      _ = L / 2 := by ring

private theorem torusPoint_mk (L : ℝ) (x : Fin 2 → ℝ)
    (hx : ∀ i, x i ∈ Ioc (unitOrigin i) (unitOrigin i + 1)) :
    torusPoint L (fun i => (x i : UnitAddCircle)) = L • WithLp.toLp 2 x := by
  have he := (UnitAddTorus.measurableEquivPiIoc unitOrigin).apply_symm_apply ⟨x, hx⟩
  rw [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] at he
  simp [torusPoint, he]

private theorem integral_torusPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 0 < L) (G : Plane → E) :
    (∫ t, G (torusPoint L t)) = (L ^ 2)⁻¹ • ∫ u in periodBox L, G u := by
  rw [UnitAddTorus.integral_preimage _ unitOrigin]
  have hm : MeasurableSet {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (unitOrigin i) (unitOrigin i + 1)} :=
    MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  rw [← integral_indicator hm, ← integral_indicator (measurableSet_periodBox L)]
  have he (x : Fin 2 → ℝ) :
      (∀ i, x i ∈ Ioc (unitOrigin i) (unitOrigin i + 1)) ↔
        L • WithLp.toLp 2 x ∈ periodBox L := by
    simp only [periodBox, mem_ofPred_eq, unitOrigin, mem_Ioc, PiLp.smul_apply,
      smul_eq_mul]
    have ha : -L / 2 = L * (-1 / 2) := by ring
    have hb : L / 2 = L * (-1 / 2 + 1) := by ring
    simp only [ha, hb, mul_lt_mul_iff_right₀ hL, mul_le_mul_iff_right₀ hL]
  calc
    _ = ∫ x : Fin 2 → ℝ, (periodBox L).indicator G (L • WithLp.toLp 2 x) := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : ∀ i, x i ∈ Ioc (unitOrigin i) (unitOrigin i + 1)
      · rw [indicator_of_mem (show x ∈ {x : Fin 2 → ℝ | ∀ i,
          x i ∈ Ioc (unitOrigin i) (unitOrigin i + 1)} from hx), indicator_of_mem (he x |>.mp hx),
          torusPoint_mk L x hx]
      · rw [indicator_of_notMem (show x ∉ {x : Fin 2 → ℝ | ∀ i,
          x i ∈ Ioc (unitOrigin i) (unitOrigin i + 1)} from hx), indicator_of_notMem (mt (he x).mpr hx)]
    _ = ∫ u : Plane, (periodBox L).indicator G (L • u) :=
      (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
        (fun u : Plane => (periodBox L).indicator G (L • u))
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg volume _ L (hR := hL.le)]
      simp

private def frequency (m : ℤ × ℤ) : Fin 2 → ℤ := ![m.1, m.2]

private def angle (L : ℝ) (m : ℤ × ℤ) (u : Plane) : ℝ :=
  2 * Real.pi * ((m.1 : ℝ) * u 0 + (m.2 : ℝ) * u 1) / L

private theorem mFourier_torusPoint {L : ℝ} (hL : 0 < L) (m : ℤ × ℤ) (t : Torus) :
    UnitAddTorus.mFourier (frequency m) t = Complex.exp (angle L m (torusPoint L t) * Complex.I) := by
  let x := (UnitAddTorus.measurableEquivPiIoc unitOrigin t).val
  have ht : (fun i => (x i : UnitAddCircle)) = t :=
    (UnitAddTorus.measurableEquivPiIoc unitOrigin).symm_apply_apply t
  have hpoint : torusPoint L t = L • WithLp.toLp 2 x := rfl
  have hl : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [hpoint]
  conv_lhs => rw [← ht]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    frequency, Matrix.cons_val_zero, Matrix.cons_val_one, fourier_coe_apply,
    Complex.ofReal_one, div_one, ← Complex.exp_add, angle, PiLp.smul_apply,
    smul_eq_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_intCast, Complex.ofReal_ofNat]
  congr 1
  field_simp

private def halfPeriodBox (L : ℝ) : Set Plane :=
  {u | ∀ i, u i ∈ Icc (-L / 2) (L / 2)}

private theorem isCompact_halfPeriodBox (L : ℝ) : IsCompact (halfPeriodBox L) := by
  convert (isCompact_univ_pi (fun _ : Fin 2 => isCompact_Icc (a := -L / 2) (b := L / 2))).image
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)) using 1
  ext u
  change (∀ i, u i ∈ Icc (-L / 2) (L / 2)) ↔
    ∃ x : Fin 2 → ℝ, (∀ i ∈ (univ : Set (Fin 2)), x i ∈ Icc (-L / 2) (L / 2)) ∧
      WithLp.toLp 2 x = u
  exact ⟨fun h => ⟨WithLp.ofLp u, fun i _ => h i, rfl⟩,
    fun ⟨x, hx, he⟩ i => he ▸ hx i (mem_univ i)⟩

private abbrev BoundedOnCompacts (f : Plane → ℝ) : Prop :=
  ∀ K : Set Plane, IsCompact K → ∃ C : ℝ, ∀ u ∈ K, ‖f u‖ ≤ C

private theorem continuous_boundedOnCompacts {f : Plane → ℝ} (hf : Continuous f) :
    BoundedOnCompacts f := by
  intro K hK
  obtain ⟨C, hC⟩ := (hK.image hf).isBounded.exists_norm_le
  exact ⟨C, fun u hu => hC _ ⟨u, hu, rfl⟩⟩

private theorem periodBox_subset_halfPeriodBox (L : ℝ) : periodBox L ⊆ halfPeriodBox L :=
  fun _ hx i => ⟨(hx i).1.le, (hx i).2⟩

private theorem memLp_periodBox {f : Plane → ℝ} (hm : Measurable f)
    (hb : BoundedOnCompacts f) (L : ℝ) : MemLp f 2 (volume.restrict (periodBox L)) := by
  have : IsFiniteMeasure (volume.restrict (periodBox L)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (periodBox_subset_halfPeriodBox L)).trans_lt
        (isCompact_halfPeriodBox L).measure_lt_top⟩
  obtain ⟨C, hC⟩ := hb _ (isCompact_halfPeriodBox L)
  refine MemLp.of_bound hm.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_periodBox L)] with u hu
  exact hC u (periodBox_subset_halfPeriodBox L hu)

private theorem tsupport_cutoff_subset_periodBox {χ : ℕ → Plane → ℝ}
    (hχ : IsWindowCutoff χ) (j : ℕ) : tsupport (χ j) ⊆ periodBox (period j) := by
  intro u hu i
  have hi := abs_lt.mp ((hχ j).2.2 hu i)
  unfold period
  constructor <;> linarith

private theorem hasCompactSupport_cutoff {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    (j : ℕ) : HasCompactSupport (χ j) :=
  (isCompact_halfPeriodBox (period j)).of_isClosed_subset isClosed_closure
    ((tsupport_cutoff_subset_periodBox hχ j).trans (periodBox_subset_halfPeriodBox _))

private def torusWindow (χ : ℕ → Plane → ℝ) (j : ℕ) (f : Plane → ℝ) (t : Torus) : ℂ :=
  ((χ j (torusPoint (period j) t) * f (torusPoint (period j) t) : ℝ) : ℂ)

private theorem memLp_torusWindow {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    (j : ℕ) {f : Plane → ℝ} (hf : Measurable f) (hb : BoundedOnCompacts f) :
    MemLp (torusWindow χ j f) 2 volume := by
  have hK := isCompact_halfPeriodBox (period j)
  obtain ⟨C, hC⟩ := hb _ hK
  obtain ⟨D, hD⟩ := continuous_boundedOnCompacts (hχ j).1.continuous _ hK
  have hm : Measurable (torusWindow χ j f) :=
    Complex.continuous_ofReal.measurable.comp
      (((hχ j).1.continuous.measurable.comp (measurable_torusPoint _)).mul
        (hf.comp (measurable_torusPoint _)))
  refine MemLp.of_bound hm.aestronglyMeasurable (max 0 D * max 0 C) (.of_forall fun t => ?_)
  have ht := periodBox_subset_halfPeriodBox _ (torusPoint_mem _ (period_pos j) t)
  rw [torusWindow, Complex.norm_real, norm_mul]
  exact mul_le_mul ((hD _ ht).trans (le_max_right _ _))
    ((hC _ ht).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)

private def complexPart (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

private def frequencyEquiv : (ℤ × ℤ) ≃ (Fin 2 → ℤ) := (finTwoArrowEquiv ℤ).symm

private theorem frequencyEquiv_apply (m : ℤ × ℤ) : frequencyEquiv m = frequency m := rfl

private theorem weight_nonneg (s : ℝ) (m : ℤ × ℤ) : 0 ≤ modeWeight s m := by
  unfold modeWeight
  positivity

private theorem weight_le_one {s : ℝ} (hs : 0 ≤ s) (m : ℤ × ℤ) : modeWeight s m ≤ 1 := by
  unfold modeWeight
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (m.1 : ℝ), sq_nonneg (m.2 : ℝ)]) (by linarith)

private abbrev FourierArray := lp (fun _ : Fin 2 → ℤ => ℂ) 2

private def readFourier (s : ℝ) (A : FourierArray) (i : Mode) : ℝ :=
  modeWeight s i.1 * complexPart i.2 (A (-frequencyEquiv i.1))

private theorem sum_sq_readFourier {s : ℝ} (hs : 0 ≤ s) (A : FourierArray) :
    (∃ h : Memℓp (readFourier s A) 2,
      ‖(⟨readFourier s A, h⟩ : ModeArray)‖ ≤ ‖A‖) := by
  let q : ℤ × ℤ → ℝ := fun m => ‖A (-frequencyEquiv m)‖ ^ 2
  let e := frequencyEquiv.trans (Equiv.neg (Fin 2 → ℤ))
  have hsq : Summable (fun n : Fin 2 → ℤ => ‖A n‖ ^ 2) := by
    simpa using (lp.memℓp A).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hq : Summable q := e.summable_iff.mpr hsq
  have hrow (m : ℤ × ℤ) :
      ∑' b, ‖readFourier s A (m, b)‖ ^ 2 ≤ q m := by
    rw [tsum_fintype, Fintype.sum_bool]
    simp only [readFourier, complexPart, Bool.false_eq_true, ite_false, ite_true, norm_mul,
      Real.norm_eq_abs, mul_pow, sq_abs, abs_of_nonneg (weight_nonneg s m)]
    have hparts (z : ℂ) : z.im ^ 2 + z.re ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [← mul_add, hparts]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (weight_nonneg s m) (weight_le_one hs m))
  have hsum : Summable (fun i : Mode => ‖readFourier s A i‖ ^ 2) := by
    refine (summable_prod_of_nonneg (fun i => sq_nonneg ‖readFourier s A i‖)).mpr
      ⟨fun _ => (hasSum_fintype _).summable, hq.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _) hrow⟩
  have hmem : Memℓp (readFourier s A) 2 := memℓp_gen (by simpa using hsum)
  refine ⟨hmem, lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg _) ?_⟩
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have htail := hq.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _) hrow
  calc
    _ = ∑' m, ∑' b, ‖readFourier s A (m, b)‖ ^ 2 := hsum.tsum_prod
    _ ≤ ∑' m, q m := Summable.tsum_le_tsum hrow htail hq
    _ = ∑' n : Fin 2 → ℤ, ‖A n‖ ^ 2 := e.tsum_eq (fun n : Fin 2 → ℤ => ‖A n‖ ^ 2)
    _ = _ := by simpa using
      (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) A).symm

private def windowArray {s : ℝ} (hs : 0 ≤ s) (χ : ℕ → Plane → ℝ) (j : ℕ)
    {f : Plane → ℝ} (hf : MemLp (torusWindow χ j f) 2 volume) : ModeArray :=
  let A := UnitAddTorus.mFourierBasis.repr (hf.toLp _)
  (period j ^ 2) • ⟨readFourier s A, (sum_sq_readFourier hs A).choose⟩

private theorem windowArray_apply {s : ℝ} (hs : 0 ≤ s) {χ : ℕ → Plane → ℝ}
    (hχ : IsWindowCutoff χ) (j : ℕ) {f : Plane → ℝ} (hf : MemLp (torusWindow χ j f) 2 volume)
    (i : Mode) :
    windowArray hs χ j hf i = modeWeight s i.1 * ∫ u, windowMode χ j i u * f u := by
  let L := period j
  let G : Plane → ℂ := fun u => Complex.exp (angle L i.1 u * Complex.I) *
    (↑(χ j u * f u) : ℂ)
  have hcoeff : UnitAddTorus.mFourierBasis.repr (hf.toLp _) (-frequencyEquiv i.1) =
      ∫ t, G (torusPoint L t) := by
    rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierCoeff, neg_neg,
      frequencyEquiv_apply]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [smul_eq_mul, ht, mFourier_torusPoint (period_pos j)]
    rfl
  have hG : Integrable (fun t => G (torusPoint L t)) volume := by
    apply (hf.integrable (by norm_num)).congr'
    · exact ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (show Continuous (angle L i.1) by
            unfold angle
            fun_prop)).mul continuous_const)).measurable.comp
            (measurable_torusPoint L)).aestronglyMeasurable.mul hf.aestronglyMeasurable
    · exact .of_forall fun t => by
        simp [G, torusWindow, L, Complex.norm_exp_ofReal_mul_I]
  have hpart : complexPart i.2 (∫ t, G (torusPoint L t)) =
      ∫ t, windowMode χ j i (torusPoint L t) * f (torusPoint L t) := by
    cases hb : i.2
    · simp only [complexPart, Bool.false_eq_true, ite_false]
      change Complex.reCLM (∫ t, G (torusPoint L t)) = _
      rw [← Complex.reCLM.integral_comp_comm hG]
      apply integral_congr_ae
      filter_upwards with t
      simp only [G, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re,
        windowMode, hb, Bool.false_eq_true, ite_false, angle, L, period]
      ring
    · simp only [complexPart, ite_true]
      change Complex.imCLM (∫ t, G (torusPoint L t)) = _
      rw [← Complex.imCLM.integral_comp_comm hG]
      apply integral_congr_ae
      filter_upwards with t
      simp only [G, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add, Complex.exp_ofReal_mul_I_im,
        windowMode, hb, ite_true, angle, L, period]
      ring
  change L ^ 2 * (modeWeight s i.1 *
    complexPart i.2 (UnitAddTorus.mFourierBasis.repr (hf.toLp _) (-frequencyEquiv i.1))) = _
  rw [hcoeff, hpart, integral_torusPoint (period_pos j) (fun u => windowMode χ j i u * f u)]
  have hbox :
      (∫ u in periodBox L, windowMode χ j i u * f u) =
        ∫ u, windowMode χ j i u * f u := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    have hz := image_eq_zero_of_notMem_tsupport (fun h => hu (tsupport_cutoff_subset_periodBox hχ j h))
    simp [windowMode, hz]
  rw [hbox, smul_eq_mul]
  have hL : L ≠ 0 := (period_pos j).ne'
  dsimp only [L] at hL ⊢
  field_simp

private theorem lpNorm_sq_eq_integral {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂μ := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _),
    ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
  norm_num

private theorem windowArray_norm_le {s : ℝ} (hs : 0 ≤ s) {χ : ℕ → Plane → ℝ}
    (hχ : IsWindowCutoff χ) (j : ℕ) {f : Plane → ℝ} (hm : Measurable f)
    (hb : BoundedOnCompacts f) {C : ℝ} (hC : 0 ≤ C)
    (hcut : ∀ u ∈ halfPeriodBox (period j), ‖χ j u‖ ≤ C) :
    ‖windowArray hs χ j (memLp_torusWindow hχ j hm hb)‖ ≤
      period j * C * (eLpNorm f 2 (volume.restrict (periodBox (period j)))).toReal := by
  let L := period j
  let hf := memLp_torusWindow hχ j hm hb
  let N := (eLpNorm f 2 (volume.restrict (periodBox L))).toReal
  have hnorm : ‖hf.toLp _‖ ≤ L⁻¹ * C * N := by
    apply (sq_le_sq₀ (norm_nonneg _) (by
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (period_pos j).le) hC) ENNReal.toReal_nonneg)).mp
    rw [Lp.norm_toLp, lpNorm_sq_eq_integral hf]
    change (∫ t, ‖torusWindow χ j f t‖ ^ 2) ≤ (L⁻¹ * C * N) ^ 2
    simp only [torusWindow, Complex.norm_real]
    rw [integral_torusPoint (period_pos j) (fun u => ‖χ j u * f u‖ ^ 2)]
    have hu := memLp_periodBox hm hb L
    have hp : BoundedOnCompacts (fun u => χ j u * f u) := by
      intro K hK
      obtain ⟨D, hD⟩ := continuous_boundedOnCompacts (hχ j).1.continuous _ hK
      obtain ⟨B, hB⟩ := hb _ hK
      refine ⟨max D 0 * max B 0, fun u h => ?_⟩
      rw [norm_mul]
      exact mul_le_mul ((hD u h).trans (le_max_left _ _))
        ((hB u h).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    have hle : (∫ u in periodBox L, ‖χ j u * f u‖ ^ 2) ≤
        C ^ 2 * ∫ u in periodBox L, ‖f u‖ ^ 2 := by
      rw [← integral_const_mul]
      apply integral_mono_ae
        ((memLp_periodBox ((hχ j).1.continuous.measurable.mul hm) hp L).integrable_norm_pow
          (by norm_num))
        ((hu.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul _)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_periodBox L)] with u h
      change ‖χ j u * f u‖ ^ 2 ≤ C ^ 2 * ‖f u‖ ^ 2
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (norm_nonneg _) hC).mpr (hcut u (periodBox_subset_halfPeriodBox L h))) (sq_nonneg _)
    calc
      _ ≤ (L ^ 2)⁻¹ * (C ^ 2 * N ^ 2) := by
        rw [smul_eq_mul, show N ^ 2 = _ from lpNorm_sq_eq_integral hu]
        exact mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by ring
  change ‖windowArray hs χ j hf‖ ≤ L * C * N
  let A := UnitAddTorus.mFourierBasis.repr (hf.toLp _)
  have hA : ‖A‖ = ‖hf.toLp _‖ := UnitAddTorus.mFourierBasis.repr.norm_map _
  rw [windowArray, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ L ^ 2 * ‖A‖ := mul_le_mul_of_nonneg_left
      (sum_sq_readFourier hs A).choose_spec (sq_nonneg _)
    _ ≤ L ^ 2 * (L⁻¹ * C * N) := by gcongr; simpa only [hA] using hnorm
    _ = _ := by field_simp [(period_pos j).ne']

private theorem continuous_windowMode {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    (j : ℕ) (i : Mode) : Continuous (windowMode χ j i) := by
  have hc := (hχ j).1.continuous
  cases i with
  | mk m b =>
    cases b <;> unfold windowMode <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      fun_prop

private theorem hasCompactSupport_windowMode {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    (j : ℕ) (i : Mode) : HasCompactSupport (windowMode χ j i) := by
  apply HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_cutoff hχ j).isCompact
  intro u hu
  contrapose! hu
  simp [windowMode, image_eq_zero_of_notMem_tsupport hu]

private theorem integrable_mul_of_compact {f b : Plane → ℝ} (hm : Measurable f)
    (hb : BoundedOnCompacts f) (hc : Continuous b) (hs : HasCompactSupport b) :
    Integrable (fun u => b u * f u) := by
  obtain ⟨C, hC⟩ := hb _ hs.isCompact
  apply ((hc.integrable_of_hasCompactSupport hs).norm.const_mul (max 0 C)).mono'
    (hc.measurable.mul hm).aestronglyMeasurable
  filter_upwards with u
  by_cases hu : u ∈ tsupport b
  · change ‖b u * f u‖ ≤ _
    rw [norm_mul, mul_comm ‖b u‖]
    exact mul_le_mul_of_nonneg_right ((hC u hu).trans (le_max_right _ _)) (norm_nonneg _)
  · change ‖b u * f u‖ ≤ _
    simp [image_eq_zero_of_notMem_tsupport hu]

private theorem boundedOnCompacts_sub {f g : Plane → ℝ} (hf : BoundedOnCompacts f)
    (hg : BoundedOnCompacts g) : BoundedOnCompacts (f - g) := by
  intro K hK
  obtain ⟨C, hC⟩ := hf K hK
  obtain ⟨D, hD⟩ := hg K hK
  exact ⟨C + D, fun u hu => (norm_sub_le _ _).trans (add_le_add (hC u hu) (hD u hu))⟩

private theorem periodBox_mono {j n : ℕ} (h : j ≤ n) :
    periodBox (period j) ⊆ periodBox (period n) := by
  have hp : period j ≤ period n := by
    unfold period
    gcongr
  intro u hu i
  exact ⟨by have := (hu i).1; linarith, by have := (hu i).2; linarith⟩

private def windowArraysOfFunction {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    {s : ℝ} (hs : 0 ≤ s) {f : Plane → ℝ} (hf : Measurable f) (hb : BoundedOnCompacts f) :
    WindowArrays :=
  fun j => windowArray hs χ j (memLp_torusWindow hχ j hf hb)

private theorem windowArraysOfFunction_apply {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    {s : ℝ} (hs : 0 ≤ s) {f : Plane → ℝ} (hf : Measurable f) (hb : BoundedOnCompacts f)
    (j : ℕ) (i : Mode) :
    windowArraysOfFunction hχ hs hf hb j i = modeWeight s i.1 * ∫ u, windowMode χ j i u * f u :=
  windowArray_apply hs hχ j _ i

private theorem windowArraysOfFunction_sub {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    {s : ℝ} (hs : 0 ≤ s) {f g : Plane → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : BoundedOnCompacts f) (hgb : BoundedOnCompacts g) (j : ℕ) :
    windowArraysOfFunction hχ hs hf hfb j - windowArraysOfFunction hχ hs hg hgb j =
      windowArraysOfFunction hχ hs (hf.sub hg) (boundedOnCompacts_sub hfb hgb) j := by
  apply lp.ext
  funext i
  rw [lp.coeFn_sub, Pi.sub_apply]
  simp only [windowArraysOfFunction_apply]
  simp_rw [Pi.sub_apply, mul_sub]
  rw [integral_sub (integrable_mul_of_compact hf hfb (continuous_windowMode hχ j i)
    (hasCompactSupport_windowMode hχ j i))
    (integrable_mul_of_compact hg hgb (continuous_windowMode hχ j i)
      (hasCompactSupport_windowMode hχ j i))]
  ring

private theorem windowArraysOfFunction_mem_closure {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    {s : ℝ} (hs : 0 ≤ s) {f : Plane → ℝ} (hf : Measurable f) (hb : BoundedOnCompacts f) :
    windowArraysOfFunction hχ hs hf hb ∈ closure {z : WindowArrays | ∃ g : Plane → ℝ,
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ j i, z j i = modeWeight s i.1 * ∫ u, windowMode χ j i u * g u} := by
  have happ (n : ℕ) := (memLp_periodBox hf hb (period n)).exist_eLpNorm_sub_le
    (by simp) (by norm_num) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose g hgc hgs hgn using happ
  let H (n : ℕ) := windowArraysOfFunction hχ hs (hgs n).continuous.measurable
      (continuous_boundedOnCompacts (hgs n).continuous)
  refine mem_closure_of_tendsto (b := atTop) (f := H) ?_ (.of_forall fun n => ?_)
  · apply tendsto_pi_nhds.mpr
    intro j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨C, hC⟩ :=
      continuous_boundedOnCompacts (hχ j).1.continuous _ (isCompact_halfPeriodBox (period j))
    refine squeeze_zero_norm' ?_
      (by simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (period j * max 0 C))
    filter_upwards [eventually_ge_atTop j] with n hn
    rw [norm_norm, norm_sub_rev]
    dsimp only [H]
    rw [windowArraysOfFunction_sub]
    refine (windowArray_norm_le hs hχ j (hf.sub (hgs n).continuous.measurable)
      (boundedOnCompacts_sub hb (continuous_boundedOnCompacts (hgs n).continuous))
      (le_max_left _ _) fun u hu =>
      (hC u hu).trans (le_max_right _ _)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (period_pos j).le (le_max_left _ _))
    have hμ := Measure.restrict_mono (periodBox_mono hn) (le_refl (volume : Measure Plane))
    have hle := (eLpNorm_mono_measure (f - g n) hμ).trans (hgn n)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  · exact ⟨g n, hgs n, hgc n, windowArraysOfFunction_apply hχ hs _ _⟩

end

end TiltedIsing.V2
