-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.CoordinateErrorRateWindow
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferStatement
import all TiltedIsing.Impl.V2.LocalFieldFourier
import TiltedIsing.Impl.V2.CoordinateErrorRate
import TiltedIsing.Impl.V2.ModeWeightInterpolation
import all TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmMoment
import all TiltedIsing.Impl.Transfer.QuantitativeCoordinateErrorNode
import TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferFidiProof
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Convergence in probability of the pinned coordinate-change error -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology TiltedIsing.Impl.Lozenge TiltedIsing.V2
open scoped ContDiff ENNReal

/-- The squared weighted coefficient norm of the pinned error tends to zero in probability
in each window of the normalized physical Palm law (Proposition 6.6 [`prop:physical-height-transfer`]; the proof of Proposition 6.6 [`prop:physical-height-transfer`]). -/
def CoordinateChangeWindowErrorVanishesInProbability
    (L : StationaryErgodicLozengeLaw) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  HmsosDiagonalHeightSecondMoment L →
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∫ x, ψ x = 1) → IsWindowCutoff χ →
    ∀ (s : ℝ), 0 < s → ∀ j : ℕ,
      let μ := hmsosTransferPalmMeasure L
      let integrand (k : ℕ+) (M : PlaneHoneycombMatching) (i : (ℤ × ℤ) × Bool)
          (x : EuclideanSpace ℝ (Fin 2)) :=
        coordinateChangeErrorDensity L M k (coordinateChangeEuclideanProductMeasurableEquiv x) *
          pinnedMode 0 ψ χ j i x
      let term (k : ℕ+) (M : PlaneHoneycombMatching) (i : (ℤ × ℤ) × Bool) :=
        modeWeight s i.1 ^ 2 * (∫ x, integrand k M i x) ^ 2
      (∀ k, (∀ᵐ M ∂μ, (∀ i, Integrable (integrand k M i) volume) ∧ Summable (term k M)) ∧
        AEMeasurable (fun M => ∑' i, term k M i) μ) ∧
      TendstoInMeasure μ (fun k M => ∑' i, term k M i) atTop (fun _ => 0)

private abbrev ErrorPlane := EuclideanSpace ℝ (Fin 2)

private theorem physicalPalmReferenceHeight_jointMeasurable :
    Measurable (fun q : PlaneHoneycombMatching × (ℤ × ℤ) =>
      (physicalPalmReferenceHeight q.1 q.2 : ℝ)) :=
  measurable_from_prod_countable_left fun z =>
    (measurable_of_countable (fun h : ℤ => (h : ℝ))).comp
      (hmsosPhysicalPalmReferenceHeight_measurable.eval (a := z))

private theorem coordinateChangeErrorDensity_jointMeasurable
    (L : StationaryErgodicLozengeLaw) (k : ℕ+) :
    Measurable (fun p : PlaneHoneycombMatching × ErrorPlane =>
      coordinateChangeErrorDensity L p.1 k (coordinateChangeEuclideanProductMeasurableEquiv p.2)) := by
  let Ω := PlaneHoneycombMatching × ErrorPlane
  let u : Ω → DiagonalPoint := fun p =>
    ((k : ℝ) * (hmsosPhysicalProductCoordinateEquiv p.2).1,
      (k : ℝ) * (hmsosPhysicalProductCoordinateEquiv p.2).2)
  let z : Ω → ℤ × ℤ := fun p => (⌊(u p).1⌋, ⌊(u p).2⌋)
  let ρ := lozengeOrientationDensity L 2
  let θ₁ := lozengeOrientationDensity L 0 / ρ
  let θ₂ := lozengeOrientationDensity L 1 / ρ
  let shift : Ω → ℝ := fun p => θ₁ * (u p).1 + θ₂ * (u p).2
  let v : Ω → DiagonalPoint := fun p => ((u p).1 + shift p, (u p).2 + shift p)
  have hu : Measurable u := by
    have hc : Continuous (fun x : ErrorPlane =>
        ((k : ℝ) * (hmsosPhysicalProductCoordinateEquiv x).1,
          (k : ℝ) * (hmsosPhysicalProductCoordinateEquiv x).2)) := by fun_prop
    exact hc.measurable.comp measurable_snd
  have hz : Measurable z :=
    (Int.measurable_floor.comp hu.fst).prodMk (Int.measurable_floor.comp hu.snd)
  have hcast : Measurable (fun h : ℤ => (h : ℝ)) := measurable_of_countable _
  have h₁ : Measurable (fun p => θ₁ * ((z p).1 : ℝ)) :=
    measurable_const.mul (hcast.comp hz.fst)
  have h₂ : Measurable (fun p => θ₂ * ((z p).2 : ℝ)) :=
    measurable_const.mul (hcast.comp hz.snd)
  have hh : Measurable (fun p : Ω => (physicalPalmReferenceHeight p.1 (z p) : ℝ)) := by
    have hp : Measurable (fun p : Ω => (p.1, z p)) := measurable_fst.prodMk hz
    exact physicalPalmReferenceHeight_jointMeasurable.comp (f := fun p : Ω => (p.1, z p)) hp
  have hs : Measurable shift :=
    (measurable_const.mul hu.fst).add (measurable_const.mul hu.snd)
  have hv : Measurable v := (hu.fst.add hs).prodMk (hu.snd.add hs)
  have hd : Measurable (fun p : Ω => ρ⁻¹ * coordinateChangeCenteredHeight L p.1 (v p)) := by
    apply measurable_const.mul
    have hp : Measurable (fun p : Ω => (v p, p.1)) := hv.prodMk measurable_fst
    exact (coordinateChangeCenteredHeight_jointMeasurable L).comp (f := fun p : Ω => (v p, p.1)) hp
  change Measurable (fun p : Ω =>
    (physicalPalmReferenceHeight p.1 (z p) : ℝ) + θ₁ * ((z p).1 : ℝ) +
      θ₂ * ((z p).2 : ℝ) - ρ⁻¹ * coordinateChangeCenteredHeight L p.1 (v p))
  exact ((hh.add h₁).add h₂).sub hd

private theorem coordinateChangeErrorDensity_boundedOnCompacts
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (k : ℕ+) :
    BoundedOnCompacts (fun x =>
      coordinateChangeErrorDensity L M k (coordinateChangeEuclideanProductMeasurableEquiv x)) := by
  let u : ErrorPlane → DiagonalPoint := fun x =>
    ((k : ℝ) * (hmsosPhysicalProductCoordinateEquiv x).1,
      (k : ℝ) * (hmsosPhysicalProductCoordinateEquiv x).2)
  let θ₁ := lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2
  let θ₂ := lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2
  let shift : ErrorPlane → ℝ := fun x => θ₁ * (u x).1 + θ₂ * (u x).2
  let d : ErrorPlane → ℝ := fun x => (lozengeOrientationDensity L 2)⁻¹ *
    coordinateChangeCenteredHeight L M ((u x).1 + shift x, (u x).2 + shift x)
  have hu : Continuous u := by dsimp [u]; fun_prop
  have hd : Continuous d := by
    unfold d
    apply continuous_const.mul ((coordinateChangeCenteredHeight_continuous L M).comp ?_)
    dsimp [shift]
    fun_prop
  intro K hK
  obtain ⟨R₀, hR₀⟩ := (hK.image hu).isBounded.exists_norm_le
  let R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  obtain ⟨B, _, hB⟩ := physicalPalmReferenceHeight_abs_bounded_on_box M R hR
  obtain ⟨C, hC⟩ := continuous_boundedOnCompacts hd K hK
  refine ⟨B + |θ₁| * (R + 1) + |θ₂| * (R + 1) + C, ?_⟩
  intro x hx
  have hux : ‖u x‖ ≤ R := (hR₀ _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have h₁ : |(u x).1| ≤ R := (le_max_left _ _).trans hux
  have h₂ : |(u x).2| ≤ R := (le_max_right _ _).trans hux
  have hf (z : ℝ) (hz : |z| ≤ R) : |(⌊z⌋ : ℝ)| ≤ R + 1 := by
    have hz' := abs_le.mp hz
    have hl := Int.lt_floor_add_one z
    have hr := Int.floor_le z
    exact abs_le.mpr ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  change |(physicalPalmReferenceHeight M (⌊(u x).1⌋, ⌊(u x).2⌋) : ℝ) +
    θ₁ * (⌊(u x).1⌋ : ℝ) + θ₂ * (⌊(u x).2⌋ : ℝ) - d x| ≤ _
  calc
    _ ≤ |(physicalPalmReferenceHeight M (⌊(u x).1⌋, ⌊(u x).2⌋) : ℝ) +
          θ₁ * (⌊(u x).1⌋ : ℝ) + θ₂ * (⌊(u x).2⌋ : ℝ)| + |d x| := abs_sub _ _
    _ ≤ _ := by
      rw [← Real.norm_eq_abs (d x)]
      refine add_le_add ?_ (hC x hx)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (abs_add_le _ _).trans (add_le_add (hB _ h₁ h₂) ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hf _ h₁) (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hf _ h₂) (abs_nonneg _)

private theorem windowFourier_sq_bound
    {χ : ℕ → ErrorPlane → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ)
    {f : ErrorPlane → ℝ} (hf : Measurable f) (hb : BoundedOnCompacts f) :
    Summable (fun i => (∫ x, windowMode χ j i x * f x) ^ 2) ∧
      (∑' i, (∫ x, windowMode χ j i x * f x) ^ 2) ≤
        period j ^ 2 * ∫ x, (χ j x * f x) ^ 2 := by
  let ht := memLp_torusWindow hχ j hf hb
  let W := windowArray (show 0 ≤ (0 : ℝ) by rfl) χ j ht
  have hW (i : (ℤ × ℤ) × Bool) : W i = ∫ x, windowMode χ j i x * f x := by
    rw [show W = windowArray _ χ j ht from rfl, windowArray_apply (by rfl) hχ j]
    simp [modeWeight]
  have hsum := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp W)
  have hnorm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) W
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, hW, Real.norm_eq_abs, sq_abs] at hsum hnorm
  refine ⟨hsum, ?_⟩
  rw [← hnorm]
  let A := UnitAddTorus.mFourierBasis.repr (ht.toLp _)
  have hw : ‖W‖ ≤ period j ^ 2 * ‖ht.toLp _‖ := by
    change ‖(period j ^ 2) • (⟨readFourier 0 A, (sum_sq_readFourier (by rfl) A).choose⟩ :
      ModeArray)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      ((sum_sq_readFourier (by rfl) A).choose_spec.trans_eq
        (UnitAddTorus.mFourierBasis.repr.norm_map _)) (sq_nonneg _)
  have hi : ‖ht.toLp _‖ ^ 2 =
      (period j ^ 2)⁻¹ * ∫ x, (χ j x * f x) ^ 2 := by
    rw [Lp.norm_toLp, lpNorm_sq_eq_integral ht]
    simp only [torusWindow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [integral_torusPoint (period_pos j) (fun x => (χ j x * f x) ^ 2), smul_eq_mul]
    congr 1
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz := image_eq_zero_of_notMem_tsupport
      (fun h => hx (tsupport_cutoff_subset_periodBox hχ j h))
    simp [hz]
  calc
    _ ≤ (period j ^ 2 * ‖ht.toLp _‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    _ = _ := by rw [mul_pow, hi]; field_simp [(period_pos j).ne']

private theorem windowError_coefficients
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (k : ℕ+)
    {ψ : ErrorPlane → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    {χ : ℕ → ErrorPlane → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ) :
    let D := fun x => coordinateChangeErrorDensity L M k (coordinateChangeEuclideanProductMeasurableEquiv x)
    let f := fun x => D x - ∫ y, D y * ψ y
    let a := fun i => ∫ x, D x * pinnedMode 0 ψ χ j i x
    (∀ i, Integrable (fun x => D x * pinnedMode 0 ψ χ j i x) volume) ∧
      Summable (fun i => a i ^ 2) ∧
      (∑' i, a i ^ 2) ≤ period j ^ 2 * ∫ x, (χ j x * f x) ^ 2 := by
  intro D f a
  have hp : Measurable (fun x : ErrorPlane => (M, x)) :=
    measurable_const.prodMk measurable_id
  have hD : Measurable D :=
    (coordinateChangeErrorDensity_jointMeasurable L k).comp (f := fun x : ErrorPlane => (M, x)) hp
  have hDb : BoundedOnCompacts D := coordinateChangeErrorDensity_boundedOnCompacts L M k
  have hpin : Integrable (fun x => D x * ψ x) := by
    simpa only [mul_comm] using integrable_mul_of_compact hD hDb hψ hψc
  have htests (i : (ℤ × ℤ) × Bool) :
      Integrable (fun x => D x * pinnedMode 0 ψ χ j i x) ∧
        a i = ∫ x, windowMode χ j i x * f x := by
    let w := windowMode χ j i
    let c := ∫ x, w x
    have hwc := continuous_windowMode hχ j i
    have hwi : Integrable w volume :=
      hwc.integrable_of_hasCompactSupport (hasCompactSupport_windowMode hχ j i)
    have hDw : Integrable (fun x => D x * w x) := by
      simpa only [mul_comm] using integrable_mul_of_compact hD hDb hwc
        (hasCompactSupport_windowMode hχ j i)
    have hfun : (fun x => D x * pinnedMode 0 ψ χ j i x) =
        fun x => D x * w x - c * (D x * ψ x) := by
      funext x
      simp only [pinnedMode, modeWeight, neg_zero, zero_div, Real.rpow_zero, one_mul]
      dsimp [w, c]
      ring
    refine ⟨hfun ▸ hDw.sub (hpin.const_mul c), ?_⟩
    change (∫ x, D x * pinnedMode 0 ψ χ j i x) = _
    rw [hfun, integral_sub hDw (hpin.const_mul c), integral_const_mul]
    have hprod : (fun x => w x * f x) =
        fun x => D x * w x - (∫ y, D y * ψ y) * w x := by
      funext x
      dsimp [f]
      ring
    change _ = ∫ x, w x * f x
    rw [hprod, integral_sub hDw (hwi.const_mul _), integral_const_mul]
    dsimp [c]
    ring
  have hfb : BoundedOnCompacts f := boundedOnCompacts_sub hDb
    (continuous_boundedOnCompacts (f := fun _ => ∫ y, D y * ψ y) continuous_const)
  have hfm : Measurable f := hD.sub measurable_const
  obtain ⟨hsum, hbd⟩ := windowFourier_sq_bound hχ j hfm hfb
  have ha (i : (ℤ × ℤ) × Bool) : (∫ x, windowMode χ j i x * f x) = a i := (htests i).2.symm
  exact ⟨fun i => (htests i).1, by simpa only [ha] using hsum, by simpa only [ha] using hbd⟩

private theorem windowError_weight_mono {s t : ℝ} (hst : t ≤ s)
    (a : (ℤ × ℤ) × Bool → ℝ)
    (ht : Summable fun i => modeWeight t i.1 ^ 2 * a i ^ 2) :
    Summable (fun i => modeWeight s i.1 ^ 2 * a i ^ 2) ∧
      (∑' i, modeWeight s i.1 ^ 2 * a i ^ 2) ≤ ∑' i, modeWeight t i.1 ^ 2 * a i ^ 2 := by
  have hle (i : (ℤ × ℤ) × Bool) :
      modeWeight s i.1 ^ 2 * a i ^ 2 ≤ modeWeight t i.1 ^ 2 * a i ^ 2 := by
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) ?_ 2)
      (sq_nonneg _)
    unfold modeWeight
    apply Real.rpow_le_rpow_of_exponent_le
    · have h₁ := sq_nonneg (i.1.1 : ℝ)
      have h₂ := sq_nonneg (i.1.2 : ℝ)
      linarith
    · linarith
  have hsum := ht.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hle
  exact ⟨hsum, hsum.tsum_le_tsum hle ht⟩

private theorem log_affine_div_rpow_tendsto_zero {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    Tendsto (fun x : ℝ => Real.log (2 + 2 * C * x) / x ^ δ) atTop (𝓝 0) := by
  have hlog := (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero
  have hconst := (tendsto_const_nhds : Tendsto (fun _ : ℝ => Real.log (2 + 2 * C))
    atTop (𝓝 (Real.log (2 + 2 * C)))).div_atTop (tendsto_rpow_atTop hδ)
  have hup : Tendsto (fun x : ℝ => (Real.log (2 + 2 * C) + Real.log x) / x ^ δ) atTop (𝓝 0) := by
    simpa only [← add_div, add_zero] using hconst.add hlog
  apply squeeze_zero' _ _ hup
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg (by nlinarith [mul_nonneg hC (show 0 ≤ x by linarith)]))
      (Real.rpow_nonneg (by linarith) _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hx0.le _)
    rw [← Real.log_mul (by positivity : (2 + 2 * C) ≠ 0) hx0.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)

private theorem windowError_endpoint_three_rate {B D m x δ : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hm : 0 ≤ m) (hx : 1 ≤ x)
    (hδ : δ ≤ 1 / 2) (hmx : m ≤ x ^ δ) :
    D * ((B + m) / x) ^ 2 ≤ (D * (B + 1) ^ 2) * x ^ (-1 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hroot : 1 ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hx0.le]; norm_num; exact hx
  have hmx' : m ≤ Real.sqrt x :=
    hmx.trans (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx hδ)
  have hnum : B + m ≤ (B + 1) * Real.sqrt x := by
    nlinarith [mul_nonneg hB (sub_nonneg.mpr hroot)]
  calc
    _ ≤ D * (((B + 1) * Real.sqrt x) / x) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right hnum hx0.le) 2) hD
    _ = _ := by
      rw [div_pow, mul_pow, Real.sq_sqrt hx0.le, Real.rpow_neg_one]
      field_simp

private theorem windowError_interpolated_rate {s x A B : ℝ} (hs : 0 < s) (hx : 1 ≤ x)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (a : (ℤ × ℤ) × Bool → ℝ)
    (h3 : Summable fun i => modeWeight 3 i.1 ^ 2 * a i ^ 2)
    (h0 : Summable fun i => modeWeight 0 i.1 ^ 2 * a i ^ 2)
    (h3bd : (∑' i, modeWeight 3 i.1 ^ 2 * a i ^ 2) ≤ A * x ^ (-1 : ℝ))
    (h0bd : (∑' i, modeWeight 0 i.1 ^ 2 * a i ^ 2) ≤ B * x ^ (min s 3 / 6)) :
    (∑' i, modeWeight s i.1 ^ 2 * a i ^ 2) ≤
      (if s < 3 then A ^ (s / 3) * B ^ ((3 - s) / 3) else A) * x ^ (-(min s 3 / 6)) := by
  have hx0 : 0 < x := by linarith
  split_ifs with hs3
  · have hmin : min s 3 = s := min_eq_left hs3.le
    rw [hmin] at h0bd ⊢
    have hα : 0 ≤ s / 3 := by positivity
    have hβ : 0 ≤ (3 - s) / 3 := by positivity
    have hi := (modeWeight_sq_tsum_interpolate hs hs3 a h3 h0).2
    simp only [sub_zero] at hi
    have hu := Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) h3bd hα
    have hv := Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) h0bd hβ
    refine hi.trans ((mul_le_mul hu hv (by positivity) (by positivity)).trans ?_)
    rw [Real.mul_rpow hA (by positivity), Real.mul_rpow hB (by positivity),
      ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
    calc
        _ = (A ^ (s / 3) * B ^ ((3 - s) / 3)) *
            x ^ ((-1 : ℝ) * (s / 3) + (s / 6) * ((3 - s) / 3)) := by
          rw [Real.rpow_add hx0]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hx (by nlinarith [sq_nonneg s])
  · have hs3' : 3 ≤ s := le_of_not_gt hs3
    refine (windowError_weight_mono hs3' a h3).2.trans (h3bd.trans ?_)
    rw [min_eq_right hs3']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) hA

private theorem palm_window_tendsto_of_bounds
    (L : StationaryErgodicLozengeLaw) (hvar : HmsosDiagonalHeightSecondMoment L)
    (K : Set DiagonalPoint) (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (X : ℕ+ → PlaneHoneycombMatching → ℝ) (hX : ∀ k, Measurable (X k))
    (hX₀ : ∀ k M, 0 ≤ X k M)
    (hbound : ∃ A : ℝ, ∀ (k : ℕ+) (M : PlaneHoneycombMatching) (C : ℝ), 0 ≤ C →
      M ∈ physicalPalmSection →
      coordinateChangeSharedLocalizationEvent L M K (k : ℝ) (C * (k : ℝ)) →
      coordinateChangeLocalizedHeightEnergy L (C * (k : ℝ)) M / (k : ℝ) ^ 2 ≤ (k : ℝ) ^ δ →
      X k M ≤ A * (k : ℝ) ^ (-δ)) :
    TendstoInMeasure (hmsosTransferPalmMeasure L) X atTop (fun _ => 0) := by
  obtain ⟨A, hA⟩ := hbound
  let μ := hmsosTransferPalmMeasure L
  let ν := L.measure.restrict physicalPalmSection
  let ρ := lozengeOrientationDensity L 2
  let : IsProbabilityMeasure L.measure := L.probability
  let : IsProbabilityMeasure μ := hmsosTransferPalmMeasure_isProbabilityMeasure L
  have hρ : 0 < ρ := L.density_positive 2
  have hmass : (L.measure physicalPalmSection).toReal = ρ :=
    physicalPalmSection_measure_eq_orientationDensity L boundedBirkhoffInput_holds
  have hnormal (U : Set PlaneHoneycombMatching) : μ.real U = ν.real U / ρ := by
    change (hmsosTransferPalmMeasure L).real U = _
    rw [hmsosTransferPalmMeasure_eq_section L, measureReal_def, Measure.smul_apply,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, hmass, div_eq_inv_mul]
    rfl
  have hνroot : ν = L.measure.restrict coordinateChangePalmRootEvent :=
    Measure.restrict_congr_set (physicalPalmSection_eq_rootEvent_ae L boundedBirkhoffInput_holds)
  have hkTop : Tendsto (fun k : ℕ+ => (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  obtain ⟨C, hC, hloc⟩ := coordinateChangeSharedLocalizationEvent_restrictedMeasure_tendsto_mass L K hK
  let S : ℕ+ → Set PlaneHoneycombMatching := fun k =>
    {M | coordinateChangeSharedLocalizationEvent L M K (k : ℝ) (C * (k : ℝ))} ∩ physicalPalmSection
  have hS : Tendsto (fun k => μ.real (S k)) atTop (𝓝 1) := by
    have hlim := (ENNReal.tendsto_toReal (measure_ne_top ν Set.univ)).comp (hloc.comp hkTop)
    have htotal : (ν Set.univ).toReal = ρ := by
      dsimp [ν]
      rw [Measure.restrict_apply_univ, hmass]
    have hdiv := hlim.div_const ρ
    rw [htotal, div_self hρ.ne'] at hdiv
    apply hdiv.congr'
    filter_upwards with k
    rw [hnormal]
    have hEq : ν (S k) =
        ν {M | coordinateChangeSharedLocalizationEvent L M K (k : ℝ) (C * (k : ℝ))} := by
      apply measure_congr
      filter_upwards [ae_restrict_mem (μ := L.measure) physicalPalmSection_measurable] with M hM
      simp [S, hM]
    change (ν _).toReal / ρ = (ν (S k)).toReal / ρ
    rw [hEq]
  let E (k : ℕ+) (M : PlaneHoneycombMatching) := coordinateChangeLocalizedHeightEnergy L (C * (k : ℝ)) M
  let T : ℕ+ → Set PlaneHoneycombMatching := fun k => {M | (k : ℝ) ^ δ ≤ E k M / (k : ℝ) ^ 2}
  have hTmeas (k : ℕ+) : MeasurableSet (T k) := by
    have he : Measurable (E k) := by
      exact (((coordinateChangeCenteredHeight_jointMeasurable L).comp measurable_swap).pow_const
        2).stronglyMeasurable.integral_prod_right'.measurable
    exact measurableSet_le measurable_const (he.div_const _)
  obtain ⟨C', hC', htail⟩ := coordinateChangeLocalizedHeightEnergy_palm_log_tail L hvar
  have hT : Tendsto (fun k => μ.real (T k)) atTop (𝓝 0) := by
    have hlog := ((log_affine_div_rpow_tendsto_zero hC hδ).comp hkTop).const_mul (4 * C' * C ^ 2)
    rw [mul_zero] at hlog
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hlog
    filter_upwards with k
    have hk : 0 < (k : ℝ) := by exact_mod_cast k.pos
    have hpow : 0 < (k : ℝ) ^ δ := Real.rpow_pos_of_pos hk _
    have hset : T k = {M | (k : ℝ) ^ δ * (k : ℝ) ^ 2 ≤ E k M} := by
      ext M
      exact le_div_iff₀ (sq_pos_of_pos hk)
    rw [hnormal, hνroot, hset]
    refine (htail _ _ (by positivity) (by positivity)).trans_eq ?_
    dsimp [Function.comp_def]
    rw [show 2 + 2 * (C * (k : ℝ)) = 2 + 2 * C * (k : ℝ) by ring]
    field_simp [hk.ne', hpow.ne']
  have hrate := ((tendsto_rpow_neg_atTop hδ).comp hkTop).const_mul A
  rw [mul_zero] at hrate
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  let F : ℕ+ → Set PlaneHoneycombMatching := fun k => {M | ε ≤ ‖X k M - 0‖}
  have hF (k : ℕ+) : MeasurableSet (F k) :=
    measurableSet_le measurable_const ((hX k).sub measurable_const).norm
  have hlim : Tendsto (fun k => 1 - μ.real (S k) + μ.real (T k)) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds : Tendsto (fun _ : ℕ+ => (1 : ℝ)) atTop
      (𝓝 1)).sub hS).add hT)
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hlim
  filter_upwards [hrate.eventually_lt_const hε] with k hk
  have hdisj : Disjoint (S k) (F k \ T k) := by
    refine Set.disjoint_left.mpr ?_
    intro M hMS hMF
    have hm : E k M / (k : ℝ) ^ 2 ≤ (k : ℝ) ^ δ := (lt_of_not_ge hMF.2).le
    have hb := hA k M C hC hMS.2 hMS.1 hm
    have he : ε ≤ X k M := by
      have hmem : ε ≤ ‖X k M - 0‖ := hMF.1
      simpa only [sub_zero, Real.norm_of_nonneg (hX₀ k M)] using hmem
    exact (not_lt_of_ge (he.trans hb)) hk
  have hu := measureReal_union (μ := μ) hdisj ((hF k).diff (hTmeas k))
  have hwhole : μ.real (S k ∪ (F k \ T k)) ≤ 1 := by
    exact (measureReal_mono (μ := μ) (Set.subset_univ (S k ∪ (F k \ T k)))).trans_eq (by simp)
  have hadd := measureReal_inter_add_sdiff (μ := μ) (s := F k) (hTmeas k)
  have hi : μ.real (F k ∩ T k) ≤ μ.real (T k) :=
    measureReal_mono Set.inter_subset_right (by finiteness)
  linarith

/-- The pinned physical coordinate error vanishes in probability in every negative-order window
on the normalized Palm section. -/
theorem coordinateChangeWindowErrorVanishesInProbability
    (L : StationaryErgodicLozengeLaw) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    CoordinateChangeWindowErrorVanishesInProbability L ψ χ := by
  intro hvar hψ hψc hψone hχ s hs j μ integrand term
  let a (k : ℕ+) (M : PlaneHoneycombMatching) (i : (ℤ × ℤ) × Bool) := ∫ x, integrand k M i x
  let X (k : ℕ+) (M : PlaneHoneycombMatching) := ∑' i, term k M i
  have hX (k : ℕ+) : Measurable (X k) := by
    apply Measurable.tsum
    intro i
    have hp : Continuous (pinnedMode 0 ψ χ j i) := by
      unfold pinnedMode
      exact continuous_const.mul ((continuous_windowMode hχ j i).sub
        (continuous_const.mul hψ.continuous))
    have hf : Measurable (fun p : PlaneHoneycombMatching × ErrorPlane =>
        integrand k p.1 i p.2) :=
      (coordinateChangeErrorDensity_jointMeasurable L k).mul (hp.measurable.comp measurable_snd)
    have ha : Measurable (fun M => a k M i) :=
      hf.stronglyMeasurable.integral_prod_right'.measurable
    exact measurable_const.mul (ha.pow_const 2)
  have hcoeff (k : ℕ+) (M : PlaneHoneycombMatching) :=
    windowError_coefficients L M k hψ.continuous hψc hχ j
  have hzero (k : ℕ+) (M : PlaneHoneycombMatching) :
      Summable (fun i => modeWeight 0 i.1 ^ 2 * a k M i ^ 2) := by
    simpa [modeWeight, a] using (hcoeff k M).2.1
  refine ⟨fun k => ⟨Eventually.of_forall fun M => ⟨(hcoeff k M).1,
    (windowError_weight_mono hs.le (a k M) (hzero k M)).1⟩, (hX k).aemeasurable⟩, ?_⟩
  let e := coordinateChangeEuclideanProductMeasurableEquiv
  let K := e '' (tsupport (χ j) ∪ tsupport ψ)
  have hcχ := hasCompactSupport_cutoff hχ j
  have he : (e : ErrorPlane → DiagonalPoint) = hmsosPhysicalProductCoordinateEquiv := rfl
  have hK : IsCompact K := (hcχ.union hψc).image (he ▸ hmsosPhysicalProductCoordinateEquiv.continuous)
  -- The logarithmic energy tail makes the polynomial threshold exceed the energy with high probability.
  let δ := min s 3 / 6
  have hδ : 0 < δ := div_pos (lt_min hs (by norm_num)) (by norm_num)
  have hδ' : δ ≤ 1 / 2 := by dsimp [δ]; linarith [min_le_right s (3 : ℝ)]
  apply palm_window_tendsto_of_bounds L hvar K hK hδ X hX
    (fun k M => tsum_nonneg fun i => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  let χp := χ j ∘ hmsosPhysicalProductCoordinateEquiv.symm
  let ψp := ψ ∘ hmsosPhysicalProductCoordinateEquiv.symm
  have hsupport (F : ErrorPlane → ℝ) :
      tsupport (F ∘ hmsosPhysicalProductCoordinateEquiv.symm) = e '' tsupport F := by
    change tsupport (F ∘ hmsosPhysicalProductCoordinateEquiv.symm.toHomeomorph) = _
    rw [tsupport_comp_eq_preimage F hmsosPhysicalProductCoordinateEquiv.symm.toHomeomorph, he]
    exact (hmsosPhysicalProductCoordinateEquiv.image_eq_preimage_symm _).symm
  have hχp : HasCompactSupport χp := by
    change IsCompact (tsupport (χ j ∘ hmsosPhysicalProductCoordinateEquiv.symm))
    rw [hsupport, he]
    exact hcχ.image hmsosPhysicalProductCoordinateEquiv.continuous
  have hψp : HasCompactSupport ψp := by
    change IsCompact (tsupport (ψ ∘ hmsosPhysicalProductCoordinateEquiv.symm))
    rw [hsupport, he]
    exact hψc.image hmsosPhysicalProductCoordinateEquiv.continuous
  have hψint : (∫ v, ψp v) = 1 := by
    rw [← coordinateChangeEuclideanProduct_measurePreserving.integral_comp' ψp]
    have hcomp (x : ErrorPlane) : ψp (e x) = ψ x := by
      change ψ (hmsosPhysicalProductCoordinateEquiv.symm (hmsosPhysicalProductCoordinateEquiv x)) = ψ x
      rw [hmsosPhysicalProductCoordinateEquiv.symm_apply_apply]
    change (∫ x, ψp (e x)) = 1
    simp_rw [hcomp]
    exact hψone
  obtain ⟨B, J, hB, hJ, h3⟩ := coordinateChangeWindowErrorH3Bound L ψ χ hψ hψc hψone hχ j
  obtain ⟨D, hD, hL2⟩ := coordinateChangePinnedLocalizedErrorL2Bound L χp ψp
    ((hχ j).1.comp hmsosPhysicalProductCoordinateEquiv.symm.contDiff) hχp
    (hψ.comp hmsosPhysicalProductCoordinateEquiv.symm.contDiff) hψp hψint
  let A := J * (B + 1) ^ 2
  let P := period j ^ 2 * D * 2
  refine ⟨if s < 3 then A ^ (s / 3) * P ^ ((3 - s) / 3) else A, ?_⟩
  intro k M C hC hM hLoc hm
  have hk : 1 ≤ (k : ℝ) := by exact_mod_cast k.pos
  let m := coordinateChangeLocalizedHeightEnergy L (C * (k : ℝ)) M / (k : ℝ) ^ 2
  have hm₀ : 0 ≤ m := div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  let r : ℝ := (k : ℝ) ^ δ
  have hr : 1 ≤ r := Real.one_le_rpow hk hδ.le
  have hLoc' : coordinateChangeSharedLocalizationEvent L M (tsupport χp ∪ tsupport ψp)
      (k : ℝ) (C * (k : ℝ)) := by
    change coordinateChangeSharedLocalizationEvent L M
      (tsupport (χ j ∘ hmsosPhysicalProductCoordinateEquiv.symm) ∪
        tsupport (ψ ∘ hmsosPhysicalProductCoordinateEquiv.symm)) _ _
    rw [hsupport, hsupport, ← Set.image_union]
    exact hLoc
  obtain ⟨_, hsum3, hbd3⟩ := h3 M k C hC hM hLoc
  obtain ⟨_, hL2bd⟩ := hL2 M k C hC hM hLoc'
  let f := coordinateChangePinnedLocalizedError L M k χp ψp
  have hpair : (∫ w, coordinateChangeErrorDensity L M k w * ψp w) =
      ∫ x, coordinateChangeErrorDensity L M k (e x) * ψ x := by
    rw [← coordinateChangeEuclideanProduct_measurePreserving.integral_comp'
      (fun w => coordinateChangeErrorDensity L M k w * ψp w)]
    congr 1
    funext x
    change _ * ψ (hmsosPhysicalProductCoordinateEquiv.symm (hmsosPhysicalProductCoordinateEquiv x)) = _
    rw [hmsosPhysicalProductCoordinateEquiv.symm_apply_apply]
  have hfn (x : ErrorPlane) : f (e x) = χ j x *
      (coordinateChangeErrorDensity L M k (e x) -
        ∫ y, coordinateChangeErrorDensity L M k (e y) * ψ y) := by
    change χ j (hmsosPhysicalProductCoordinateEquiv.symm (hmsosPhysicalProductCoordinateEquiv x)) * _ = _
    rw [hmsosPhysicalProductCoordinateEquiv.symm_apply_apply, ← hpair]
  have h0 : (∑' i, modeWeight 0 i.1 ^ 2 * a k M i ^ 2) ≤ P * r := by
    simp only [modeWeight, neg_zero, zero_div, Real.rpow_zero, one_pow, one_mul]
    refine (hcoeff k M).2.2.trans ?_
    change period j ^ 2 * (∫ x, (χ j x *
      (coordinateChangeErrorDensity L M k (e x) -
        ∫ y, coordinateChangeErrorDensity L M k (e y) * ψ y)) ^ 2) ≤ _
    simp_rw [← hfn]
    have hi := coordinateChangeEuclideanProduct_measurePreserving.integral_comp' (fun v => f v ^ 2)
    change (∫ x, f (e x) ^ 2) = ∫ v, f v ^ 2 at hi
    rw [hi]
    calc
      _ ≤ period j ^ 2 * (D * (1 + m)) := mul_le_mul_of_nonneg_left hL2bd (sq_nonneg _)
      _ ≤ P * r := by
        dsimp [P]
        have hmr : 1 + m ≤ 2 * r := by linarith [show m ≤ r from hm]
        calc
          _ ≤ period j ^ 2 * (D * (2 * r)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmr hD) (sq_nonneg _)
          _ = _ := by ring
  have h3' : (∑' i, modeWeight 3 i.1 ^ 2 * a k M i ^ 2) ≤ A * (k : ℝ) ^ (-1 : ℝ) :=
    hbd3.trans (windowError_endpoint_three_rate hB hJ hm₀ hk hδ' hm)
  exact windowError_interpolated_rate hs hk (mul_nonneg hJ (sq_nonneg _))
    (by dsimp [P]; positivity) (a k M) hsum3 (hzero k M) h3' h0

end TiltedIsing.Impl.Transfer
