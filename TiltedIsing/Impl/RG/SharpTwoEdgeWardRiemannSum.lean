-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardGaussian
public import TiltedIsing.Impl.RG.ReferenceTwoEdgeNormalization
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # The infinite-volume limit of the Ward Fourier series: lattice Riemann sums

Outer limit `L → ∞` for the mixed density term (§5.7.2 [`sec:height-covariance`]). After the
fixed-volume UV limit, the transfer at the periodic momentum `p_k = 2πk/L` is the explicit
Ward symbol `Φ(p_k)`, `Φ(p) = -(d τ(p))/(1 - τ(p)²)`, `τ(p) = -d a v̂₀(p)`, with the Gaussian
`v̂₀(p) = e^{-|p|²/4}` (`SharpTwoEdgeWardGaussian`). The position-space Fourier series
`L⁻² Σ_k Φ(p_k) e^{i p_k·x}` is a lattice Riemann sum of mesh `2π/L`; it converges to
`(2π)⁻² ∫ Φ(p) e^{ip·x} dp`.

* `latticeRiemannSum_tendsto`: for continuous `G` with a Gaussian bound,
 `h² Σ_{k∈ℤ²} G(hk) → ∫ G` as `h → 0⁺` (step approximants, dominated convergence);
* `gmt20WardFourierSeries_tendsto`: the Ward Fourier series converges as `L → ∞`, also when
 the zero-transfer term is replaced by any bounded family (it carries the factor `L⁻²`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- The half-open lattice cell of `k ∈ ℤ²` at mesh `h`. -/
def latticeCell (h : ℝ) (k : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Ico (h * k.1) (h * k.1 + h) ×ˢ Ico (h * k.2) (h * k.2 + h)

/-- The lattice step approximant of `G` at mesh `h` (value at the lower-left corner). -/
noncomputable def latticeStep (G : ℝ × ℝ → ℂ) (h : ℝ) (p : ℝ × ℝ) : ℂ :=
  G (h * ⌊p.1 / h⌋, h * ⌊p.2 / h⌋)

private theorem floor_div_eq_iff {h : ℝ} (hh : 0 < h) (a : ℝ) (z : ℤ) :
    ⌊a / h⌋ = z ↔ a ∈ Ico (h * z) (h * z + h) := by
  rw [Int.floor_eq_iff, mem_Ico, le_div_iff₀ hh, div_lt_iff₀ hh]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

private theorem mem_latticeCell_iff {h : ℝ} (hh : 0 < h) (k : ℤ × ℤ) (p : ℝ × ℝ) :
    p ∈ latticeCell h k ↔ (⌊p.1 / h⌋, ⌊p.2 / h⌋) = k := by
  rw [latticeCell, mem_prod, ← floor_div_eq_iff hh, ← floor_div_eq_iff hh, Prod.ext_iff]

private theorem latticeCell_measurableSet (h : ℝ) (k : ℤ × ℤ) :
    MeasurableSet (latticeCell h k) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem latticeCell_volume {h : ℝ} (hh : 0 < h) (k : ℤ × ℤ) :
    volume.real (latticeCell h k) = h ^ 2 := by
  rw [Measure.real, latticeCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    Real.volume_Ico, add_sub_cancel_left, add_sub_cancel_left, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hh.le, sq]

/-- The step approximant is the sum of the cell indicators. -/
private theorem latticeStep_eq_tsum (G : ℝ × ℝ → ℂ) {h : ℝ} (hh : 0 < h) (p : ℝ × ℝ) :
    latticeStep G h p =
      ∑' k : ℤ × ℤ, (latticeCell h k).indicator (fun _ => G (h * k.1, h * k.2)) p := by
  rw [tsum_eq_single (⌊p.1 / h⌋, ⌊p.2 / h⌋)]
  · rw [indicator_of_mem ((mem_latticeCell_iff hh _ p).mpr rfl)]
    rfl
  · intro k hk
    exact indicator_of_notMem (fun hp => hk ((mem_latticeCell_iff hh k p).mp hp).symm) _

/-- Gaussian lattice sums are summable. -/
theorem summable_lattice_gaussian {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℤ × ℤ => Real.exp (-a * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) := by
  have h1 := summable_int_exp_neg_mul_sq ha
  refine (h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)).congr fun k => ?_
  rw [← Real.exp_add]
  ring_nf

/-- The integral of the step approximant is the lattice Riemann sum. -/
theorem integral_latticeStep (G : ℝ × ℝ → ℂ) (C c : ℝ) (hc : 0 < c)
    (hbound : ∀ p, ‖G p‖ ≤ C * Real.exp (-c * (p.1 ^ 2 + p.2 ^ 2))) {h : ℝ} (hh : 0 < h) :
    ∫ p, latticeStep G h p = (h : ℂ) ^ 2 * ∑' k : ℤ × ℤ, G (h * k.1, h * k.2) := by
  let F (k : ℤ × ℤ) : ℝ × ℝ → ℂ := (latticeCell h k).indicator (fun _ => G (h * k.1, h * k.2))
  have hF (k : ℤ × ℤ) : Integrable (F k) volume := by
    refine (integrable_indicator_iff (latticeCell_measurableSet h k)).mpr ?_
    refine integrableOn_const ?_
    rw [latticeCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hint (k : ℤ × ℤ) : ∫ p, ‖F k p‖ = h ^ 2 * ‖G (h * k.1, h * k.2)‖ := by
    have : (fun p => ‖F k p‖) =
        (latticeCell h k).indicator (fun _ => ‖G (h * k.1, h * k.2)‖) := by
      funext p
      simp only [F, norm_indicator_eq_indicator_norm]
    rw [this, integral_indicator_const _ (latticeCell_measurableSet h k), latticeCell_volume hh,
      smul_eq_mul]
  have hG : Summable fun k : ℤ × ℤ => ‖G (h * k.1, h * k.2)‖ := by
    have hs := (summable_lattice_gaussian (a := c * h ^ 2) (by positivity)).mul_left C
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hs
    refine (hbound _).trans (le_of_eq ?_)
    congr 1
    ring_nf
  have hsum : Summable fun k => ∫ p, ‖F k p‖ := by
    simp_rw [hint]
    exact hG.mul_left _
  have hpt : (fun p => latticeStep G h p) = fun p => ∑' k, F k p :=
    funext (latticeStep_eq_tsum G hh)
  rw [hpt, ← integral_tsum_of_summable_integral_norm hF hsum, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  simp only [F]
  rw [integral_indicator_const _ (latticeCell_measurableSet h k), latticeCell_volume hh,
    Complex.real_smul]
  push_cast
  ring

/-- **Lattice Riemann sums of a Gaussian-dominated continuous function.** -/
theorem latticeRiemannSum_tendsto (G : ℝ × ℝ → ℂ) (hG : Continuous G) (C c : ℝ) (hc : 0 < c)
    (hbound : ∀ p, ‖G p‖ ≤ C * Real.exp (-c * (p.1 ^ 2 + p.2 ^ 2))) :
    Tendsto (fun h : ℝ => (h : ℂ) ^ 2 * ∑' k : ℤ × ℤ, G (h * k.1, h * k.2))
      (𝓝[>] 0) (𝓝 (∫ p, G p)) := by
  -- corner bounds
  have hcorner {h : ℝ} (hh : 0 < h) (a : ℝ) : a - h < h * ⌊a / h⌋ ∧ h * ⌊a / h⌋ ≤ a := by
    have h1 := Int.floor_le (a / h)
    have h2 := Int.lt_floor_add_one (a / h)
    constructor
    · have := mul_lt_mul_of_pos_left h2 hh
      rw [mul_div_cancel₀ _ hh.ne'] at this
      linarith
    · have := mul_le_mul_of_nonneg_left h1 hh.le
      rwa [mul_div_cancel₀ _ hh.ne'] at this
  have hsq {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (a : ℝ) :
      -c * (h * ⌊a / h⌋) ^ 2 ≤ -(c / 2) * a ^ 2 + c := by
    obtain ⟨h1, h2⟩ := hcorner hh a
    set b := h * (⌊a / h⌋ : ℝ)
    have he0 : 0 ≤ a - b := by linarith
    have he1 : a - b ≤ 1 := by linarith
    have : a ^ 2 ≤ 2 * b ^ 2 + 2 := by
      nlinarith [sq_nonneg (b - (a - b)), mul_nonneg he0 (sub_nonneg.mpr he1)]
    nlinarith
  let bound : ℝ × ℝ → ℝ := fun p =>
    (C * Real.exp (2 * c)) * (Real.exp (-(c / 2) * p.1 ^ 2) * Real.exp (-(c / 2) * p.2 ^ 2))
  have hbi : Integrable bound volume := by
    have h1 := integrable_exp_neg_mul_sq (b := c / 2) (by positivity)
    exact ((h1.mul_prod h1).const_mul _ : _)
  have hmeas (h : ℝ) : AEStronglyMeasurable (latticeStep G h) volume := by
    refine (hG.measurable.comp ?_).aestronglyMeasurable
    refine Measurable.prodMk ?_ ?_
    · exact measurable_const.mul ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        ((measurable_fst.div_const h).floor))
    · exact measurable_const.mul ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        ((measurable_snd.div_const h).floor))
  have hdom : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂volume, ‖latticeStep G h p‖ ≤ bound p := by
    have hI : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
    filter_upwards [hI] with h hh
    refine Eventually.of_forall fun p => (hbound _).trans ?_
    simp only [bound]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ?_
    · rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have := hsq hh.1 hh.2.le p.1
      have := hsq hh.1 hh.2.le p.2
      linarith
    · have : 0 ≤ C := (norm_nonneg _).trans ((hbound 0).trans_eq (by simp))
      exact this
  have hlim : ∀ᵐ p ∂volume, Tendsto (fun h => latticeStep G h p) (𝓝[>] 0) (𝓝 (G p)) := by
    refine Eventually.of_forall fun p => ?_
    have hc1 (a : ℝ) : Tendsto (fun h : ℝ => h * ⌊a / h⌋) (𝓝[>] 0) (𝓝 a) := by
      have hlow : Tendsto (fun h : ℝ => a - h) (𝓝[>] 0) (𝓝 a) := by
        have : Tendsto (fun h : ℝ => a - h) (𝓝 0) (𝓝 (a - 0)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact (hcorner hh a).1.le
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact (hcorner hh a).2
    exact (hG.tendsto p).comp ((hc1 p.1).prodMk_nhds (hc1 p.2))
  have hmain := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hmeas) hdom hbi hlim
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact integral_latticeStep G C c hc hbound hh

/-- The infinite-volume Ward symbol for the Gaussian potential: `-(d τ)/(1 - τ²)` with
`τ(p) = -d a e^{-|p|²/4}` (`a = g Z²`, `d = 1/(4π Z² Δ)`). -/
noncomputable def gmt20WardSymbol (d a : ℂ) (p : ℝ × ℝ) : ℂ :=
  -(d * -(d * (a * ((Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℝ) : ℂ)))) /
    (1 - (-(d * (a * ((Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℝ) : ℂ)))) ^ 2)

/-- At a periodic momentum, the fixed-volume Ward limit of
`referenceMixedDensityCutoffTransfer_tendsto_ward` is the Ward symbol (Gaussian record). -/
theorem gmt20WardSymbol_eq_of_gaussian (P : GMT20WardTorusParameters)
    (hP : P.adaptedPotential = gmt20GaussianPotential) (L : ℝ) (k : ℤ × ℤ) :
    let σ : ℂ := ((P.wavefunction.val ^ 2 * P.discriminant.val : ℝ) : ℂ)⁻¹
    let v : ℂ := ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ) *
      P.adaptedPotentialFourier ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ)))
    let d := σ / ((4 * Real.pi : ℝ) : ℂ)
    let τv := -(d * v); -(d * τv) / (1 - τv ^ 2) = gmt20WardSymbol d ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ)
      ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))) := by
  intro σ v d τv
  simp only [τv, v, gmt20WardSymbol, P.adaptedPotentialFourier_of_gaussian hP]

private theorem gmt20WardSymbol_aux (d a : ℂ) (p : ℝ × ℝ) :
    ‖(-(d * (a * ((Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℝ) : ℂ)))) ^ 2‖ ≤ ‖d * a‖ ^ 2 := by
  have he : 0 < Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) := Real.exp_pos _
  have he1 : Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
    linarith
  rw [norm_pow, norm_neg, ← mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos he]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) he1) 2

theorem gmt20WardSymbol_denominator_ne_zero (d a : ℂ) (hda : ‖d * a‖ < 1) (p : ℝ × ℝ) :
    (1 - (-(d * (a * ((Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℝ) : ℂ)))) ^ 2) ≠ 0 := by
  intro h
  have h1 := gmt20WardSymbol_aux d a p
  rw [← sub_eq_zero.mp h, norm_one] at h1
  nlinarith [norm_nonneg (d * a)]

theorem gmt20WardSymbol_continuous (d a : ℂ) (hda : ‖d * a‖ < 1) :
    Continuous (gmt20WardSymbol d a) := by
  unfold gmt20WardSymbol
  refine Continuous.div (by fun_prop) (by fun_prop) fun p => ?_
  exact gmt20WardSymbol_denominator_ne_zero d a hda p

theorem gmt20WardSymbol_norm_le (d a : ℂ) (hda : ‖d * a‖ < 1) (p : ℝ × ℝ) :
    ‖gmt20WardSymbol d a p‖ ≤ ‖d‖ * ‖d * a‖ / (1 - ‖d * a‖ ^ 2) *
      Real.exp (-(1 / 4) * (p.1 ^ 2 + p.2 ^ 2)) := by
  have hden : 0 < 1 - ‖d * a‖ ^ 2 := by nlinarith [norm_nonneg (d * a)]
  set e := Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4)
  have he : 0 < e := Real.exp_pos _
  have hee : Real.exp (-(1 / 4) * (p.1 ^ 2 + p.2 ^ 2)) = e := by
    simp only [e]
    congr 1
    ring
  rw [hee]
  have hlow : 1 - ‖d * a‖ ^ 2 ≤ ‖1 - (-(d * (a * (e : ℂ)))) ^ 2‖ := by
    have h1 := gmt20WardSymbol_aux d a p
    have h2 := norm_sub_norm_le (1 : ℂ) ((-(d * (a * (e : ℂ)))) ^ 2)
    rw [norm_one] at h2
    linarith
  unfold gmt20WardSymbol
  rw [norm_div, div_le_iff₀ (hden.trans_le hlow)]
  have hnum : ‖-(d * -(d * (a * (e : ℂ))))‖ = ‖d‖ * ‖d * a‖ * e := by
    rw [norm_neg, norm_mul, norm_neg, ← mul_assoc, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos he, mul_assoc]
  rw [hnum]
  calc ‖d‖ * ‖d * a‖ * e = ‖d‖ * ‖d * a‖ / (1 - ‖d * a‖ ^ 2) * e * (1 - ‖d * a‖ ^ 2) := by
        field_simp
    _ ≤ ‖d‖ * ‖d * a‖ / (1 - ‖d * a‖ ^ 2) * e * ‖1 - (-(d * (a * (e : ℂ)))) ^ 2‖ :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

/-- **The `L → ∞` limit of the Ward Fourier series.** For `‖d a‖ < 1`, at every position `x`,
`L⁻² (Σ_k Φ(p_k) e^{i p_k·x} + Z_L) → (4π²)⁻¹ ∫ Φ(p) e^{ip·x} dp` for every bounded
correction `Z_L` (e.g. the zero-transfer term). -/
theorem gmt20WardFourierSeries_tendsto (d a : ℂ) (hda : ‖d * a‖ < 1) (x : ℝ × ℝ)
    (Z : ℝ → ℂ) (B : ℝ) (hZ : ∀ L, ‖Z L‖ ≤ B) :
    Tendsto (fun L : ℝ => ((L : ℂ) ^ 2)⁻¹ *
        ((∑' k : ℤ × ℤ, gmt20WardSymbol d a ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))) *
          Complex.exp (Complex.I *
            (momentumPairing ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))) x : ℂ))) + Z L))
      atTop (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ * ∫ p, gmt20WardSymbol d a p *
        Complex.exp (Complex.I * (momentumPairing p x : ℂ)))) := by
  let G : ℝ × ℝ → ℂ := fun p =>
    gmt20WardSymbol d a p * Complex.exp (Complex.I * (momentumPairing p x : ℂ))
  have hGc : Continuous G := by
    refine (gmt20WardSymbol_continuous d a hda).mul ?_
    unfold momentumPairing
    fun_prop
  have hGb (p : ℝ × ℝ) : ‖G p‖ ≤ ‖d‖ * ‖d * a‖ / (1 - ‖d * a‖ ^ 2) *
      Real.exp (-(1 / 4) * (p.1 ^ 2 + p.2 ^ 2)) := by
    have h1 : ‖Complex.exp (Complex.I * (momentumPairing p x : ℂ))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I _
    calc ‖G p‖ = ‖gmt20WardSymbol d a p‖ := by
          simp only [G]
          rw [norm_mul, h1, mul_one]
      _ ≤ _ := gmt20WardSymbol_norm_le d a hda p
  have hR := latticeRiemannSum_tendsto G hGc _ (1 / 4) (by norm_num) hGb
  have hmap : Tendsto (fun L : ℝ => 2 * Real.pi / L) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact tendsto_const_nhds.div_atTop tendsto_id
    · filter_upwards [eventually_gt_atTop 0] with L hL
      exact div_pos (by positivity) hL
  have hS := (hR.comp hmap).const_mul (((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹
  have hZ0 : Tendsto (fun L : ℝ => ((L : ℂ) ^ 2)⁻¹ * Z L) atTop (𝓝 0) := by
    have hinv : Tendsto (fun L : ℝ => B * (L ^ 2)⁻¹) atTop (𝓝 (B * 0)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).const_mul B
    rw [mul_zero] at hinv
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hZ L) (by positivity)
  have hsum := hS.add hZ0
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  simp only [Function.comp, G, Prod.smul_mk, smul_eq_mul, mul_add]
  congr 1
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- **Conditional assembly of the iterated limit for the mixed density term.** If at
every large volume the fixed-volume UV limit of the mixed covariance at `y` is the Ward
Fourier series at the adapted position `xa` plus a bounded zero-transfer correction (all
with the factor `L⁻²`), then `ReferenceTwoEdgeCutoffLimit` holds with the continuum value
`(4π²)⁻¹ ∫ Φ(p) e^{ip·xa} dp`. -/
theorem referenceTwoEdgeCutoffLimit_mixed_of_fourierSeries (P : GMT20WardTorusParameters)
    (ω : Bool) (y xa : ℝ × ℝ) (d a : ℂ) (hda : ‖d * a‖ < 1) (Z : ℝ → ℂ) (B : ℝ)
    (hZ : ∀ L, ‖Z L‖ ≤ B)
    (hfix : ∀ᶠ L : Set.Ici (1 : ℝ) in atTop, ∃ hL : 0 < (L : ℝ),
      (∀ᶠ N in atTop, gmt20WardInsertion P L hL N 1 ≠ 0) ∧
      Tendsto (fun N => referenceTwoEdgeCovariance P L hL N false (!ω) ω y) atTop
        (𝓝 ((((L : ℝ) : ℂ) ^ 2)⁻¹ *
          ((∑' k : ℤ × ℤ, gmt20WardSymbol d a ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))) *
            Complex.exp (Complex.I *
              (momentumPairing ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))) xa : ℂ))) +
            Z L)))) :
    ReferenceTwoEdgeCutoffLimit P false (!ω) ω y
      ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ * ∫ p, gmt20WardSymbol d a p *
        Complex.exp (Complex.I * (momentumPairing p xa : ℂ))) :=
  ⟨fun L => (((L : ℝ) : ℂ) ^ 2)⁻¹ *
      ((∑' k : ℤ × ℤ, gmt20WardSymbol d a ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))) *
        Complex.exp (Complex.I *
          (momentumPairing ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))) xa : ℂ))) + Z L),
    hfix, tendsto_comp_val_Ici_atTop.mpr (gmt20WardFourierSeries_tendsto d a hda xa Z B hZ)⟩

end TiltedIsing.Impl.RG

/-!
## Statements

### `latticeRiemannSum_tendsto` (PROVED, unconditional)

- `G: ℝ² → ℂ` continuous with `‖G p‖ ≤ C e^{-c|p|²}`, `c > 0`:
 `h² Σ_{k∈ℤ²} G(hk₁, hk₂) → ∫ G` as `h → 0⁺`. Proof: the step approximant
 `G(h⌊p/h⌋)` integrates to the lattice sum (cell indicators, `integral_tsum`), converges
 pointwise, and is dominated by `C e^{2c} e^{-(c/2)|p|²}` for `h ≤ 1`.

### `gmt20WardFourierSeries_tendsto` (PROVED, unconditional)

- For `‖d a‖ < 1`, every position `x` and every bounded `Z`:
 `L⁻² (Σ_k Φ(p_k) e^{i p_k·x} + Z_L) → (4π²)⁻¹ ∫ Φ(p) e^{ip·x} dp` as `L → ∞`, where
 `Φ = gmt20WardSymbol d a`, `p_k = 2πk/L`. `gmt20WardSymbol_eq_of_gaussian` identifies
 `Φ(p_k)` with the fixed-volume limit of `referenceMixedDensityCutoffTransfer_tendsto_ward`
 (`a = gZ²`, `d = 1/(4πZ²Δ)`) for the source's Gaussian potential. `Z_L` absorbs the
 zero-transfer term (it enters with `L⁻²` and disappears if bounded).

### `referenceTwoEdgeCutoffLimit_mixed_of_fourierSeries` (helper; conditional)

- Conclusion: `ReferenceTwoEdgeCutoffLimit P false (!ω) ω y ((4π²)⁻¹ ∫ Φ(p) e^{ip·xa} dp)`.
- Named hypothesis `hfix`: for all large `L`, eventual non-vanishing of `W_{L,N}(1)` and the
 fixed-volume UV limit of the mixed covariance at `y` equals `L⁻²(Σ_k Φ(p_k)e^{ip_k·xa} + Z_L)`
 with `‖Z_L‖ ≤ B`. NOT proved: it needs the position/Fourier inversion at finite `N`
 (covariance at `y(xa)` = `L⁻² Σ_{q∈D_N} e^{-ip_q·xa} T_{L,N}(-q)`), the per-transfer UV
 limits (`…_tendsto_ward_gaussian_of_analyticDisc` at each `k ≠ 0`), and a domination of
 `T_{L,N}(k)` summable in `k` uniformly in `N` (Tannery) plus boundedness of the
 zero-transfer limit in `L`.
-/
