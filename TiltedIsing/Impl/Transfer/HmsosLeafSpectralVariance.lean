-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.TestFourier
public import TiltedIsing.Impl.Height.LogKernelFourier
public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
public import TiltedIsing.Impl.Transfer.HmsosHeightCovarianceLimitStatement
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgFourierCovariance
public import TiltedIsing.Impl.Transfer.HmsosTheoremConditional
import TiltedIsing.Impl.Height.LogKernelGaussian
import TiltedIsing.Impl.Height.LogKernelHeat
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! # The finite-test scalar spectrum of the centered pinned height
The hypothesis is the scalar identity of eq. (5.76) [`eq:height-spectral-test`], downstream
of the matrix curl algebra. It tests the very same finite cell weights
used by the frozen pairing. The conclusions in Corollary 5.57 [`cor:height-covariance-limit`] use
the same amplitude and dispersion as this scalar identity.
-/

@[expose] public section

namespace TiltedIsing.Impl.Height

open MeasureTheory Filter Topology
open TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped ContDiff BigOperators RealInnerProductSpace ComplexConjugate

noncomputable section

local notation "Plane" => HeightTestPlane
local notation "Height" => (ℤ × ℤ → ℤ)
local notation "Site" => (ℤ × ℤ)

/-- The momentum square in the Fourier normalization of eq. (5.76) [`eq:height-spectral-test`]. -/
def heightSpectralSquare : Set Plane := {p | ∀ i, |p i| ≤ Real.pi}

/-- The exact second-moment identity of eq. (5.76) [`eq:height-spectral-test`], tested on every
finite support with zero total weight. Integrability records the existence
of the displayed second moment and spectral integral. -/
def CenteredHeightScalarSpectralIdentity (μ : ProbabilityMeasure Height) (density : Plane → ℝ) :
    Prop :=
  ∀ (A : Finset Site) (w : Site → ℝ), (∑ x ∈ A, w x) = 0 →
    Integrable (fun h => (∑ x ∈ A, w x * coefficientRgCenteredHeight μ x h) ^ 2)
      (μ : Measure Height) ∧
    IntegrableOn (fun p => ‖∑ x ∈ A, (w x : ℂ) * heightTestPhase p x‖ ^ 2 * density p)
      heightSpectralSquare ∧
    (∫ h, (∑ x ∈ A, w x * coefficientRgCenteredHeight μ x h) ^ 2 ∂(μ : Measure Height)) =
      (∫ p in heightSpectralSquare,
        ‖∑ x ∈ A, (w x : ℂ) * heightTestPhase p x‖ ^ 2 * density p) /
        (2 * Real.pi) ^ 2

/-- The scalar-density hypotheses of Theorem 5.54 [`thm:height-spectral-density`] at the given height
law and the same amplitude and dispersion matrix. The asymptotic estimate
is on a punctured neighborhood within the momentum square. -/
structure CenteredHeightScalarSpectralDensity (μ : ProbabilityMeasure Height)
    (density : Plane → ℝ) (aStar : ℝ) (AD : Plane ≃ₗ[ℝ] Plane) : Prop where
  amplitude_pos : 0 < aStar
  nonneg : ∀ p ∈ heightSpectralSquare, 0 ≤ density p
  integrableAway : ∀ r : ℝ, 0 < r →
    IntegrableOn density (heightSpectralSquare \ Metric.ball 0 r)
  asymptotic : ∃ ε r C : ℝ, 0 < ε ∧ 0 < r ∧ 0 ≤ C ∧
    ∀ p ∈ heightSpectralSquare, 0 < ‖p‖ → ‖p‖ < r →
      |density p - aStar / ‖AD p‖ ^ 2| ≤ C * ‖p‖ ^ (-2 + ε)
  identity : CenteredHeightScalarSpectralIdentity μ density

private theorem heightTestPhase_chord_sq (p : Plane) (x : Site) :
    ‖heightTestPhase p x - 1‖ ^ 2 = 2 * (1 - Real.cos (heightTestAngle p x)) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [heightTestPhase, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    mul_zero, sub_zero, one_mul, zero_add, Real.exp_zero, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  nlinarith [Real.sin_sq_add_cos_sq (heightTestAngle p x)]

/-- The spectral formula for the actual site increment, obtained from
the two-site weight `δ_x - δ_0` in the proof of Corollary 5.57 [`cor:height-covariance-limit`]. -/
theorem centeredHeightIncrementVariance_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ}
    (hspectral : CenteredHeightScalarSpectralIdentity μ density) (x : Site) :
    Integrable (fun h => (coefficientRgCenteredHeight μ x h -
      coefficientRgCenteredHeight μ 0 h) ^ 2) (μ : Measure Height) ∧
    IntegrableOn (fun p => 2 * (1 - Real.cos (heightTestAngle p x)) * density p)
      heightSpectralSquare ∧
    (∫ h, (coefficientRgCenteredHeight μ x h -
      coefficientRgCenteredHeight μ 0 h) ^ 2 ∂(μ : Measure Height)) =
      (∫ p in heightSpectralSquare,
        2 * (1 - Real.cos (heightTestAngle p x)) * density p) / (2 * Real.pi) ^ 2 := by
  classical
  by_cases hx : x = 0
  · subst x
    simp [heightTestAngle]
  let w (y : Site) : ℝ := if y = x then 1 else -1
  have hsum (g : Site → ℝ) :
      ∑ y ∈ ({x, 0} : Finset Site), w y * g y = g x - g 0 := by
    rw [Finset.sum_insert (by simpa using hx), Finset.sum_singleton]
    simp [w, Ne.symm hx, sub_eq_add_neg]
  have hzero : ∑ y ∈ ({x, 0} : Finset Site), w y = 0 := by
    simpa using hsum (fun _ => 1)
  have hphase (p : Plane) :
      ∑ y ∈ ({x, 0} : Finset Site), (w y : ℂ) * heightTestPhase p y =
        heightTestPhase p x - 1 := by
    rw [Finset.sum_insert (by simpa using hx), Finset.sum_singleton]
    simp [w, Ne.symm hx, heightTestPhase, heightTestAngle, sub_eq_add_neg]
  simpa only [hsum, hphase, heightTestPhase_chord_sq] using hspectral {x, 0} w hzero

theorem heightTestCell_eq_hmsosTestCell (k : ℕ+) (x : Site) :
    heightTestCell k x = hmsosTestCell k x := by
  ext u
  simp [heightTestCell, hmsosTestCell, heightTestCoordinateCell, Set.mem_pi,
    Fin.forall_fin_two, zsmul_eq_mul, div_eq_mul_inv, Int.cast_add, Int.cast_one, and_assoc]

/-- The integral and the frozen pairing are exactly the finite sums
with the same cell-integral weights used in the lattice Fourier series. -/
theorem cellTest_weight_sums (μ : ProbabilityMeasure Height) (k : ℕ+)
    (F : Plane → ℝ) (hF : Integrable F) (hFc : HasCompactSupport F) :
    ∃ A : Finset Site, (∀ x ∉ A, heightTestWeight k F x = 0) ∧
      (∑ x ∈ A, heightTestWeight k F x) = ∫ u, F u ∧
      ∀ h, TiltedIsing.testPairing (μ : Measure Height) k F h =
        ∑ x ∈ A, heightTestWeight k F x * coefficientRgCenteredHeight μ x h := by
  obtain ⟨A, hout, hsum⟩ := hmsosTestCell_weights k F hF hFc
  have hw (x : Site) : heightTestWeight k F x = ∫ u in hmsosTestCell k x, F u := by
    simp only [heightTestWeight, heightTestCell_eq_hmsosTestCell]
  refine ⟨A, fun x hx => (hw x).trans (hout x hx), ?_, fun h => ?_⟩
  · simpa only [hw] using hsum
  change (∑' x, coefficientRgCenteredHeight μ x h *
    (∫ u in hmsosTestCell k x, F u)) = _
  rw [tsum_eq_sum (s := A)]
  · simp_rw [hw, mul_comm]
  · intro x hx
    rw [hout x hx, mul_zero]

/-- The scalar identity for the frozen cell-integral pairing and the very
same discrete Fourier transform used in the smooth-test bound.
Compact support gives finite weights even for a nonsmooth rectangle test. -/
theorem cellTestVariance_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ}
    (hspectral : CenteredHeightScalarSpectralIdentity μ density) (k : ℕ+)
    (F : Plane → ℝ) (hF : Integrable F) (hFc : HasCompactSupport F) (hF₀ : ∫ u, F u = 0) :
    Integrable (fun h => (TiltedIsing.testPairing (μ : Measure Height) k F h) ^ 2)
      (μ : Measure Height) ∧
    IntegrableOn (fun p => ‖heightTestFourier k F p‖ ^ 2 * density p) heightSpectralSquare ∧
    (∫ h, (TiltedIsing.testPairing (μ : Measure Height) k F h) ^ 2 ∂(μ : Measure Height)) =
      (∫ p in heightSpectralSquare, ‖heightTestFourier k F p‖ ^ 2 * density p) /
        (2 * Real.pi) ^ 2 := by
  obtain ⟨A, hout, hsum, hfield⟩ := cellTest_weight_sums μ k F hF hFc
  have hzero : (∑ x ∈ A, heightTestWeight k F x) = 0 := hsum.trans hF₀
  have hfourier (p : Plane) :
      heightTestFourier k F p = ∑ x ∈ A, (heightTestWeight k F x : ℂ) * heightTestPhase p x := by
    unfold heightTestFourier
    apply tsum_eq_sum
    intro x hx
    rw [hout x hx, Complex.ofReal_zero, zero_mul]
  simpa only [hfield, hfourier] using hspectral A (heightTestWeight k F) hzero

/-- Removing the leading inverse quadratic symbol on a small ball leaves
an (L^1) remainder on the momentum square. This is the error term used in
the uniform logarithmic estimate (the proof of Corollary 5.57 [`cor:height-covariance-limit`]). -/
theorem integrableOn_scalarDensity_sub_leading_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hm : Measurable density) :
    ∃ r : ℝ, 0 < r ∧ r ≤ Real.pi ∧
      IntegrableOn
        (fun p => density p - (Metric.ball (0 : Plane) r).indicator
          (fun q => aStar / ‖AD q‖ ^ 2) p)
        heightSpectralSquare := by
  obtain ⟨ε, r₀, C, hε, hr₀, _, herr⟩ := hs.asymptotic
  let r := min r₀ Real.pi
  have hr : 0 < r := lt_min hr₀ Real.pi_pos
  have hrπ : r ≤ Real.pi := min_le_right _ _
  have hball : Metric.ball (0 : Plane) r ⊆ heightSpectralSquare := by
    intro p hp i
    rw [Metric.mem_ball, dist_zero_right] at hp
    exact (Real.norm_eq_abs (p i) ▸ PiLp.norm_apply_le p i).trans (hp.le.trans hrπ)
  let D (p : Plane) := density p - (Metric.ball (0 : Plane) r).indicator
    (fun q => aStar / ‖AD q‖ ^ 2) p
  have hnorm : Continuous (fun p : Plane => ‖AD p‖) :=
    (AD.toContinuousLinearEquiv.continuous).norm
  have hmeasLead : Measurable (fun p : Plane => aStar / ‖AD p‖ ^ 2) :=
    measurable_const.div (hnorm.measurable.pow_const 2)
  have hmeas : Measurable D := hm.sub (hmeasLead.indicator Metric.isOpen_ball.measurableSet)
  have hin : IntegrableOn D (Metric.ball 0 r) := by
    refine integrableOn_ball_of_norm_le_rpow (α := 2 - ε) (C := C)
      (by simp) (by simpa using hε) ?_ hmeas.aestronglyMeasurable
    · have hne : ∀ᵐ p : Plane ∂volume.restrict (Metric.ball 0 r), p ≠ 0 := by
        exact ae_restrict_of_ae (by simp [ae_iff])
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hne] with p hp hp₀
      have hpr : ‖p‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hp
      rw [Real.norm_eq_abs, show D p = density p - aStar / ‖AD p‖ ^ 2 by
        simp [D, Set.indicator_of_mem hp], show -(2 - ε) = -2 + ε by ring]
      exact herr p (hball hp) (norm_pos_iff.mpr hp₀) (hpr.trans_le (min_le_left _ _))
  have hout : IntegrableOn D (heightSpectralSquare \ Metric.ball 0 r) := by
    apply (hs.integrableAway r hr).congr
    filter_upwards [ae_restrict_mem (by
      apply MeasurableSet.diff _ Metric.isOpen_ball.measurableSet
      have he : heightSpectralSquare = ⋂ i : Fin 2, {p : Plane | |p i| ≤ Real.pi} := by
        ext p
        simp [heightSpectralSquare]
      rw [he]
      exact (isClosed_iInter fun i : Fin 2 =>
        isClosed_le ((PiLp.continuous_apply 2 _ i).abs) continuous_const).measurableSet)]
      with p hp
    simp [D, Set.indicator_of_notMem hp.2]
  refine ⟨r, hr, hrπ, ?_⟩
  convert hin.union hout using 1
  exact (Set.union_sdiff_cancel hball).symm

/-- Site of the half-open cell containing a given spatial point. -/
def heightSpectralCellSite (k : ℕ+) (u : Plane) : Site :=
  (⌊u 0 * ((k : ℕ) : ℝ)⌋, ⌊u 1 * ((k : ℕ) : ℝ)⌋)

theorem measurable_heightSpectralCellSite (k : ℕ+) :
    Measurable (heightSpectralCellSite k) := by
  unfold heightSpectralCellSite
  fun_prop

private theorem mem_hmsosTestCell_iff_site (k : ℕ+) (x : Site) (u : Plane) :
    u ∈ hmsosTestCell k x ↔ x = heightSpectralCellSite k u := by
  have hk : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.property
  rcases x with ⟨a, b⟩
  simp only [hmsosTestCell, heightSpectralCellSite, Set.mem_ofPred_eq,
    div_le_iff₀ hk, lt_div_iff₀ hk, Prod.mk.injEq]
  rw [eq_comm (a := a), eq_comm (a := b), Int.floor_eq_iff, Int.floor_eq_iff]
  tauto

/-- Integration cell by cell against a lattice function, with no point
sampling of the test. The test factor may already include a Fourier phase. -/
theorem integral_heightSpectralCellSite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ+) (f : Plane → E) (a : Site → ℝ)
    (hint : Integrable (fun u => a (heightSpectralCellSite k u) • f u)) :
    (∫ u, a (heightSpectralCellSite k u) • f u) =
      ∑' x : Site, a x • ∫ u in heightTestCell k x, f u := by
  simp_rw [heightTestCell_eq_hmsosTestCell]
  have hm (x : Site) : MeasurableSet (hmsosTestCell k x) := by
    have he : hmsosTestCell k x = heightSpectralCellSite k ⁻¹' {x} := by
      ext u
      simpa [eq_comm] using mem_hmsosTestCell_iff_site k x u
    rw [he]
    exact (measurableSet_singleton x).preimage (measurable_heightSpectralCellSite k)
  have hcover : (⋃ x : Site, hmsosTestCell k x) = Set.univ := by
    ext u
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion, mem_hmsosTestCell_iff_site]
    exact ⟨_, rfl⟩
  have hdis : Pairwise (Function.onFun Disjoint (hmsosTestCell k)) := by
    intro x y hxy
    exact Set.disjoint_left.mpr fun u hx hy => hxy
      (((mem_hmsosTestCell_iff_site k x u).mp hx).trans
        ((mem_hmsosTestCell_iff_site k y u).mp hy).symm)
  rw [← setIntegral_univ, ← hcover, integral_iUnion hm hdis (by simpa [hcover] using hint)]
  congr 1
  funext x
  rw [← integral_smul]
  apply setIntegral_congr_fun (hm x)
  intro u hu
  change a (heightSpectralCellSite k u) • f u = a x • f u
  rw [← (mem_hmsosTestCell_iff_site k x u).mp hu]

/-- Integrating a lattice kernel against actual pairs of cell tests gives
the finite bilinear form in their cell weights. -/
theorem integral_heightSpectralCellKernel (k : ℕ+) (F G : Plane → ℝ)
    (hF : Integrable F) (hG : Integrable G) (A B : Finset Site)
    (hA : ∀ u, F u ≠ 0 → heightSpectralCellSite k u ∈ A)
    (hB : ∀ v, G v ≠ 0 → heightSpectralCellSite k v ∈ B) (K : Site → Site → ℝ) :
    (∫ z : Plane × Plane, F z.1 * G z.2 *
      K (heightSpectralCellSite k z.1) (heightSpectralCellSite k z.2)
      ∂((volume : Measure Plane).prod volume)) =
      ∑ x ∈ A, ∑ y ∈ B, (heightTestWeight k F x * heightTestWeight k G y) * K x y := by
  classical
  let cell (x : Site) := hmsosTestCell k x
  have hc (x : Site) : MeasurableSet (cell x) := by
    change MeasurableSet (hmsosTestCell k x)
    convert (measurableSet_singleton x).preimage (measurable_heightSpectralCellSite k) using 1
    ext u
    simpa [eq_comm] using mem_hmsosTestCell_iff_site k x u
  let H (x y : Site) (z : Plane × Plane) :=
    ((cell x).indicator F z.1 * (cell y).indicator G z.2) * K x y
  have he (z : Plane × Plane) :
      F z.1 * G z.2 * K (heightSpectralCellSite k z.1) (heightSpectralCellSite k z.2) =
        ∑ x ∈ A, ∑ y ∈ B, H x y z := by
    simp only [H, cell, Set.indicator_apply, mem_hmsosTestCell_iff_site]
    by_cases hf : F z.1 = 0
    · simp [hf]
    by_cases hg : G z.2 = 0
    · simp [hg]
    simp only [ite_mul, mul_ite, zero_mul, mul_zero]
    simp [Finset.sum_ite_eq', hA _ hf, hB _ hg]
  have hi (x y : Site) : Integrable (H x y) (volume.prod volume) :=
    ((hF.indicator (hc x)).mul_prod (hG.indicator (hc y))).mul_const _
  simp_rw [he, integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y)),
    integral_finsetSum _ (fun y _ => hi _ y)]
  congr 1
  funext x
  apply Finset.sum_congr rfl
  intro y _
  rw [show (fun z => H x y z) = fun z => ((cell x).indicator F z.1 * (cell y).indicator G z.2) *
    K x y from rfl, integral_mul_const, integral_prod_mul, integral_indicator (hc x),
    integral_indicator (hc y)]
  simp only [cell, heightTestWeight, heightTestCell_eq_hmsosTestCell]

/-- A bounded weight multiplies the absolute row integral bound by its supremum. -/
theorem norm_integral_weightedRow_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (K : α × α → ℝ) (hK : Measurable K) (ψ : α → ℝ) (hψ : Measurable ψ)
    (M B : ℝ) (hM : 0 ≤ M) (hψM : ∀ y, ‖ψ y‖ ≤ M)
    (hr : ∀ᵐ x ∂ν, Integrable (fun y => K (x, y)) ν ∧ ∫ y, ‖K (x, y)‖ ∂ν ≤ B) :
    ∀ᵐ x ∂ν, ‖∫ y, ψ y * K (x, y) ∂ν‖ ≤ M * B := by
  filter_upwards [hr] with x hx
  refine (norm_integral_le_integral_norm _).trans ?_
  have hnorm (y : α) : ‖ψ y * K (x, y)‖ ≤ M * ‖K (x, y)‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hψM y) (norm_nonneg _)
  have hi : Integrable (fun y => ψ y * K (x, y)) ν := (hx.1.norm.const_mul M).mono'
    ((hψ.mul (hK.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
    (ae_of_all _ hnorm)
  exact (integral_mono_ae hi.norm (hx.1.norm.const_mul M) (ae_of_all _ hnorm)).trans
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hx.2 hM)

/-- The diagonal tensor products of the rectangle sine modes are
orthonormal on the product rectangle. Bessel's inequality bounds the
square-sum of their integrals against an actual square-integrable kernel. -/
theorem rectangleKernel_sineDiagonal_squareSum (U : CorrectionRectangle)
    (K : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (hK : MemLp K 2 (U.measure.prod U.measure))
    (J : Finset (ℕ × ℕ)) :
    (∑ j ∈ J, (∫ z, U.sineMode j z.1 * U.sineMode j z.2 * K z
      ∂(U.measure.prod U.measure)) ^ 2) ≤
      ∫ z, (K z) ^ 2 ∂(U.measure.prod U.measure) := by
  classical
  let e (j : ℕ × ℕ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :=
    U.sineMode j z.1 * U.sineMode j z.2
  have he (j : ℕ × ℕ) : MemLp (e j) 2 (U.measure.prod U.measure) := by
    apply (memLp_two_iff_integrable_sq (((U.continuous_sineMode j).comp continuous_fst).mul
      ((U.continuous_sineMode j).comp continuous_snd)).aestronglyMeasurable).mpr
    simpa only [Pi.mul_apply, Function.comp_apply, mul_pow] using
      (U.memLp_sineMode j).integrable_sq.mul_prod (U.memLp_sineMode j).integrable_sq
  have horth (i j : ℕ × ℕ) :
      (∫ z, e i z * e j z ∂(U.measure.prod U.measure)) = if i = j then 1 else 0 := by
    let f (x : ℝ × ℝ) := U.sineMode i x * U.sineMode j x
    have h (z : (ℝ × ℝ) × (ℝ × ℝ)) : e i z * e j z = f z.1 * f z.2 := by
      dsimp [e, f]
      ring
    simp_rw [h]
    rw [integral_prod_mul f f]
    simp only [f, U.integral_sineMode_mul]
    split_ifs <;> norm_num
  simpa only [spatialModeCoefficient, e, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    using spatialModeCoefficient_sum_le (U.measure.prod U.measure) hK e he horth J

private theorem tendsto_floor_rescaled (v : ℝ) :
    Tendsto (fun k : ℕ+ => (⌊v * ((k : ℕ) : ℝ)⌋ : ℝ) / ((k : ℕ) : ℝ))
      atTop (𝓝 v) := by
  have hkinv : Tendsto (fun k : ℕ+ => (((k : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_PNat_val_atTop_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ hkinv
  intro k
  have hk : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.property
  have hfloor := Int.floor_le (v * ((k : ℕ) : ℝ))
  have hceil := Int.lt_floor_add_one (v * ((k : ℕ) : ℝ))
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hk).mpr hfloor))]
  rw [neg_sub, ← one_div, le_div_iff₀ hk, sub_mul, div_mul_cancel₀ _ hk.ne']
  linarith

/-- The rescaled cell Fourier transform converges to the continuum
Fourier transform at the opposite frequency, with the positive phase
of the lattice spectral identity (the proof of Corollary 5.57 [`cor:height-covariance-limit`]). -/
theorem tendsto_heightTestFourier_rescaled (F : Plane → ℝ)
    (hF : Integrable F) (q : Plane) :
    Tendsto (fun k : ℕ+ => heightTestFourier k F ((((k : ℕ) : ℝ)⁻¹) • q))
      atTop (𝓝 (logKernelFourierTransform F (-q))) := by
  let K (k : ℕ+) (u : Plane) : ℂ :=
    heightTestPhase ((((k : ℕ) : ℝ)⁻¹) • q) (heightSpectralCellSite k u) * (F u : ℂ)
  have hphase (p : Plane) (x : Site) : ‖heightTestPhase p x‖ = 1 := by
    simp [heightTestPhase, Complex.norm_exp, Complex.mul_re]
  have hm (k : ℕ+) : AEStronglyMeasurable (K k) volume := by
    exact ((measurable_of_countable
      (heightTestPhase ((((k : ℕ) : ℝ)⁻¹) • q))).comp
      (measurable_heightSpectralCellSite k)).aestronglyMeasurable.mul
        hF.ofReal.aestronglyMeasurable
  have hnorm (k : ℕ+) (u : Plane) : ‖K k u‖ = ‖F u‖ := by
    simp [K, hphase]
  have hangle (u : Plane) :
      Tendsto (fun k : ℕ+ =>
        heightTestAngle ((((k : ℕ) : ℝ)⁻¹) • q) (heightSpectralCellSite k u))
        atTop (𝓝 (inner ℝ q u)) := by
    have ht := (tendsto_const_nhds.mul (tendsto_floor_rescaled (u 0)) (a := q 0)).add
      (tendsto_const_nhds.mul (tendsto_floor_rescaled (u 1)) (a := q 1))
    rw [show inner ℝ q u = q 0 * u 0 + q 1 * u 1 by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      ring]
    apply ht.congr
    intro k
    simp only [heightTestAngle, heightSpectralCellSite, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have ht : Tendsto (fun k : ℕ+ => ∫ u, K k u) atTop
      (𝓝 (logKernelFourierTransform F (-q))) := by
    unfold logKernelFourierTransform
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun u => ‖F u‖)
    · exact Eventually.of_forall hm
    · exact Eventually.of_forall fun k => Eventually.of_forall fun u => (hnorm k u).le
    · exact hF.norm
    · filter_upwards with u
      have hc : Continuous (fun v : ℝ => Complex.exp (Complex.I * (v : ℂ)) * (F u : ℂ)) :=
        by fun_prop
      have hl := (hc.tendsto _).comp (hangle u)
      simpa only [Function.comp_def, K, heightTestPhase, inner_neg_left, Complex.ofReal_neg, neg_neg,
        mul_comm (Complex.I)] using hl
  apply ht.congr
  intro k
  have hint : Integrable (K k) := hF.norm.mono' (hm k) (ae_of_all _ fun u => (hnorm k u).le)
  have hsplit := integral_heightSpectralCellSite k (K k) (fun _ => 1) (by simpa using hint)
  simp only [one_smul, heightTestCell_eq_hmsosTestCell] at hsplit
  rw [hsplit]
  unfold heightTestFourier
  congr 1
  funext x
  have hmcell : MeasurableSet (hmsosTestCell k x) := by
    have he : hmsosTestCell k x = heightSpectralCellSite k ⁻¹' {x} := by
      ext u
      simpa [eq_comm] using mem_hmsosTestCell_iff_site k x u
    rw [he]
    exact (measurableSet_singleton x).preimage (measurable_heightSpectralCellSite k)
  rw [setIntegral_congr_fun hmcell (g := fun u =>
    heightTestPhase ((((k : ℕ) : ℝ)⁻¹) • q) x * (F u : ℂ)) (fun u hu => by
      dsimp only [K]
      rw [← (mem_hmsosTestCell_iff_site k x u).mp hu])]
  rw [integral_const_mul, integral_complex_ofReal, heightTestWeight, heightTestCell_eq_hmsosTestCell,
    mul_comm]

private theorem continuous_heightTestFourier (k : ℕ+) (F : Plane → ℝ)
    (hF : Integrable F) (hFc : HasCompactSupport F) :
    Continuous (heightTestFourier k F) := by
  obtain ⟨A, hout, _⟩ := hmsosTestCell_weights k F hF hFc
  have h (p : Plane) :
      heightTestFourier k F p = ∑ x ∈ A, (heightTestWeight k F x : ℂ) * heightTestPhase p x := by
    unfold heightTestFourier
    apply tsum_eq_sum
    intro x hx
    simp [heightTestWeight, heightTestCell_eq_hmsosTestCell, hout x hx]
  rw [funext h]
  unfold heightTestPhase heightTestAngle
  fun_prop

/-- Every integrable spectral error has vanishing contribution to the
variance of a smooth zero-integral cell test. The proof uses the large
frequency part of the lattice bound, including frequencies away from zero. -/
theorem tendsto_cellTest_integral_of_integrable_spectralRemainder
    (F : Plane → ℝ) (hFd : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    (hF₀ : ∫ u, F u = 0) (R : Plane → ℝ) (hR : IntegrableOn R heightSpectralSquare) :
    Tendsto (fun k : ℕ+ => ∫ p in heightSpectralSquare, ‖heightTestFourier k F p‖ ^ 2 * R p)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := heightTest_fourier_bound F hFd hFc hF₀ 1
  have hF : Integrable F volume := hFd.continuous.integrable_of_hasCompactSupport hFc
  have hkm : Tendsto (fun k : ℕ+ => ((k : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_PNat_val_atTop_atTop
  have hRmeas : MeasurableSet heightSpectralSquare := by
    rw [show heightSpectralSquare = ⋂ i : Fin 2, {p : Plane | |p i| ≤ Real.pi} by
      ext p; simp [heightSpectralSquare]]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le ((PiLp.continuous_apply 2 _ i).abs) continuous_const).measurableSet
  have hb' (k : ℕ+) (p : Plane) (hp : p ∈ heightSpectralSquare) :
      ‖heightTestFourier k F p‖ ≤ C * (1 + ((k : ℕ) : ℝ) * ‖p‖)⁻¹ := by
    simpa only [Nat.cast_one, Real.rpow_neg_one] using
      (hb k p hp).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
  have ht : Tendsto
      (fun k : ℕ+ => ∫ p in heightSpectralSquare, ‖heightTestFourier k F p‖ ^ 2 * R p)
      atTop (𝓝 (∫ _ in heightSpectralSquare, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun p => C ^ 2 * ‖R p‖)
    · exact Eventually.of_forall fun k =>
        ((continuous_heightTestFourier k F hF hFc).norm.pow 2).aestronglyMeasurable.mul
          hR.aestronglyMeasurable
    · refine Eventually.of_forall fun k => ?_
      filter_upwards [ae_restrict_mem hRmeas] with p hp
      have hinv : (1 + ((k : ℕ) : ℝ) * ‖p‖)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (norm_nonneg _) hC.le).mpr
          ((hb' k p hp).trans (mul_le_of_le_one_right hC.le hinv))) (norm_nonneg _)
    · exact hR.norm.const_mul _
    · have hne : ∀ᵐ p : Plane ∂volume.restrict heightSpectralSquare, p ≠ 0 :=
        ae_restrict_of_ae (by simp [ae_iff])
      filter_upwards [ae_restrict_mem hRmeas, hne] with p hp hp₀
      have hlarge : Tendsto (fun k : ℕ+ => 1 + ((k : ℕ) : ℝ) * ‖p‖) atTop atTop :=
        tendsto_atTop_add_const_left _ 1 (hkm.atTop_mul_const (norm_pos_iff.mpr hp₀))
      have hsmall : Tendsto (fun k : ℕ+ => ‖heightTestFourier k F p‖) atTop (𝓝 0) := by
        apply squeeze_zero (fun _ => norm_nonneg _) (fun k => hb' k p hp)
        simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlarge) (a := C)
      simpa using (hsmall.pow 2).mul_const (R p)
  simpa using ht

private theorem tendsto_cellTest_leadingIntegral (F : Plane → ℝ)
    (hFd : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) (hF₀ : ∫ u, F u = 0)
    (aStar : ℝ) (ha : 0 ≤ aStar) (AD : Plane ≃ₗ[ℝ] Plane)
    (r : ℝ) (hr : 0 < r) (hrπ : r ≤ Real.pi) :
    Tendsto (fun k : ℕ+ => ∫ p in Metric.ball (0 : Plane) r,
      ‖heightTestFourier k F p‖ ^ 2 * (aStar / ‖AD p‖ ^ 2)) atTop
      (𝓝 (∫ q, ‖logKernelFourierTransform F q‖ ^ 2 * (aStar / ‖AD q‖ ^ 2))) := by
  let kR (k : ℕ+) : ℝ := ((k : ℕ) : ℝ)
  have hk (k : ℕ+) : 0 < kR k := by
    dsimp [kR]
    exact_mod_cast k.property
  let N := ‖(AD.symm.toContinuousLinearEquiv : Plane →L[ℝ] Plane)‖
  have hN (q : Plane) : ‖q‖ ≤ N * ‖AD q‖ := by
    have hh := (AD.symm.toContinuousLinearEquiv : Plane →L[ℝ] Plane).le_opNorm (AD q)
    change ‖AD.symm (AD q)‖ ≤ N * ‖AD q‖ at hh
    simpa only [LinearEquiv.symm_apply_apply] using hh
  have hN₀ : 0 ≤ N := norm_nonneg _
  obtain ⟨C, hC, hb⟩ := heightTest_fourier_bound F hFd hFc hF₀ 2
  have hF : Integrable F volume := hFd.continuous.integrable_of_hasCompactSupport hFc
  let D (q : Plane) : ℝ := aStar / ‖AD q‖ ^ 2
  have hDm : Measurable D := measurable_const.div
    (AD.toContinuousLinearEquiv.continuous.norm.measurable.pow_const 2)
  let P (k : ℕ+) (q : Plane) : Plane := (kR k)⁻¹ • q
  let B := Metric.ball (0 : Plane) r
  let W (k : ℕ+) (q : Plane) : ℝ := ‖heightTestFourier k F (P k q)‖
  let K (k : ℕ+) (q : Plane) : ℝ :=
    {v | P k v ∈ B}.indicator (fun v => W k v ^ 2 * D v) q
  have hKmem (k : ℕ+) (q : Plane) (hq : P k q ∈ B) : K k q = W k q ^ 2 * D q :=
    Set.indicator_of_mem (s := {v | P k v ∈ B}) (a := q) hq _
  have hKnot (k : ℕ+) (q : Plane) (hq : P k q ∉ B) : K k q = 0 :=
    Set.indicator_of_notMem (s := {v | P k v ∈ B}) (a := q) hq _
  let H : Plane → ℝ := (Metric.closedBall 0 1).indicator (fun _ => 1)
  let E (q : Plane) : ℝ := (1 + ‖q‖) ^ (-(4 : ℝ))
  have hE : Integrable E volume := integrable_one_add_norm (r := 4) (by norm_num)
  have hH : Integrable H volume :=
    integrable_indicator_iff Metric.isClosed_closedBall.measurableSet |>.mpr
      (integrableOn_const (C := (1 : ℝ)) (measure_closedBall_lt_top (μ := volume)).ne)
  let M := aStar * (C * N) ^ 2
  have hM : 0 ≤ M := mul_nonneg ha (sq_nonneg _)
  have hbound (k : ℕ+) (q : Plane) : ‖K k q‖ ≤ M * (H q + E q) := by
    have hE₀ : 0 ≤ E q := Real.rpow_nonneg (by positivity) _
    by_cases hq : P k q ∈ B
    · have hp : P k q ∈ heightSpectralSquare := by
        intro i
        have hh : ‖P k q‖ < r := by simpa [B, Metric.mem_ball, dist_zero_right] using hq
        exact ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le (P k q) i).trans
          (hh.le.trans hrπ)
      have hh : kR k * ‖P k q‖ = ‖q‖ := by
        simp [P, norm_smul, abs_of_nonneg (hk k).le, (hk k).ne']
      have hW : W k q ≤ C * min ‖q‖ ((1 + ‖q‖) ^ (-(2 : ℝ))) := by
        have h := hb k (P k q) hp
        change W k q ≤ C * min (kR k * ‖P k q‖) ((1 + kR k * ‖P k q‖) ^ (-(2 : ℝ))) at h
        simpa only [hh] using h
      rw [show K k q = W k q ^ 2 * D q by exact hKmem k q hq,
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg (W k q)) (div_nonneg ha (sq_nonneg ‖AD q‖)))]
      by_cases hsmall : q ∈ Metric.closedBall (0 : Plane) 1
      · have hW' : W k q ≤ (C * N) * ‖AD q‖ := by
          calc
            W k q ≤ C * ‖q‖ := hW.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le)
            _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hN q) hC.le
        have hW₂ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hC.le hN₀)
          (norm_nonneg _))).2 hW'
        have hbound₀ : W k q ^ 2 * D q ≤ M := by
          apply (mul_le_mul_of_nonneg_right hW₂ (by positivity : 0 ≤ D q)).trans
          by_cases hz : ‖AD q‖ = 0
          · simp [D, hz, hM]
          · dsimp [D, M]
            field_simp
            ring_nf
            exact le_rfl
        rw [show H q = 1 by simp [H, hsmall]]
        exact hbound₀.trans (le_mul_of_one_le_right hM (by linarith))
      · have hlarge : 1 ≤ ‖q‖ := by
          have : ¬ ‖q‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hsmall
          linarith
        have hW' := hW.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
        have hW₂ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hW'
        have hW₂' : W k q ^ 2 ≤ C ^ 2 * E q := by
          have he : ((1 + ‖q‖) ^ (-(2 : ℝ))) ^ (2 : ℕ) = E q := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num [E]
          rwa [mul_pow, he] at hW₂
        have hnorm : 1 ≤ N * ‖AD q‖ := hlarge.trans (hN q)
        have hD : D q ≤ aStar * N ^ 2 := by
          dsimp [D]
          have hpos : 0 < ‖AD q‖ := by
            by_contra! hn
            rw [le_antisymm hn (norm_nonneg _), mul_zero] at hnorm
            norm_num at hnorm
          apply (div_le_iff₀ (sq_pos_of_pos hpos)).2
          rw [mul_assoc, ← mul_pow]
          exact le_mul_of_one_le_right ha (one_le_pow₀ hnorm)
        rw [show H q = 0 by simp [H, hsmall], zero_add]
        calc
          _ ≤ (C ^ 2 * E q) * (aStar * N ^ 2) :=
            mul_le_mul hW₂' hD (by positivity) (by positivity)
          _ = _ := by dsimp [M]; ring
    · have hH₀ : 0 ≤ H q := by
        dsimp [H]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) q
      rw [hKnot k q hq, norm_zero]
      exact mul_nonneg hM (add_nonneg hH₀ hE₀)
  have hkinv : Tendsto (fun k => (kR k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_PNat_val_atTop_atTop)
  have hlim (q : Plane) :
      Tendsto (fun k => K k q) atTop
        (𝓝 (‖logKernelFourierTransform F q‖ ^ 2 * D q)) := by
    have hp : Tendsto (P · q) atTop (𝓝 (0 : Plane)) := by
      simpa only [P, zero_smul] using hkinv.smul_const q
    have ht : Tendsto (fun k => W k q ^ 2 * D q) atTop
        (𝓝 (‖logKernelFourierTransform F q‖ ^ 2 * D q)) := by
      simpa [W, P, kR, logKernelFourierTransform_neg] using
        (((tendsto_heightTestFourier_rescaled F hF q).norm.pow 2).mul_const (D q))
    apply ht.congr'
    filter_upwards [hp.eventually (Metric.ball_mem_nhds 0 hr)] with k hq
    exact (hKmem k q hq).symm
  have hchange (k : ℕ+) :
      (∫ p in B, ‖heightTestFourier k F p‖ ^ 2 * D p) = ∫ q, K k q := by
    let J (p : Plane) := B.indicator (fun q => ‖heightTestFourier k F q‖ ^ 2 * D q) p
    have hJ (q : Plane) : J (P k q) = (kR k) ^ 2 * K k q := by
      by_cases hq : P k q ∈ B
      · have he : D (P k q) = (kR k) ^ 2 * D q := by
          have hn : ‖AD (P k q)‖ = (kR k)⁻¹ * ‖AD q‖ := by
            simp [P, norm_smul, abs_of_nonneg (hk k).le]
          dsimp only [D]
          rw [hn, mul_pow, inv_pow, mul_comm ((kR k) ^ 2)⁻¹,
            div_mul_eq_div_div, div_inv_eq_mul, mul_comm]
        rw [hKmem k q hq]
        dsimp only [J]
        rw [Set.indicator_of_mem hq, he]
        dsimp [W]
        ring
      · rw [hKnot k q hq, mul_zero]
        exact Set.indicator_of_notMem hq _
    have ht := Measure.integral_comp_inv_smul (volume : Measure Plane) J (kR k)
    change (∫ q, J (P k q)) = |kR k ^ Module.finrank ℝ Plane| * ∫ q, J q at ht
    have hdim : Module.finrank ℝ Plane = 2 := by simp
    rw [hdim, abs_of_nonneg (sq_nonneg _)] at ht
    simp_rw [hJ, integral_const_mul] at ht
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    exact (mul_left_cancel₀ (sq_pos_of_pos (hk k)).ne' ht).symm
  have hdct : Tendsto (fun k : ℕ+ => ∫ q, K k q) atTop
      (𝓝 (∫ q, ‖logKernelFourierTransform F q‖ ^ 2 * D q)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun q => M * (H q + E q))
      (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => ae_of_all _ (hbound k))
        ((hH.add hE).const_mul M) (ae_of_all _ hlim)
    have hc : Continuous (P k) := by dsimp [P]; fun_prop
    have hm : MeasurableSet {q | P k q ∈ B} :=
      Metric.isOpen_ball.measurableSet.preimage hc.measurable
    exact ((((continuous_heightTestFourier k F hF hFc).comp
      hc).norm.pow 2).measurable.mul hDm).indicator hm
      |>.aestronglyMeasurable
  exact hdct.congr fun k => (hchange k).symm

/-- Uniform-in-site reduction to the leading integral. The finite-support
spectral identity supplies integrability of the original increment test,
and the spectral error is bounded against the unit-phase chord uniformly. -/
theorem centeredHeightIncrementVariance_leadingError_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hm : Measurable density) :
    ∃ r B : ℝ, 0 < r ∧ r ≤ Real.pi ∧ 0 ≤ B ∧ ∀ x : Site,
      |(∫ h, (coefficientRgCenteredHeight μ x h - coefficientRgCenteredHeight μ 0 h) ^ 2
          ∂(μ : Measure Height)) -
        (∫ p in Metric.ball (0 : Plane) r, 2 * (1 - Real.cos (heightTestAngle p x)) *
          (aStar / ‖AD p‖ ^ 2)) / (2 * Real.pi) ^ 2| ≤ B := by
  obtain ⟨r, hr, hrπ, hR⟩ := integrableOn_scalarDensity_sub_leading_of_scalarSpectralDensity hs hm
  let B := Metric.ball (0 : Plane) r
  let L (p : Plane) := B.indicator (fun q => aStar / ‖AD q‖ ^ 2) p
  let R (p : Plane) := density p - L p
  have hball : B ⊆ heightSpectralSquare := by
    intro p hp i
    have hpr : ‖p‖ < r := by simpa [B, Metric.mem_ball, dist_zero_right] using hp
    exact ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le p i).trans (hpr.le.trans hrπ)
  refine ⟨r, 4 * (∫ p in heightSpectralSquare, ‖R p‖) / (2 * Real.pi) ^ 2,
    hr, hrπ, by positivity, fun x => ?_⟩
  obtain ⟨_, hS, hidentity⟩ := centeredHeightIncrementVariance_of_scalarSpectralDensity hs.identity x
  let D (p : Plane) := 2 * (1 - Real.cos (heightTestAngle p x))
  have hbound (p : Plane) : ‖D p‖ ≤ 4 := by
    rw [Real.norm_of_nonneg (by dsimp [D]; linarith [Real.cos_le_one (heightTestAngle p x)])]
    dsimp [D]
    linarith [Real.neg_one_le_cos (heightTestAngle p x)]
  have hD : Continuous D := by unfold D heightTestAngle; fun_prop
  have hDR : IntegrableOn (fun p => D p * R p) heightSpectralSquare :=
    hR.bdd_mul hD.aestronglyMeasurable (ae_of_all _ hbound)
  have hDL : IntegrableOn (fun p => D p * L p) heightSpectralSquare := by
    convert hS.sub hDR using 1
    funext p
    simp only [Pi.sub_apply]
    dsimp [R, D]
    ring
  have hL :
      (∫ p in heightSpectralSquare, D p * L p) =
        ∫ p in B, D p * (aStar / ‖AD p‖ ^ 2) := by
    have he (p : Plane) : D p * L p = B.indicator
        (fun q => D q * (aStar / ‖AD q‖ ^ 2)) p := by
      simp [L, Set.indicator]
    simp_rw [he]
    rw [integral_indicator Metric.isOpen_ball.measurableSet,
      Measure.restrict_restrict_of_subset hball]
  have he :
      (∫ p in heightSpectralSquare, D p * density p) =
        (∫ p in heightSpectralSquare, D p * R p) +
          ∫ p in heightSpectralSquare, D p * L p := by
    rw [← integral_add hDR hDL]
    apply integral_congr_ae
    filter_upwards with p
    dsimp [R]
    ring
  rw [hidentity, ← hL, ← sub_div, he, add_sub_cancel_right]
  rw [abs_div, abs_of_nonneg (a := (2 * Real.pi) ^ 2) (sq_nonneg _)]
  gcongr
  calc
    _ ≤ ∫ p in heightSpectralSquare, ‖D p * R p‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p in heightSpectralSquare, 4 * ‖R p‖ := by
      apply integral_mono_ae hDR.norm (hR.norm.const_mul _)
      exact ae_of_all _ fun p => by
        change ‖D p * R p‖ ≤ 4 * ‖R p‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbound p) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

/-- The limiting variance of the actual cell-integral tests, with the
source Fourier measure and the same matched scalar symbol (Corollary 5.57 [`cor:height-covariance-limit`]). -/
theorem tendsto_cellTestVariance_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hm : Measurable density) (F : Plane → ℝ)
    (hFd : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) (hF₀ : ∫ u, F u = 0) :
    Tendsto (fun k : ℕ+ =>
      ∫ h, (TiltedIsing.testPairing (μ : Measure Height) k F h) ^ 2 ∂(μ : Measure Height))
      atTop (𝓝 ((∫ q, ‖logKernelFourierTransform F q‖ ^ 2 * (aStar / ‖AD q‖ ^ 2)) /
        (2 * Real.pi) ^ 2)) := by
  obtain ⟨r, hr, hrπ, hR⟩ := integrableOn_scalarDensity_sub_leading_of_scalarSpectralDensity hs hm
  let B := Metric.ball (0 : Plane) r
  let D (p : Plane) : ℝ := aStar / ‖AD p‖ ^ 2
  let R (p : Plane) : ℝ := density p - B.indicator D p
  let W (k : ℕ+) (p : Plane) : ℝ := ‖heightTestFourier k F p‖ ^ 2
  have hF : Integrable F volume := hFd.continuous.integrable_of_hasCompactSupport hFc
  have hball : B ⊆ heightSpectralSquare := by
    intro p hp i
    have hpr : ‖p‖ < r := by simpa [B, Metric.mem_ball, dist_zero_right] using hp
    exact ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le p i).trans (hpr.le.trans hrπ)
  obtain ⟨C, hC, hb⟩ := heightTest_fourier_bound F hFd hFc hF₀ 0
  have ht := (tendsto_cellTest_integral_of_integrable_spectralRemainder F hFd hFc hF₀ R hR).add
    (tendsto_cellTest_leadingIntegral F hFd hFc hF₀ aStar hs.amplitude_pos.le AD r hr hrπ)
  rw [zero_add] at ht
  apply (ht.div_const ((2 * Real.pi) ^ 2)).congr
  intro k
  have htest := cellTestVariance_of_scalarSpectralDensity hs.identity k F hF hFc hF₀
  rw [htest.2.2]
  congr 1
  have hWbound (p : Plane) (hp : p ∈ heightSpectralSquare) : ‖W k p‖ ≤ C ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply (sq_le_sq₀ (norm_nonneg _) hC.le).mpr
    refine (hb k p hp).trans ?_
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (min_le_right (((k : ℕ) : ℝ) * ‖p‖) 1) hC.le
  have hmeas : MeasurableSet heightSpectralSquare := by
    rw [show heightSpectralSquare = ⋂ i : Fin 2, {p : Plane | |p i| ≤ Real.pi} by
      ext p; simp [heightSpectralSquare]]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le ((PiLp.continuous_apply 2 _ i).abs) continuous_const).measurableSet
  have hWR : IntegrableOn (fun p => W k p * R p) heightSpectralSquare :=
    hR.bdd_mul ((continuous_heightTestFourier k F hF hFc).norm.pow 2).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hmeas] with p hp; exact hWbound p hp)
  have hWD : IntegrableOn (fun p => W k p * B.indicator D p) heightSpectralSquare := by
    convert htest.2.1.sub hWR using 1
    funext p
    simp only [Pi.sub_apply]
    dsimp [W, R]
    ring
  have hL :
      (∫ p in heightSpectralSquare, W k p * B.indicator D p) =
        ∫ p in B, W k p * D p := by
    have he (p : Plane) : W k p * B.indicator D p =
        B.indicator (fun q => W k q * D q) p := by simp [Set.indicator]
    simp_rw [he]
    rw [integral_indicator Metric.isOpen_ball.measurableSet,
      Measure.restrict_restrict_of_subset hball]
  rw [← hL, ← integral_add hWR hWD]
  apply integral_congr_ae
  filter_upwards with p
  dsimp [R, W]
  ring

private theorem cellTest_add (μ : ProbabilityMeasure Height) (k : ℕ+) (h : Height)
    (F G : Plane → ℝ) (hF : Integrable F) (hG : Integrable G)
    (hFc : HasCompactSupport F) (hGc : HasCompactSupport G) :
    TiltedIsing.testPairing (μ : Measure Height) k (F + G) h =
      TiltedIsing.testPairing (μ : Measure Height) k F h +
        TiltedIsing.testPairing (μ : Measure Height) k G h := by
  obtain ⟨A, houtF, _, _⟩ := cellTest_weight_sums μ k F hF hFc
  obtain ⟨B, houtG, _, _⟩ := cellTest_weight_sums μ k G hG hGc
  have hweight (J : Plane → ℝ) (x : Site) :
      heightTestWeight k J x = ∫ u in hmsosTestCell k x, J u := by
    rw [heightTestWeight, heightTestCell_eq_hmsosTestCell]
  change (∑' x, coefficientRgCenteredHeight μ x h * ∫ u in hmsosTestCell k x, (F + G) u) =
    (∑' x, coefficientRgCenteredHeight μ x h * ∫ u in hmsosTestCell k x, F u) +
      (∑' x, coefficientRgCenteredHeight μ x h * ∫ u in hmsosTestCell k x, G u)
  simp_rw [← hweight]
  have hadd (x : Site) : heightTestWeight k (F + G) x =
      heightTestWeight k F x + heightTestWeight k G x := by
    simp_rw [heightTestWeight]
    exact integral_add hF.integrableOn hG.integrableOn
  simp_rw [hadd, mul_add]
  exact (summable_of_ne_finset_zero (s := A) (fun x hx => by rw [houtF x hx, mul_zero])).tsum_add
    (summable_of_ne_finset_zero (s := B) (fun x hx => by rw [houtG x hx, mul_zero]))

private theorem anisotropicFourierProduct_integrable (AD : Plane ≃ₗ[ℝ] Plane)
    (F G : HmsosSmoothTest) (hF₀ : ∫ u, F.1 u = 0) (hG₀ : ∫ u, G.1 u = 0) :
    Integrable (fun p => logKernelFourierTransform F.1 p *
      conj (logKernelFourierTransform G.1 p) / (‖AD p‖ ^ 2 : ℝ)) := by
  let f := logKernelFourierSchwartz F.1 F.2.2 F.2.1
  let g := logKernelFourierSchwartz G.1 G.2.2 G.2.1
  have hf (p : Plane) : f p = logKernelFourierTransform F.1 p :=
    logKernelFourierSchwartz_apply F.1 F.2.2 F.2.1 p
  have hg (p : Plane) : g p = logKernelFourierTransform G.1 p :=
    logKernelFourierSchwartz_apply G.1 G.2.2 G.2.1 p
  have hf₀ : f 0 = 0 := by rw [hf, logKernelFourierTransform_zero, hF₀, Complex.ofReal_zero]
  have hg₀ : g 0 = 0 := by rw [hg, logKernelFourierTransform_zero, hG₀, Complex.ofReal_zero]
  let N := ‖(AD.symm.toContinuousLinearEquiv : Plane →L[ℝ] Plane)‖
  have hN (p : Plane) : ‖p‖ ≤ N * ‖AD p‖ := by
    have h := (AD.symm.toContinuousLinearEquiv : Plane →L[ℝ] Plane).le_opNorm (AD p)
    change ‖AD.symm (AD p)‖ ≤ N * ‖AD p‖ at h
    rwa [LinearEquiv.symm_apply_apply] at h
  have hN₀ : 0 ≤ N := norm_nonneg _
  apply ((logKernelSchwartz_product_integrable f g hf₀ hg₀).norm.const_mul (N ^ 2)).mono'
  · simp_rw [← hf, ← hg]
    apply Measurable.aestronglyMeasurable
    have hAD : Continuous (fun p : Plane => AD p) := AD.toContinuousLinearEquiv.continuous
    exact (f.continuous.measurable.mul (Complex.continuous_conj.comp g.continuous).measurable).div
      (Complex.continuous_ofReal.comp (hAD.norm.pow 2)).measurable
  · filter_upwards with p
    simp only [← hf, ← hg, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_inv, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), div_eq_mul_inv]
    by_cases hp : p = 0
    · simp [hp]
    rw [mul_left_comm (N ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg (f p)) (norm_nonneg (conj (g p))))
    have hnorm := (sq_le_sq₀ (norm_nonneg p) (mul_nonneg hN₀ (norm_nonneg _))).2 (hN p)
    have hpos : 0 < ‖AD p‖ := norm_pos_iff.mpr (fun h => hp (AD.injective (h.trans AD.map_zero.symm)))
    rw [← one_div, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (sq_pos_of_pos hpos) (sq_pos_of_pos (norm_pos_iff.mpr hp))).mpr
    simpa only [one_mul, mul_pow] using hnorm

private theorem diagonalFourier_variance_eq (aStar : ℝ) (AD : Plane ≃ₗ[ℝ] Plane)
    (F : HmsosSmoothTest) :
    ((∫ p, ‖logKernelFourierTransform F.1 p‖ ^ 2 * (aStar / ‖AD p‖ ^ 2)) /
      (2 * Real.pi) ^ 2 : ℝ) = (diagonalHeightFourierCovariance aStar AD F.1 F.1).re := by
  have h (p : Plane) : logKernelFourierTransform F.1 p * conj (logKernelFourierTransform F.1 p) /
      (‖AD p‖ ^ 2 : ℝ) = (‖logKernelFourierTransform F.1 p‖ ^ 2 / ‖AD p‖ ^ 2 : ℝ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_div]
  unfold diagonalHeightFourierCovariance
  change _ = ((aStar : ℂ) * (∫ p, logKernelFourierTransform F.1 p *
    conj (logKernelFourierTransform F.1 p) / (‖AD p‖ ^ 2 : ℝ)) /
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ)).re
  simp only [h, integral_complex_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, Complex.ofReal_re]
  rw [← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  ring

private theorem diagonalFourier_polarization (aStar : ℝ) (AD : Plane ≃ₗ[ℝ] Plane)
    (F G : HmsosSmoothTest) (hF : ∫ u, F.1 u = 0) (hG : ∫ u, G.1 u = 0) :
    (diagonalHeightFourierCovariance aStar AD (F.1 + G.1) (F.1 + G.1)).re =
      (diagonalHeightFourierCovariance aStar AD F.1 F.1).re +
        (diagonalHeightFourierCovariance aStar AD G.1 G.1).re +
        2 * (diagonalHeightFourierCovariance aStar AD F.1 G.1).re := by
  let I (J K : HmsosSmoothTest) (p : Plane) : ℂ :=
    logKernelFourierTransform J.1 p * conj (logKernelFourierTransform K.1 p) / (‖AD p‖ ^ 2 : ℝ)
  have hfg (p : Plane) :
      logKernelFourierTransform (F.1 + G.1) p =
        logKernelFourierTransform F.1 p + logKernelFourierTransform G.1 p := by
    have hFint : Integrable F.1 := F.2.1.continuous.integrable_of_hasCompactSupport F.2.2
    have hGint : Integrable G.1 := G.2.1.continuous.integrable_of_hasCompactSupport G.2.2
    have hb (J : Plane → ℝ) (hJ : Integrable J) :
        Integrable (fun x => Complex.exp (-↑(inner ℝ p x) * Complex.I) * (J x : ℂ)) := by
      refine hJ.ofReal.bdd_mul (c := 1) ?_ (ae_of_all _ fun x => (logKernelPhase_norm p x).le)
      exact (logKernelPhase_continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    unfold logKernelFourierTransform
    simp only [Pi.add_apply, Complex.ofReal_add, mul_add]
    exact integral_add (hb F.1 hFint) (hb G.1 hGint)
  have hconj (p : Plane) : I G F p = conj (I F G p) := by
    simp [I, map_mul, mul_comm]
  have he (p : Plane) :
      logKernelFourierTransform (F.1 + G.1) p *
        conj (logKernelFourierTransform (F.1 + G.1) p) / (‖AD p‖ ^ 2 : ℝ) =
      I F F p + I G G p + (I F G p + I G F p) := by
    simp only [hfg, map_add, I]
    ring
  let V (z : ℂ) := ((aStar : ℂ) * z / (((2 * Real.pi) ^ 2 : ℝ) : ℂ)).re
  unfold diagonalHeightFourierCovariance
  change V (∫ p, logKernelFourierTransform (F.1 + G.1) p *
    conj (logKernelFourierTransform (F.1 + G.1) p) / (‖AD p‖ ^ 2 : ℝ)) =
    V (∫ p, I F F p) + V (∫ p, I G G p) + 2 * V (∫ p, I F G p)
  simp_rw [he]
  have hi (J K : HmsosSmoothTest) (hJ : ∫ u, J.1 u = 0) (hK : ∫ u, K.1 u = 0) :
      Integrable (I J K) := anisotropicFourierProduct_integrable AD J K hJ hK
  have h1 := integral_add ((hi F F hF hF).add (hi G G hG hG))
    ((hi F G hF hG).add (hi G F hG hF))
  simp only [Pi.add_apply] at h1
  rw [h1, integral_add (hi F F hF hF) (hi G G hG hG), integral_add (hi F G hF hG) (hi G F hG hF)]
  dsimp only [V]
  simp_rw [hconj, integral_conj]
  simp only [mul_add, add_div, Complex.add_re]
  have hre (z : ℂ) :
      ((aStar : ℂ) * conj z / (((2 * Real.pi) ^ 2 : ℝ) : ℂ)).re =
        ((aStar : ℂ) * z / (((2 * Real.pi) ^ 2 : ℝ) : ℂ)).re := by
    simp only [Complex.div_ofReal_re, Complex.mul_re, Complex.conj_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  ring

/-- Statement (Corollary 5.57 [`cor:height-covariance-limit`], conditional).
The hypothesis is the exact scalar spectral identity with its leading
symbol. The conclusion tests all compactly supported smooth functions
of integral zero through the frozen cell-integral pairing.

Covariance of the actual smooth cell tests under the scalar spectral
identity. The Fourier multiplier and GFF normalization use the same
`aStar`, `AD` and inverse transpose `Ld` (Corollary 5.57 [`cor:height-covariance-limit`]). -/
theorem hmsosDiagonalCovarianceParameters_of_measurable_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD Ld : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hm : Measurable density) (hLd : HmsosInverseTranspose AD Ld) :
    HmsosDiagonalCovarianceParameters μ aStar AD Ld := by
  refine ⟨hs.amplitude_pos, hLd, ?_⟩
  intro F G hF hG
  let J : HmsosSmoothTest := ⟨F.1 + G.1, F.2.1.add G.2.1, F.2.2.add G.2.2⟩
  have hFint : Integrable F.1 := F.2.1.continuous.integrable_of_hasCompactSupport F.2.2
  have hGint : Integrable G.1 := G.2.1.continuous.integrable_of_hasCompactSupport G.2.2
  have hJ : ∫ u, J.1 u = 0 := by
    change ∫ u, (F.1 + G.1) u = 0
    simp only [Pi.add_apply, integral_add hFint hGint, hF, hG, add_zero]
  let X (k : ℕ+) (H : HmsosSmoothTest) : Height → ℝ :=
    TiltedIsing.testPairing (μ : Measure Height) k H.1
  have hadd (k : ℕ+) (h : Height) : X k J h = X k F h + X k G h :=
    cellTest_add μ k h F.1 G.1 hFint hGint F.2.2 G.2.2
  have hpol (k : ℕ+) (h : Height) :
      X k F h * X k G h = ((X k J h) ^ 2 - (X k F h) ^ 2 - (X k G h) ^ 2) / 2 := by
    rw [hadd]
    ring
  have hi (H : HmsosSmoothTest) (hH : ∫ u, H.1 u = 0) (k : ℕ+) :
      Integrable (fun h => (X k H h) ^ 2) (μ : Measure Height) :=
    (cellTestVariance_of_scalarSpectralDensity hs.identity k H.1
      (H.2.1.continuous.integrable_of_hasCompactSupport H.2.2) H.2.2 hH).1
  refine ⟨fun k => ?_, ?_⟩
  · change Integrable (fun h => X k F h * X k G h) (μ : Measure Height)
    simp_rw [hpol k]
    exact (((hi J hJ k).sub (hi F hF k)).sub (hi G hG k)).div_const 2
  have ht (H : HmsosSmoothTest) (hH : ∫ u, H.1 u = 0) :
      Tendsto (fun k => ∫ h, (X k H h) ^ 2 ∂(μ : Measure Height)) atTop
        (𝓝 (diagonalHeightFourierCovariance aStar AD H.1 H.1).re) := by
    rw [← diagonalFourier_variance_eq]
    exact tendsto_cellTestVariance_of_scalarSpectralDensity hs hm H.1 H.2.1 H.2.2 hH
  have hlim := (((ht J hJ).sub (ht F hF)).sub (ht G hG)).div_const 2
  have hp := diagonalFourier_polarization aStar AD F G hF hG
  change (diagonalHeightFourierCovariance aStar AD J.1 J.1).re = _ at hp
  rw [hp] at hlim
  have hlim' : Tendsto (fun k =>
      ((∫ h, (X k J h) ^ 2 ∂(μ : Measure Height)) -
        (∫ h, (X k F h) ^ 2 ∂(μ : Measure Height)) -
        (∫ h, (X k G h) ^ 2 ∂(μ : Measure Height))) / 2) atTop (𝓝 (diagonalHeightFourierCovariance aStar AD F.1 G.1).re) := by
    convert hlim using 2
    ring
  rw [diagonalHeightFourierCovariance_eq_gffCovariance aStar hs.amplitude_pos.le AD Ld hLd F G hF hG,
    Complex.ofReal_re] at hlim'
  apply hlim'.congr
  intro k
  change _ = ∫ h, X k F h * X k G h ∂(μ : Measure Height)
  simp_rw [hpol k]
  have hh := integral_sub ((hi J hJ k).sub (hi F hF k)) (hi G hG k)
  simp only [Pi.sub_apply, integral_sub (hi J hJ k) (hi F hF k)] at hh
  rw [integral_div, hh]

/-- The mixed covariance limit in the manuscript's Fourier convention,
as a complex integral with its real value identified by the GFF formula. -/
theorem cellTestCovariance_tendsto_fourier_of_measurable_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD Ld : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hm : Measurable density) (hLd : HmsosInverseTranspose AD Ld)
    (F G : HmsosSmoothTest) (hF : ∫ u, F.1 u = 0) (hG : ∫ u, G.1 u = 0) :
    Tendsto (fun k : ℕ+ => ((∫ h, TiltedIsing.testPairing (μ : Measure Height) k F.1 h *
      TiltedIsing.testPairing (μ : Measure Height) k G.1 h ∂(μ : Measure Height)) : ℂ)) atTop
      (𝓝 (diagonalHeightFourierCovariance aStar AD F.1 G.1)) := by
  obtain ⟨_, h⟩ := (hmsosDiagonalCovarianceParameters_of_measurable_scalarSpectralDensity hs hm hLd).2.2
    F G hF hG
  rw [diagonalHeightFourierCovariance_eq_gffCovariance aStar hs.amplitude_pos.le AD Ld hLd F G hF hG]
  apply ((Complex.continuous_ofReal.tendsto _).comp h).congr
  intro k
  simp only [Function.comp_apply, ← Complex.ofReal_mul, integral_complex_ofReal]

private theorem one_sub_cos_inner_le (q z : Plane) :
    1 - Real.cos (inner ℝ q z) ≤ ‖z‖ ^ 2 / 2 * ‖q‖ ^ 2 := by
  have hsin := Real.abs_sin_le_abs (x := inner ℝ q z / 2)
  have hi := abs_real_inner_le_norm q z
  have ha : |Real.sin (inner ℝ q z / 2)| ≤ ‖q‖ * ‖z‖ / 2 := by
    apply hsin.trans
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
  have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 ha
  rw [sq_abs] at hs
  rw [show inner ℝ q z = 2 * (inner ℝ q z / 2) by ring, Real.cos_two_mul']
  nlinarith only [hs, Real.sin_sq_add_cos_sq (inner ℝ q z / 2)]

private theorem exp_neg_gaussian_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (fun q : Plane => Real.exp (-t * ‖q‖ ^ 2)) := by
  apply (logKernel_gaussianWeight_integrable ht).norm.congr
  exact ae_of_all _ fun q => by
    change ‖(Real.exp (-t * ‖q‖ ^ 2) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

private theorem gaussian_chord_integral (z : Plane) (t : ℝ) (ht : 0 < t) :
    (∫ q : Plane, (1 - Real.cos (inner ℝ q z)) * Real.exp (-t * ‖q‖ ^ 2)) =
      Real.pi * (t⁻¹ * (1 - Real.exp (-(‖z‖ ^ 2 / 4) / t))) := by
  have h (u : Plane) :
      (∫ q : Plane, Real.cos (inner ℝ q u) * Real.exp (-t * ‖q‖ ^ 2)) =
        (2 * Real.pi) ^ 2 * logKernelHeatKernel t u := by
    have hG := logKernel_gaussianWeight_phase_integral ht u
    have hi : Integrable
        (fun q : Plane => logKernelPhase q u * (Real.exp (-t * ‖q‖ ^ 2) : ℂ)) := by
      exact (logKernel_gaussianWeight_integrable ht).bdd_mul
        (logKernelPhase_continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun q => (logKernelPhase_norm q u).le)
    have hr := congrArg Complex.re hG
    change RCLike.re (K := ℂ) _ = _ at hr
    rw [← integral_re hi] at hr
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] at hr
    simpa [logKernelPhase, Complex.exp_re, Complex.mul_re] using hr
  have hInt := exp_neg_gaussian_integrable t ht
  have hc : Integrable (fun q : Plane =>
      Real.cos (inner ℝ q z) * Real.exp (-t * ‖q‖ ^ 2)) :=
    hInt.bdd_mul (by fun_prop) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
  have h₀ := h 0
  simp only [inner_zero_right, Real.cos_zero, one_mul] at h₀
  simp_rw [sub_mul, one_mul]
  rw [integral_sub hInt hc, h₀, h z]
  simp [logKernelHeatKernel]
  field_simp
  ring

private theorem gaussianLogKernel_integral (z : Plane) :
    (∫ q : Plane, (1 - Real.cos (inner ℝ q z)) * Real.exp (-‖q‖ ^ 2) / ‖q‖ ^ 2) =
      Real.pi * (∫ t in Set.Ioi (1 : ℝ),
        t⁻¹ * (1 - Real.exp (-(‖z‖ ^ 2 / 4) / t))) := by
  let ν := (volume : Measure ℝ).restrict (Set.Ioi 1)
  let W (q : Plane) := 1 - Real.cos (inner ℝ q z)
  let f (p : Plane × ℝ) := W p.1 * Real.exp (-p.2 * ‖p.1‖ ^ 2)
  have hnon (q : Plane) : 0 ≤ W q := sub_nonneg.mpr (Real.cos_le_one _)
  have hmeas : Measurable f := by unfold f W; fun_prop
  have ht (q : Plane) : (∫ t, f (q, t) ∂ν) =
      W q * Real.exp (-‖q‖ ^ 2) / ‖q‖ ^ 2 := by
    by_cases hq : q = 0
    · simp [hq, f, W]
    have hn := sq_pos_of_pos (norm_pos_iff.mpr hq)
    change (∫ t in Set.Ioi (1 : ℝ), W q * Real.exp (-t * ‖q‖ ^ 2)) = _
    simp_rw [show ∀ t : ℝ, -t * ‖q‖ ^ 2 = -(‖q‖ ^ 2) * t by intro t; ring]
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hn)]
    simp [mul_div_assoc]
  have hint : Integrable f (volume.prod ν) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all _
      intro q
      by_cases hq : q = 0
      · simp [hq, f, W]
      have hn := sq_pos_of_pos (norm_pos_iff.mpr hq)
      have h :=
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos hn) 1).const_mul (W q)
      simpa [ν, f, neg_mul, mul_comm (‖q‖ ^ 2)] using h
    · have he (q : Plane) : (∫ t, ‖f (q, t)‖ ∂ν) =
          W q * Real.exp (-‖q‖ ^ 2) / ‖q‖ ^ 2 := by
        rw [← ht q]
        apply integral_congr_ae
        exact ae_of_all _ fun t => Real.norm_of_nonneg (mul_nonneg (hnon q) (Real.exp_nonneg _))
      simp_rw [he]
      apply ((exp_neg_gaussian_integrable 1 zero_lt_one).const_mul (‖z‖ ^ 2 / 2)).mono'
      · apply Measurable.aestronglyMeasurable
        unfold W
        fun_prop
      · apply ae_of_all _
        intro q
        simp only [neg_mul, one_mul]
        rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (by unfold W; linarith [Real.cos_le_one (inner ℝ q z)])
          (Real.exp_nonneg _)) (sq_nonneg ‖q‖))]
        by_cases hq : q = 0
        · simp [hq]
          positivity
        apply (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hq))).2
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (one_sub_cos_inner_le q z) (Real.exp_nonneg _)
  calc
    _ = ∫ q, ∫ t, f (q, t) ∂ν := integral_congr_ae (ae_of_all _ fun q => (ht q).symm)
    _ = ∫ t : ℝ, (∫ q : Plane, f (q, t)) ∂ν := integral_integral_swap hint
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact gaussian_chord_integral z t (zero_lt_one.trans ht)

private theorem gaussianTime_log_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 ≤ a →
      |(∫ t in Set.Ioi (1 : ℝ), t⁻¹ * (1 - Real.exp (-a / t))) - Real.log (1 + a)| ≤ C := by
  let J (a t : ℝ) := t⁻¹ * (1 - Real.exp (-a / t))
  let F (a t : ℝ) := t⁻¹ * (Real.exp (-1 / t) - Real.exp (-(1 + a) / t))
  have hF (a : ℝ) (ha : 0 ≤ a) : IntegrableOn (F a) (Set.Ioi (0 : ℝ)) :=
    logKernelFrullani_reciprocal_integrableOn (by norm_num) (by linarith)
  have hval (a : ℝ) (ha : 0 ≤ a) :
      (∫ t in Set.Ioi (0 : ℝ), F a t) = Real.log (1 + a) := by
    simpa [F] using logKernelFrullani_reciprocal_integral
      (a := 1) (b := 1 + a) zero_lt_one (by linarith)
  have hb (b t : ℝ) (hb : 0 ≤ b) (ht : 0 < t) :
      0 ≤ 1 - Real.exp (-b / t) ∧ 1 - Real.exp (-b / t) ≤ b / t := by
    have hn : -b / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) ht.le
    constructor
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr hn)
    · have h := Real.add_one_le_exp (-(b / t))
      rw [← neg_div] at h
      have he : -b / t = -(b / t) := neg_div _ _
      linarith
  have hJ (a : ℝ) (ha : 0 ≤ a) : IntegrableOn (J a) (Set.Ioi (1 : ℝ)) := by
    have hI : IntegrableOn (fun t : ℝ => t⁻¹ ^ 2) (Set.Ioi (1 : ℝ)) := by
      simpa [Real.rpow_neg, Real.rpow_two, inv_pow] using
        (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (by norm_num : (0 : ℝ) < 1))
    apply (hI.const_mul a).mono' (by unfold J; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ht'.le) (hb a t ha ht').1)]
    calc
      _ ≤ t⁻¹ * (a / t) := mul_le_mul_of_nonneg_left (hb a t ha ht').2 (inv_nonneg.mpr ht'.le)
      _ = _ := by ring
  have hdiff (a t : ℝ) (ha : 0 ≤ a) (ht : 1 < t) : |J a t - F a t| ≤ t⁻¹ ^ 2 := by
    have ht' : 0 < t := zero_lt_one.trans ht
    have he : J a t - F a t = t⁻¹ * (1 - Real.exp (-1 / t)) * (1 - Real.exp (-a / t)) := by
      unfold J F
      rw [show -(1 + a) / t = -1 / t + -a / t by ring, Real.exp_add]
      ring
    rw [he, abs_of_nonneg (by
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr ht'.le) (hb 1 t zero_le_one ht').1)
        (hb a t ha ht').1)]
    have hc : 1 - Real.exp (-a / t) ≤ 1 := sub_le_self _ (Real.exp_nonneg _)
    calc
      _ ≤ t⁻¹ * (1 - Real.exp (-1 / t)) := by
        apply mul_le_of_le_one_right _ hc
        exact mul_nonneg (inv_nonneg.mpr ht'.le) (hb 1 t zero_le_one ht').1
      _ ≤ _ := by
        rw [pow_two, ← one_div t]
        exact mul_le_mul_of_nonneg_left (hb 1 t zero_le_one ht').2 (by positivity)
  have hE (a t : ℝ) (ha : 0 ≤ a) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      |F a t| ≤ (1 - Real.exp (-1))⁻¹ * F 1 t := by
    have hpos : 0 < 1 - Real.exp (-1 : ℝ) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have he (b : ℝ) : F b t = t⁻¹ * Real.exp (-1 / t) * (1 - Real.exp (-b / t)) := by
      unfold F
      rw [show -(1 + b) / t = -1 / t + -b / t by ring, Real.exp_add]
      ring
    have ht0 : 0 < t := ht.1
    have hh : 1 - Real.exp (-1) ≤ 1 - Real.exp (-1 / t) := by
      apply sub_le_sub_left
      apply Real.exp_le_exp.mpr
      exact (div_le_iff₀ ht0).mpr (by linarith [ht.2])
    rw [he, he, abs_of_nonneg
      (mul_nonneg (by positivity) (hb a t ha ht0).1)]
    calc
      _ ≤ t⁻¹ * Real.exp (-1 / t) := mul_le_of_le_one_right (by positivity)
        (sub_le_self _ (Real.exp_nonneg _))
      _ = (1 - Real.exp (-1))⁻¹ *
          (t⁻¹ * Real.exp (-1 / t) * (1 - Real.exp (-1))) := by
        field_simp
      _ ≤ _ := by gcongr
  have hI : IntegrableOn (fun t : ℝ => t⁻¹ ^ 2) (Set.Ioi (1 : ℝ)) := by
    simpa [Real.rpow_neg, Real.rpow_two, inv_pow] using
      (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (by norm_num : (0 : ℝ) < 1))
  have hIoc : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun _ h => h.1
  have hIoi : Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 := fun _ h => zero_lt_one.trans h
  have hupper : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (by norm_num)
  have hdis : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  have hcoeff : 0 ≤ (1 - Real.exp (-1 : ℝ))⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
  refine ⟨(∫ t in Set.Ioi (1 : ℝ), t⁻¹ ^ 2) +
    ∫ t in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-1))⁻¹ * ‖F 1 t‖,
    add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
      (integral_nonneg (fun _ => mul_nonneg hcoeff (norm_nonneg _))),
    fun a ha => ?_⟩
  have hsum := setIntegral_union (μ := volume) (f := F a) hdis measurableSet_Ioi
    ((hF a ha).mono_set hIoc) ((hF a ha).mono_set hIoi)
  rw [hupper, hval a ha] at hsum
  rw [hsum]
  have he :
      (∫ t in Set.Ioi (1 : ℝ), J a t) -
        ((∫ t in Set.Ioc (0 : ℝ) 1, F a t) + ∫ t in Set.Ioi (1 : ℝ), F a t) =
      (∫ t in Set.Ioi (1 : ℝ), (J a t - F a t)) -
        ∫ t in Set.Ioc (0 : ℝ) 1, F a t := by
    rw [integral_sub (hJ a ha) ((hF a ha).mono_set hIoi)]
    ring
  rw [show (fun t : ℝ => t⁻¹ * (1 - Real.exp (-a / t))) = J a from rfl, he]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono_ae ((hJ a ha).sub ((hF a ha).mono_set hIoi)).norm hI
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hdiff a t ha ht
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono_ae ((hF a ha).mono_set hIoc).norm
      (((hF 1 zero_le_one).mono_set hIoc).norm.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hh := hE a t ha ht
    exact hh.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hcoeff)

private theorem gaussianLog_asymptotic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Plane,
      |(∫ q : Plane, (1 - Real.cos (inner ℝ q z)) * Real.exp (-‖q‖ ^ 2) / ‖q‖ ^ 2) -
        2 * Real.pi * Real.log (2 + ‖z‖)| ≤ C := by
  obtain ⟨C, hC, h⟩ := gaussianTime_log_uniform
  refine ⟨Real.pi * (C + Real.log 8), by positivity, fun z => ?_⟩
  rw [gaussianLogKernel_integral]
  let a := ‖z‖ ^ 2 / 4
  let l := Real.log (2 + ‖z‖)
  have hlog : |Real.log (1 + a) - 2 * l| ≤ Real.log 8 := by
    have h₁ : 1 + a ≤ (2 + ‖z‖) ^ 2 := by dsimp [a]; nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
    have h₂ : (2 + ‖z‖) ^ 2 ≤ 8 * (1 + a) := by dsimp [a]; nlinarith [sq_nonneg (‖z‖ - 2)]
    have hl : Real.log ((2 + ‖z‖) ^ 2) = 2 * l := by
      rw [pow_two, Real.log_mul (by positivity) (by positivity)]
      ring
    have hA := Real.log_le_log (by dsimp [a]; positivity) h₁
    have hB := Real.log_le_log (by positivity) h₂
    rw [hl, Real.log_mul (by norm_num) (by dsimp [a]; positivity)] at hB
    rw [hl] at hA
    exact abs_le.mpr ⟨by linarith, by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8)]⟩
  let J := ∫ t in Set.Ioi (1 : ℝ), t⁻¹ * (1 - Real.exp (-a / t))
  change |Real.pi * J - 2 * Real.pi * l| ≤ _
  rw [show Real.pi * J - 2 * Real.pi * l =
    Real.pi * ((J - Real.log (1 + a)) + (Real.log (1 + a) - 2 * l)) by ring,
    abs_mul, abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (h a (by dsimp [a]; positivity)) hlog)) Real.pi_pos.le

private theorem integral_anisotropic_comp (AD : Plane ≃ₗ[ℝ] Plane) (f : Plane → ℝ) :
    (∫ p, f (AD p)) = |LinearMap.det AD.toLinearMap|⁻¹ * ∫ q, f q := by
  have hdet : LinearMap.det AD.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have h := AD.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map
    (μ := volume) f
  change (∫ x, f x ∂ Measure.map AD.toLinearMap volume) = (∫ x, f (AD x)) at h
  rw [← h, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, smul_eq_mul]

private theorem inner_anisotropic_inverseTranspose (AD Ld : Plane ≃ₗ[ℝ] Plane)
    (hLd : HmsosInverseTranspose AD Ld) (q x : Plane) :
    inner ℝ q (Ld x) = inner ℝ (AD.symm q) x := by
  have hq : q = ∑ i : Fin 2, q i • (PiLp.single 2 i 1 : Plane) := by
    let b := PiLp.basisFun 2 ℝ (Fin 2)
    simpa only [b, PiLp.basisFun_repr, PiLp.basisFun_apply] using (b.sum_repr q).symm
  have hAD (j : Fin 2) : AD.symm q j = ∑ i : Fin 2, q i * AD.symm (PiLp.single 2 i 1) j := by
    conv_lhs => rw [hq]
    simp [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply]
  change (∑ i : Fin 2, inner ℝ (q i) (Ld x i)) = ∑ j : Fin 2, inner ℝ (AD.symm q j) (x j)
  unfold HmsosInverseTranspose at hLd
  simp only [Real.inner_apply, hLd, hAD]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem gaussianCutoff_integrable (E : Set Plane) (hE : MeasurableSet E)
    (hEvol : volume E ≠ ⊤) (hE₀ : ∃ r > 0, Metric.ball 0 r ⊆ E) :
    Integrable (fun q => ((E.indicator (fun _ => (1 : ℝ)) q) - Real.exp (-‖q‖ ^ 2)) / ‖q‖ ^ 2) := by
  obtain ⟨r, hr, hrE⟩ := hE₀
  let D (q : Plane) : ℝ := (E.indicator (fun _ => 1) q - Real.exp (-‖q‖ ^ 2)) / ‖q‖ ^ 2
  have hm : Measurable D := by
    unfold D
    exact ((measurable_const.indicator hE).sub
      (Real.measurable_exp.comp (by fun_prop))).div (by fun_prop)
  have hball : IntegrableOn D (Metric.ball 0 r) := by
    apply (integrableOn_const (C := (1 : ℝ)) (measure_ball_lt_top (μ := volume)).ne).mono'
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with q hq
    have hnon : 0 ≤ 1 - Real.exp (-‖q‖ ^ 2) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
    rw [show D q = (1 - Real.exp (-‖q‖ ^ 2)) / ‖q‖ ^ 2 by simp [D, hrE hq],
      Real.norm_of_nonneg (div_nonneg hnon (sq_nonneg _))]
    by_cases hq₀ : q = 0
    · simp [hq₀]
    apply (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hq₀))).mpr
    linarith [Real.add_one_le_exp (-‖q‖ ^ 2)]
  have hEc : Integrable (E.indicator (fun _ : Plane => (1 : ℝ))) :=
    (integrableOn_const hEvol).integrable_indicator hE
  have hout : IntegrableOn D (Metric.ball (0 : Plane) r)ᶜ := by
    apply (((hEc.norm.add (exp_neg_gaussian_integrable 1 zero_lt_one).norm).const_mul
      (r ^ 2)⁻¹).integrableOn).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with q hq
    have hqr : r ≤ ‖q‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hq
    have hdiv : (‖q‖ ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hr) ((sq_le_sq₀ hr.le (norm_nonneg _)).mpr hqr)
    change ‖((E.indicator (fun _ => (1 : ℝ)) q) - Real.exp (-‖q‖ ^ 2)) / ‖q‖ ^ 2‖ ≤
      (r ^ 2)⁻¹ * (‖E.indicator (fun _ => (1 : ℝ)) q‖ + ‖Real.exp (-1 * ‖q‖ ^ 2)‖)
    rw [neg_mul, one_mul, norm_div, Real.norm_of_nonneg (sq_nonneg _), div_eq_mul_inv,
      mul_comm (r ^ 2)⁻¹]
    exact mul_le_mul (norm_sub_le _ _) hdiv (inv_nonneg.mpr (sq_nonneg _))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : Plane) r)]
  exact hball.union hout

private theorem cutoffLog_asymptotic (E : Set Plane) (hE : MeasurableSet E)
    (hEvol : volume E ≠ ⊤) (hE₀ : ∃ r > 0, Metric.ball 0 r ⊆ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Plane,
      IntegrableOn (fun q => (1 - Real.cos (inner ℝ q z)) / ‖q‖ ^ 2) E ∧
      |(∫ q in E, (1 - Real.cos (inner ℝ q z)) / ‖q‖ ^ 2) -
        2 * Real.pi * Real.log (2 + ‖z‖)| ≤ C := by
  obtain ⟨C, hC, h⟩ := gaussianLog_asymptotic
  let D (q : Plane) : ℝ :=
    (E.indicator (fun _ => 1) q - Real.exp (-‖q‖ ^ 2)) / ‖q‖ ^ 2
  have hD : Integrable D := gaussianCutoff_integrable E hE hEvol hE₀
  refine ⟨C + 2 * ∫ q, ‖D q‖, by positivity, fun z => ?_⟩
  let W (q : Plane) := 1 - Real.cos (inner ℝ q z)
  have hW : Continuous W := by unfold W; fun_prop
  have hW₀ (q : Plane) : 0 ≤ W q := sub_nonneg.mpr (Real.cos_le_one _)
  have hW₂ (q : Plane) : ‖W q‖ ≤ 2 := by
    rw [Real.norm_of_nonneg (hW₀ q)]
    dsimp [W]
    linarith [Real.neg_one_le_cos (inner ℝ q z)]
  have hWD := hD.bdd_mul hW.aestronglyMeasurable (ae_of_all _ hW₂)
  have hG : Integrable (fun q => W q * Real.exp (-‖q‖ ^ 2) / ‖q‖ ^ 2) := by
    apply ((exp_neg_gaussian_integrable 1 zero_lt_one).const_mul (‖z‖ ^ 2 / 2)).mono'
      (by apply Measurable.aestronglyMeasurable; unfold W; fun_prop)
    apply ae_of_all _
    intro q
    simp only [neg_mul, one_mul]
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (by unfold W; linarith [Real.cos_le_one (inner ℝ q z)])
          (Real.exp_nonneg _)) (sq_nonneg ‖q‖))]
    by_cases hq : q = 0
    · simp [hq]
      positivity
    apply (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hq))).2
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (one_sub_cos_inner_le q z) (Real.exp_nonneg _)
  have hsplit : E.indicator (fun q => W q / ‖q‖ ^ 2) =
      fun q => W q * Real.exp (-‖q‖ ^ 2) / ‖q‖ ^ 2 + W q * D q := by
    funext q
    by_cases hq : q ∈ E <;> simp [D, hq, div_eq_mul_inv] <;> ring
  have hI : IntegrableOn (fun q => W q / ‖q‖ ^ 2) E := by
    rw [← integrable_indicator_iff hE, hsplit]
    exact hG.add hWD
  refine ⟨hI, ?_⟩
  change |(∫ q in E, W q / ‖q‖ ^ 2) - _| ≤ _
  rw [← integral_indicator hE, hsplit, integral_add hG hWD, add_sub_right_comm]
  apply (abs_add_le _ _).trans
  refine add_le_add (h z) ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae hWD.norm (hD.norm.const_mul _)
  exact ae_of_all _ fun q => by
    change ‖W q * D q‖ ≤ 2 * ‖D q‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hW₂ q) (norm_nonneg _)

/-- Statement (eq. (5.81) [`eq:logarithmic-height-variance`]; the proof of Corollary 5.57 [`cor:height-covariance-limit`], conditional).
The spectral hypothesis fixes the amplitude and matrix and the pin
identifies each site value with its increment from the origin. The
conclusion has one finite error bound valid for every lattice site.

Logarithmic variance of the same centered pinned lattice law, with
the exact inverse-transpose norm and coefficient (a_*/(pi|det A_D|)).
The Gaussian cutoff is used only to evaluate the leading integral.
See eq. (5.81) [`eq:logarithmic-height-variance`]; the proof of Corollary 5.57 [`cor:height-covariance-limit`]. -/
theorem coefficientRgLogHeightVariance_of_measurable_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD Ld : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hm : Measurable density) (hLd : HmsosInverseTranspose AD Ld)
    (hpin : ∀ᵐ h ∂(μ : Measure Height), coefficientRgCenteredHeight μ 0 h = 0) :
    CoefficientRgLogHeightVariance μ aStar AD Ld := by
  obtain ⟨r, B, hr, _, hB, hvar⟩ :=
    centeredHeightIncrementVariance_leadingError_of_scalarSpectralDensity hs hm
  let E := AD.symm ⁻¹' Metric.ball (0 : Plane) r
  have hEopen : IsOpen E := Metric.isOpen_ball.preimage AD.symm.toContinuousLinearEquiv.continuous
  have hE₀ : (0 : Plane) ∈ E := by simp [E, hr]
  have hEvol : volume E ≠ ⊤ := by
    have hK : IsCompact (AD '' Metric.closedBall (0 : Plane) r) :=
      (isCompact_closedBall _ _).image AD.toContinuousLinearEquiv.continuous
    apply ne_of_lt ((measure_mono (s := E) (t := AD '' Metric.closedBall (0 : Plane) r) ?_).trans_lt
      hK.measure_lt_top)
    intro q hq
    exact ⟨AD.symm q, Metric.ball_subset_closedBall hq, AD.apply_symm_apply q⟩
  obtain ⟨C, hC, hc⟩ := cutoffLog_asymptotic E hEopen.measurableSet hEvol
    (Metric.isOpen_iff.mp hEopen 0 hE₀)
  let d := |LinearMap.det AD.toLinearMap|
  have hd : 0 < d := by
    apply abs_pos.mpr
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  let K := 2 * aStar / d / (2 * Real.pi) ^ 2
  have hK : 0 ≤ K := by
    exact div_nonneg (div_nonneg (mul_nonneg (by norm_num) hs.amplitude_pos.le) hd.le) (sq_nonneg _)
  have hcoeff : K * (2 * Real.pi) = aStar / (Real.pi * d) := by
    dsimp [K]
    field_simp [Real.pi_ne_zero, hd.ne']
  refine ⟨B + K * C + 1, by positivity, fun x => ?_⟩
  let v : Plane := WithLp.toLp 2 (fun i => if i = 0 then (x.1 : ℝ) else (x.2 : ℝ))
  have hv (p : Plane) : inner ℝ p v = heightTestAngle p x := by
    simp [v, heightTestAngle, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  let I (q : Plane) := (1 - Real.cos (inner ℝ q (Ld v))) / ‖q‖ ^ 2
  have hchange :
      (∫ p in Metric.ball (0 : Plane) r, 2 * (1 - Real.cos (heightTestAngle p x)) *
        (aStar / ‖AD p‖ ^ 2)) / (2 * Real.pi) ^ 2 = K * ∫ q in E, I q := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator hEopen.measurableSet]
    have he (p : Plane) : (Metric.ball (0 : Plane) r).indicator
        (fun q => 2 * (1 - Real.cos (heightTestAngle q x)) * (aStar / ‖AD q‖ ^ 2)) p =
        (2 * aStar) * (E.indicator I (AD p)) := by
      have hp : AD p ∈ E ↔ p ∈ Metric.ball (0 : Plane) r := by simp [E]
      by_cases hp' : p ∈ Metric.ball (0 : Plane) r
      · rw [Set.indicator_of_mem hp', Set.indicator_of_mem (hp.mpr hp')]
        dsimp [I]
        rw [inner_anisotropic_inverseTranspose AD Ld hLd, AD.symm_apply_apply, hv]
        ring
      · simp [Set.indicator_of_notMem hp', Set.indicator_of_notMem (mt hp.mp hp')]
    simp_rw [he]
    rw [integral_const_mul, integral_anisotropic_comp]
    dsimp [K, d]
    ring
  have hi := (centeredHeightIncrementVariance_of_scalarSpectralDensity hs.identity x).1
  have hae : (fun h => (coefficientRgCenteredHeight μ x h -
      coefficientRgCenteredHeight μ 0 h) ^ 2) =ᵐ[(μ : Measure Height)]
      fun h => (coefficientRgCenteredHeight μ x h) ^ 2 := by
    filter_upwards [hpin] with h hh
    rw [hh, sub_zero]
  refine ⟨hi.congr hae, ?_⟩
  have hv₁ := hvar x
  rw [integral_congr_ae hae, hchange] at hv₁
  have hv₂ := (hc (Ld v)).2
  have hv₃ :
      |K * (∫ q in E, I q) - (aStar / (Real.pi * d)) * Real.log (2 + ‖Ld v‖)| ≤ K * C := by
    rw [← hcoeff, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left hv₂ hK
  change |(∫ h, (coefficientRgCenteredHeight μ x h) ^ 2 ∂(μ : Measure Height)) -
    (aStar / (Real.pi * d)) * Real.log (2 + ‖Ld v‖)| ≤ _
  exact (abs_sub_le _ (K * ∫ q in E, I q) _).trans
    ((add_le_add hv₁ hv₃).trans (le_add_of_nonneg_right zero_le_one))

/-- The adjoint of the inverse dispersion is the exact inverse transpose
used by both the lattice logarithm and the smooth covariance. -/
theorem exists_hmsosInverseTranspose (AD : Plane ≃ₗ[ℝ] Plane) :
    ∃ Ld : Plane ≃ₗ[ℝ] Plane, HmsosInverseTranspose AD Ld := by
  let L := LinearMap.adjoint AD.symm.toLinearMap
  let R := LinearMap.adjoint AD.toLinearMap
  have h₁ : L.comp R = LinearMap.id := by
    change (LinearMap.adjoint AD.symm.toLinearMap).comp AD.toLinearMap.adjoint = _
    rw [← LinearMap.adjoint_comp]
    have h : AD.toLinearMap.comp AD.symm.toLinearMap = LinearMap.id := by
      ext x
      simp
    rw [h, LinearMap.adjoint_id]
  have h₂ : R.comp L = LinearMap.id := by
    change (LinearMap.adjoint AD.toLinearMap).comp AD.symm.toLinearMap.adjoint = _
    rw [← LinearMap.adjoint_comp]
    have h : AD.symm.toLinearMap.comp AD.toLinearMap = LinearMap.id := by
      ext x
      simp
    rw [h, LinearMap.adjoint_id]
  refine ⟨LinearEquiv.ofLinearMap L R h₁ h₂, fun x i => ?_⟩
  change L x i = _
  calc
    L x i = inner ℝ (PiLp.single 2 i (1 : ℝ) : Plane) (L x) := by
      simpa only [conj_trivial, one_mul] using (EuclideanSpace.inner_single_left i (1 : ℝ) (L x)).symm
    _ = inner ℝ (AD.symm (PiLp.single 2 i 1)) x :=
      LinearMap.adjoint_inner_right AD.symm.toLinearMap _ _
    _ = _ := by simp only [PiLp.inner_apply, Real.inner_apply]

/-- The two moment conclusions with one inverse transpose, selected from
the input matrix. All parameters other than the inverse transpose are the
parameters of the given scalar identity. -/
theorem coefficientRgHeightMoments_of_measurable_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hm : Measurable density)
    (hpin : ∀ᵐ h ∂(μ : Measure Height), coefficientRgCenteredHeight μ 0 h = 0) :
    ∃ Ld : Plane ≃ₗ[ℝ] Plane, HmsosInverseTranspose AD Ld ∧
      CoefficientRgLogHeightVariance μ aStar AD Ld ∧
      HmsosDiagonalCovarianceParameters μ aStar AD Ld := by
  obtain ⟨Ld, hLd⟩ := exists_hmsosInverseTranspose AD
  exact ⟨Ld, hLd, coefficientRgLogHeightVariance_of_measurable_scalarSpectralDensity hs hm hLd hpin,
    hmsosDiagonalCovarianceParameters_of_measurable_scalarSpectralDensity hs hm hLd⟩

end
end TiltedIsing.Impl.Height
end
