-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionContinuity
public import TiltedIsing.Impl.RG.DressedDispersionShellFamily
public import TiltedIsing.Impl.RG.InfraredCovarianceFourier

import Mathlib.Tactic

/-!
# Source-side ingredients for fixed-spatial continuity

This module derives controls from the bare source family. It does not assume multiplier
continuity or covariance envelopes (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

/-! ### Gevrey stability for the moving linear charts -/

/-- A Gevrey-two symbol remains Gevrey-two after precomposition by a continuous linear map.
The derivative radius is enlarged by `‖L‖+1` so it remains positive even when `L=0`. -/
theorem isGevreyTwo_comp_linearMap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (hf : IsGevreyTwo f)
    (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    IsGevreyTwo (fun q => f (L q)) := by
  rcases hf with ⟨hfSmooth, ⟨C, R, hC, hR, hbound⟩⟩
  let R' : ℝ := R * (‖L‖ + 1)
  have hR' : 0 < R' := by dsimp [R']; positivity
  refine ⟨ContDiff.comp_continuousLinearMap (f := f) (g := L) hfSmooth,
    ⟨C, R', hC, hR', ?_⟩⟩
  intro n q
  have hfN : ContDiff ℝ (n : ℕ∞ω) f := hfSmooth.of_le (by simp)
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
    (f := f) (i := n) L hfN q (show (n : ℕ∞ω) ≤ (n : ℕ∞ω) by rfl)
  have hnormComp :
      ‖iteratedFDeriv ℝ n (f ∘ L) q‖ ≤
        ‖iteratedFDeriv ℝ n f (L q)‖ * ‖L‖ ^ n := by
    rw [hcomp]
    calc
      _ ≤ ‖iteratedFDeriv ℝ n f (L q)‖ * ∏ _i : Fin n, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = _ := by simp
  have hraw := hbound n (L q)
  have hpow : R ^ n * ‖L‖ ^ n ≤ (R * (‖L‖ + 1)) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg L]) n
  have hcompfun : f ∘ L = fun x => f (L x) := rfl
  rw [← hcompfun]
  calc
    ‖iteratedFDeriv ℝ n (f ∘ L) q‖ ≤
        ‖iteratedFDeriv ℝ n f (L q)‖ * ‖L‖ ^ n := hnormComp
    _ ≤ (C * R ^ n * (Nat.factorial n : ℝ) ^ 2) * ‖L‖ ^ n :=
      mul_le_mul_of_nonneg_right hraw (by positivity)
    _ = C * (R ^ n * ‖L‖ ^ n) * (Nat.factorial n : ℝ) ^ 2 := by ring
    _ ≤ C * (R * (‖L‖ + 1)) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hC.le) (sq_nonneg _)
    _ = C * R' ^ n * (Nat.factorial n : ℝ) ^ 2 := by simp [R']

/-- Gevrey bounds for a parameterized family with one pair of constants shared by every
parameter value. -/
def UniformGevreyTwoFamily (ι : Type*) (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ι → ℝ × ℝ → F) : Prop :=
  ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
    (∀ i, ContDiff ℝ ∞ (f i)) ∧
    (∀ i n q,
      ‖iteratedFDeriv ℝ n (f i) q‖ ≤ C * R ^ n * (Nat.factorial n : ℝ) ^ 2)

/-- Uniform Gevrey closure under a family of linear precompositions whose operator norms have
one common bound. -/
theorem uniformGevreyTwo_comp_linearMap {ι : Type*} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (hf : IsGevreyTwo f)
    (L : ι → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (T : ℝ)
    (hT : 0 ≤ T) (hL : ∀ i, ‖L i‖ ≤ T) :
    UniformGevreyTwoFamily ι F (fun i q => f (L i q)) := by
  rcases hf with ⟨hfSmooth, ⟨C, R, hC, hR, hbound⟩⟩
  let R' : ℝ := R * (T + 1)
  have hR' : 0 < R' := by dsimp [R']; positivity
  refine ⟨C, R', hC, hR', ?_, ?_⟩
  · intro i
    exact ContDiff.comp_continuousLinearMap (f := f) (g := L i) hfSmooth
  · intro i n q
    have hfN : ContDiff ℝ (n : ℕ∞ω) f := hfSmooth.of_le (by simp)
    have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
      (f := f) (i := n) (L i) hfN q (show (n : ℕ∞ω) ≤ (n : ℕ∞ω) by rfl)
    have hnormComp :
        ‖iteratedFDeriv ℝ n (f ∘ L i) q‖ ≤
          ‖iteratedFDeriv ℝ n f (L i q)‖ * ‖L i‖ ^ n := by
      rw [hcomp]
      calc
        _ ≤ ‖iteratedFDeriv ℝ n f (L i q)‖ * ∏ _k : Fin n, ‖L i‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ = _ := by simp
    have hpow : R ^ n * ‖L i‖ ^ n ≤ (R * (T + 1)) ^ n := by
      calc
        R ^ n * ‖L i‖ ^ n = (R * ‖L i‖) ^ n := by rw [mul_pow]
        _ ≤ (R * (T + 1)) ^ n := by
          apply pow_le_pow_left₀ (by positivity)
          exact mul_le_mul_of_nonneg_left
            (by linarith [hL i]) (le_of_lt hR)
    have hcompfun : f ∘ L i = fun x => f (L i x) := rfl
    change ‖iteratedFDeriv ℝ n (fun x => f (L i x)) q‖ ≤
      C * R' ^ n * (Nat.factorial n : ℝ) ^ 2
    rw [← hcompfun]
    calc
      ‖iteratedFDeriv ℝ n (f ∘ L i) q‖ ≤
          ‖iteratedFDeriv ℝ n f (L i q)‖ * ‖L i‖ ^ n := hnormComp
      _ ≤ (C * R ^ n * (Nat.factorial n : ℝ) ^ 2) * ‖L i‖ ^ n :=
        mul_le_mul_of_nonneg_right (hbound n (L i q)) (by positivity)
      _ = C * (R ^ n * ‖L i‖ ^ n) * (Nat.factorial n : ℝ) ^ 2 := by ring
      _ ≤ C * (R * (T + 1)) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hC.le) (sq_nonneg _)
      _ = C * R' ^ n * (Nat.factorial n : ℝ) ^ 2 := by simp [R']

/-- The matrix action used by the adapted cutoff as a continuous linear map. -/
noncomputable def dressedChartMatrixApplyCLM
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (((M 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      ((M 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (((M 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      ((M 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem dressedChartMatrixApplyCLM_apply
    (M : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ × ℝ) :
    dressedChartMatrixApplyCLM M q = dressedChartMatrixApply M q := by
  ext <;> simp [dressedChartMatrixApplyCLM, dressedChartMatrixApply,
    Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]

/-- Entrywise bounds on a two-by-two matrix give the common operator norm bound needed for
Gevrey control of every chart cutoff (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem dressedChartMatrixApplyCLM_opNorm_le
    (M : Matrix (Fin 2) (Fin 2) ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hentry : ∀ i j, |M i j| ≤ K) :
    ‖dressedChartMatrixApplyCLM M‖ ≤ 2 * K := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro q
  have hq₁ : |q.1| ≤ ‖q‖ := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using
      (le_max_left |q.1| |q.2| : |q.1| ≤ max |q.1| |q.2|)
  have hq₂ : |q.2| ≤ ‖q‖ := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using
      (le_max_right |q.1| |q.2| : |q.2| ≤ max |q.1| |q.2|)
  have hrow : ∀ i : Fin 2,
      |M i 0 * q.1 + M i 1 * q.2| ≤ 2 * K * ‖q‖ := by
    intro i
    have hleft := mul_le_mul (hentry i 0) hq₁ (abs_nonneg q.1) hK
    have hright := mul_le_mul (hentry i 1) hq₂ (abs_nonneg q.2) hK
    calc
      |M i 0 * q.1 + M i 1 * q.2| ≤
          |M i 0 * q.1| + |M i 1 * q.2| := abs_add_le _ _
      _ = |M i 0| * |q.1| + |M i 1| * |q.2| := by rw [abs_mul, abs_mul]
      _ ≤ K * ‖q‖ + K * ‖q‖ := add_le_add hleft hright
      _ = 2 * K * ‖q‖ := by ring
  rw [dressedChartMatrixApplyCLM_apply]
  simpa [dressedChartMatrixApply, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail,
    Prod.norm_def, Real.norm_eq_abs] using max_le_iff.mpr ⟨hrow 0, hrow 1⟩

/-- Composition of the coordinate matrix actions agrees with matrix multiplication. -/
theorem dressedChartMatrixApply_mul
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ × ℝ) :
    dressedChartMatrixApply A (dressedChartMatrixApply B q) =
      dressedChartMatrixApply (A * B) q := by
  let v : Fin 2 → ℝ := ![q.1, q.2]
  have hvec : ![(B.mulVec v) 0, (B.mulVec v) 1] = B.mulVec v := by
    funext i
    fin_cases i <;> simp
  ext i
  · change (A.mulVec ![(B.mulVec v) 0, (B.mulVec v) 1]) 0 = ((A * B).mulVec v) 0
    rw [hvec, Matrix.mulVec_mulVec]
  · change (A.mulVec ![(B.mulVec v) 0, (B.mulVec v) 1]) 1 = ((A * B).mulVec v) 1
    rw [hvec, Matrix.mulVec_mulVec]

private theorem momentumNorm_le_two_prodNorm_source (q : ℝ × ℝ) :
    momentumNorm q ≤ 2 * ‖q‖ := by
  have hq₁ : |q.1| ≤ ‖q‖ := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using
      (le_max_left |q.1| |q.2| : |q.1| ≤ max |q.1| |q.2|)
  have hq₂ : |q.2| ≤ ‖q‖ := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using
      (le_max_right |q.1| |q.2| : |q.2| ≤ max |q.1| |q.2|)
  have hq₁sq : (|q.1|) ^ 2 ≤ ‖q‖ ^ 2 := by
    exact (sq_le_sq₀ (abs_nonneg q.1) (norm_nonneg q)).2 hq₁
  have hq₂sq : (|q.2|) ^ 2 ≤ ‖q‖ ^ 2 := by
    exact (sq_le_sq₀ (abs_nonneg q.2) (norm_nonneg q)).2 hq₂
  have hsum : q.1 ^ 2 + q.2 ^ 2 ≤ (2 * ‖q‖) ^ 2 := by
    have hsum' : (|q.1|) ^ 2 + (|q.2|) ^ 2 ≤ 2 * ‖q‖ ^ 2 := by
      nlinarith [hq₁sq, hq₂sq]
    simpa [sq_abs] using (le_trans hsum' (by nlinarith [sq_nonneg (‖q‖ - 0)] :
      2 * ‖q‖ ^ 2 ≤ (2 * ‖q‖) ^ 2))
  unfold momentumNorm
  calc
    Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ Real.sqrt ((2 * ‖q‖) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 * ‖q‖ := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]; positivity

private theorem prodNorm_le_momentumNorm_source (q : ℝ × ℝ) :
    ‖q‖ ≤ momentumNorm q := by
  have hq₁ : |q.1| ≤ momentumNorm q := by
    have hsq : q.1 ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 := by nlinarith [sq_nonneg q.2]
    unfold momentumNorm
    calc
      |q.1| = Real.sqrt (q.1 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := Real.sqrt_le_sqrt hsq
  have hq₂ : |q.2| ≤ momentumNorm q := by
    have hsq : q.2 ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 := by nlinarith [sq_nonneg q.1]
    unfold momentumNorm
    calc
      |q.2| = Real.sqrt (q.2 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := Real.sqrt_le_sqrt hsq
  simpa [Prod.norm_def, Real.norm_eq_abs] using max_le_iff.mpr ⟨hq₁, hq₂⟩

/-- At every fixed source parameter, the adapted radial cutoff is Gevrey two because it is the
bare Gevrey cutoff precomposed with its real linear chart map (§5.4.3 [`sec:physical-matching`]). -/
theorem dressedDispersionFamilyAdaptedCutoff_isGevreyTwo
    (F : DressedDispersionSourceData) (s₀ : {x : ℝ // 0 < x})
    (y : PhysicalChartParameter) :
    IsGevreyTwo (dressedDispersionFamilyAdaptedCutoff F.chart s₀ y) := by
  let M := dressedDispersionFamilyCoordinateMatrix F.chart s₀ y
  let L := (s₀.1⁻¹ : ℝ) • dressedChartMatrixApplyCLM M
  have hcomp := isGevreyTwo_comp_linearMap F.chart.chi F.cutoffGevreyTwo L
  unfold dressedDispersionFamilyAdaptedCutoff
  convert hcomp using 1
  funext q
  have hL : L q =
      ((dressedChartMatrixApply M q).1 / s₀.1,
        (dressedChartMatrixApply M q).2 / s₀.1) := by
    change (s₀.1⁻¹ : ℝ) • dressedChartMatrixApplyCLM M q = _
    rw [dressedChartMatrixApplyCLM_apply]
    ext <;> simp [L, div_eq_mul_inv, smul_eq_mul] <;> ring
  simp [dressedDispersionFamilyAdaptedCutoff, M, dressedChartMatrixApplyCLM_apply, hL]

/-- The source radial profile takes values in `[0,1]`: it is one on the unit ball, zero outside
the radius-two ball, and radially nonincreasing (§5.4.1 [`sec:infrared-scales`]). -/
theorem dressedDispersionSourceData_cutoff_bounds (F : DressedDispersionSourceData)
    (q : ℝ × ℝ) : 0 ≤ F.chart.chi q ∧ F.chart.chi q ≤ 1 := by
  constructor
  · by_cases hq : momentumNorm q ≤ 1
    · simpa [F.chart.chi_one q hq]
    · have hq' : 1 < momentumNorm q := lt_of_not_ge hq
      by_cases hq2 : 2 ≤ momentumNorm q
      · simpa [F.chart.chi_zero q hq2]
      · have hq2' : momentumNorm q < 2 := lt_of_not_ge hq2
        have hzero : F.chart.chi (2, 0) = 0 := by
          apply F.chart.chi_zero
          norm_num [momentumNorm]
        have hnormTwo : momentumNorm (2, 0) = 2 := by
          norm_num [momentumNorm]
        have hmono := F.cutoffAntitone q (2, 0) (by
          rw [hnormTwo]
          exact le_of_lt hq2')
        rw [hzero] at hmono
        exact hmono
  · by_cases hq : momentumNorm q ≤ 1
    · simpa [F.chart.chi_one q hq]
    · have hq' : 1 < momentumNorm q := lt_of_not_ge hq
      have hone : F.chart.chi (1, 0) = 1 := by
        apply F.chart.chi_one
        norm_num [momentumNorm]
      have hnormOne : momentumNorm (1, 0) = 1 := by
        norm_num [momentumNorm]
      have hmono := F.cutoffAntitone (1, 0) q (by
        rw [hnormOne]
        exact le_of_lt hq')
      rw [hone] at hmono
      exact hmono

/-! ### The bare dispersion as shell input -/

/-- The real-coordinate differential of the bare symbol, obtained by precomposing its simple-zero
complex differential with the real-coordinate equivalence. -/
noncomputable def dressedSourceBareDifferential
    (F : DressedDispersionSourceData) (flavor : Fin 2) :
    (ℝ × ℝ →L[ℝ] ℂ) :=
  (Classical.choose (F.chart.simpleZero flavor).differential).toContinuousLinearMap.comp
    Complex.equivRealProdCLM.symm.toContinuousLinearMap

/-- The bare periodic dispersion itself is a shell dispersion datum. This supplies the common
reference lower bounds used near the moving charts (§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def dressedDispersionSourceData_bareShellData
    (F : DressedDispersionSourceData) : ShellDispersionData := by
  let D₀ : ℝ × ℝ → ℂ := fun k => F.chart.D.μ (physicalPlaneToComplex k)
  let p₀ : Fin 2 → ℝ × ℝ := fun flavor => Complex.equivRealProd (F.chart.p flavor)
  refine
    { D := D₀
      p := p₀
      differential := dressedSourceBareDifferential F
      D_periodic := F.bareMomentumPeriodicity
      D_gevreyTwo := ?_
      p_ne := ?_
      zero := ?_
      hasDifferential := ?_
      differential_bijective := ?_ }
  · exact F.bareMomentumGevreyTwo
  · intro h
    have hcomplex : F.chart.p 0 = F.chart.p 1 := by
      apply Complex.equivRealProdCLM.injective
      simpa [p₀] using h
    have hδ := Classical.choose_spec F.chart.separation
    have hzero : momentumNorm
        (Complex.equivRealProd (F.chart.p 0 - F.chart.p 1) - (0, 0)) = 0 := by
      rw [sub_eq_zero.mpr hcomplex]
      simp [momentumNorm]
    have hbound := hδ.2 0 0
    have hbound' : Classical.choose F.chart.separation ≤
        momentumNorm (Complex.equivRealProd (F.chart.p 0 - F.chart.p 1) - (0, 0)) := by
      simpa using hbound
    rw [hzero] at hbound'
    linarith [hδ.1]
  · intro flavor
    change F.chart.D.μ (physicalPlaneToComplex (Complex.equivRealProd (F.chart.p flavor))) = 0
    simp [physicalPlaneToComplex, Complex.equivRealProd]
    exact (F.chart.simpleZero flavor).value_eq_zero
  · intro flavor
    let A := Classical.choose (F.chart.simpleZero flavor).differential
    have hA := Classical.choose_spec (F.chart.simpleZero flavor).differential
    have hplane : HasFDerivAt physicalPlaneToComplex
        Complex.equivRealProdCLM.symm.toContinuousLinearMap
        (Complex.equivRealProd (F.chart.p flavor)) := by
      convert Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt using 1 <;>
        funext q <;> simp [physicalPlaneToComplex,
          Complex.equivRealProdCLM_symm_apply]
    have hcoord : physicalPlaneToComplex
        (Complex.equivRealProd (F.chart.p flavor)) = F.chart.p flavor := by
      simp [physicalPlaneToComplex, Complex.equivRealProd]
    have hA' : HasFDerivAt F.chart.D.μ A.toContinuousLinearMap
        (physicalPlaneToComplex (Complex.equivRealProd (F.chart.p flavor))) := by
      rw [hcoord]
      exact hA
    have hcomp := hA'.comp (Complex.equivRealProd (F.chart.p flavor)) hplane
    convert hcomp using 1 <;>
      simp [D₀, p₀, dressedSourceBareDifferential, A,
        physicalPlaneToComplex, Complex.equivRealProdCLM_symm_apply] <;>
      rfl
  · intro flavor
    let A := Classical.choose (F.chart.simpleZero flavor).differential
    exact A.bijective.comp Complex.equivRealProdCLM.symm.bijective

/-! ### Uniform bare simple-zero lower bounds -/

/-- A common local lower-bound pair for the two bare simple zeros, selected from the source
simple-zero data (§5.4.1 [`sec:infrared-scales`]). -/
structure DressedSourceBareLocalBounds (F : DressedDispersionSourceData) where
  radius : ℝ
  lowerConstant : ℝ
  radius_pos : 0 < radius
  lowerConstant_pos : 0 < lowerConstant
  lower : ∀ flavor q, q ∈ Metric.ball (0 : ℝ × ℝ) radius →
    lowerConstant * momentumNorm q ≤
        ‖(dressedDispersionSourceData_bareShellData F).D
          ((dressedDispersionSourceData_bareShellData F).p flavor + q)‖ ∧
      lowerConstant * momentumNorm q ≤
        ‖(dressedDispersionSourceData_bareShellData F).differential flavor q‖

theorem dressedSourceBareLocalBounds_exists (F : DressedDispersionSourceData) :
    ∃ G : DressedSourceBareLocalBounds F, True := by
  let B := dressedDispersionSourceData_bareShellData F
  obtain ⟨r₀, c₀, hr₀, hc₀, h₀⟩ := shellLocalLowerBounds_exists B 0
  obtain ⟨r₁, c₁, hr₁, hc₁, h₁⟩ := shellLocalLowerBounds_exists B 1
  let r := min r₀ r₁
  let c := min c₀ c₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hc : 0 < c := lt_min hc₀ hc₁
  refine ⟨⟨r, c, hr, hc, ?_⟩, trivial⟩
  intro flavor q hq
  fin_cases flavor
  · have hsmall : q ∈ Metric.ball (0 : ℝ × ℝ) r₀ := by
      exact Metric.mem_ball.mpr (by
        have hdist : dist q 0 < r := Metric.mem_ball.mp hq
        simpa [dist_eq_norm] using lt_of_lt_of_le hdist (min_le_left _ _))
    obtain ⟨hD, hL⟩ := h₀ q hsmall
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (momentumNorm_nonneg q)).trans hD,
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (momentumNorm_nonneg q)).trans hL⟩
  · have hsmall : q ∈ Metric.ball (0 : ℝ × ℝ) r₁ := by
      exact Metric.mem_ball.mpr (by
        have hdist : dist q 0 < r := Metric.mem_ball.mp hq
        simpa [dist_eq_norm] using lt_of_lt_of_le hdist (min_le_right _ _))
    obtain ⟨hD, hL⟩ := h₁ q hsmall
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (momentumNorm_nonneg q)).trans hD,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (momentumNorm_nonneg q)).trans hL⟩

/-- The selected common local bound for the bare reference dispersion. -/
noncomputable def dressedSourceBareLocalBounds (F : DressedDispersionSourceData) :
    DressedSourceBareLocalBounds F :=
  Classical.choose (dressedSourceBareLocalBounds_exists F)

/-! ### Uniform zero separation from the source chart -/

/-- The movement estimate of the witness (`DressedDispersionSourceWitness`; the point estimate
structure and its existence theorem live there). -/
noncomputable def dressedSourcePointEstimate (F : DressedSourceWitnessedData) :
    DressedSourcePointEstimate F.toDressedDispersionSourceData := F.witness.point

/-- The witness's positive lower bound for the bare torus separation. -/
noncomputable def dressedSourceBareZeroSeparation (F : DressedSourceWitnessedData) : ℝ :=
  F.witness.separation

theorem dressedSourceBareZeroSeparation_spec (F : DressedSourceWitnessedData) :
    0 < dressedSourceBareZeroSeparation F ∧
      ∀ m n : ℤ,
        dressedSourceBareZeroSeparation F ≤
          momentumNorm (Complex.equivRealProd (F.chart.p 0 - F.chart.p 1) -
            (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) := by
  exact ⟨F.witness.separation_pos, F.witness.separation_le⟩

/-- A smaller, source-determined scale that keeps both the inverse chart and the paired zeros
inside a common separated neighborhood. -/
noncomputable def dressedDispersionSourceSmallScale (F : DressedSourceWitnessedData) : ℝ :=
  min (min (dressedSourceContinuityEpsilon F)
      ((dressedSourcePointEstimate F).scaleBound / 2))
    (dressedSourceBareZeroSeparation F /
      (8 * ((dressedSourcePointEstimate F).pointBound + 1)))

theorem dressedDispersionSourceSmallScale_spec (F : DressedSourceWitnessedData) :
    0 < dressedDispersionSourceSmallScale F ∧
      dressedDispersionSourceSmallScale F ≤ dressedSourceContinuityEpsilon F ∧
      dressedDispersionSourceSmallScale F ≤ 1 ∧
      dressedDispersionSourceSmallScale F ≤ (dressedSourcePointEstimate F).scaleBound / 2 ∧
      dressedDispersionSourceSmallScale F ≤ dressedSourceBareZeroSeparation F /
        (8 * ((dressedSourcePointEstimate F).pointBound + 1)) := by
  let G := dressedSourcePointEstimate F
  let δ := dressedSourceBareZeroSeparation F
  have hε := dressedSourceContinuityEpsilon_spec F
  have hGη : 0 < G.scaleBound := G.scaleBound_pos
  have hδ := dressedSourceBareZeroSeparation_spec F
  have hden : 0 < 8 * (G.pointBound + 1) := by nlinarith [G.pointBound_pos]
  have hthird : 0 < δ / (8 * (G.pointBound + 1)) := div_pos hδ.1 hden
  have hsecond : 0 < G.scaleBound / 2 := by positivity
  unfold dressedDispersionSourceSmallScale
  change 0 < min (min (dressedSourceContinuityEpsilon F) (G.scaleBound / 2))
      (δ / (8 * (G.pointBound + 1))) ∧
    min (min (dressedSourceContinuityEpsilon F) (G.scaleBound / 2))
      (δ / (8 * (G.pointBound + 1))) ≤ dressedSourceContinuityEpsilon F ∧
    min (min (dressedSourceContinuityEpsilon F) (G.scaleBound / 2))
      (δ / (8 * (G.pointBound + 1))) ≤ 1 ∧
    min (min (dressedSourceContinuityEpsilon F) (G.scaleBound / 2))
      (δ / (8 * (G.pointBound + 1))) ≤ G.scaleBound / 2 ∧
    min (min (dressedSourceContinuityEpsilon F) (G.scaleBound / 2))
      (δ / (8 * (G.pointBound + 1))) ≤ δ / (8 * (G.pointBound + 1))
  refine ⟨lt_min (lt_min hε.1 hsecond) hthird,
    (min_le_left _ _).trans (min_le_left _ _), ?_, ?_, min_le_right _ _⟩
  · calc
      min (min (dressedSourceContinuityEpsilon F) (G.scaleBound / 2))
          (δ / (8 * (G.pointBound + 1))) ≤
        min (dressedSourceContinuityEpsilon F) (G.scaleBound / 2) := min_le_left _ _
      _ ≤ dressedSourceContinuityEpsilon F := min_le_left _ _
      _ ≤ 1 := hε.2.2.1
  · exact (min_le_left _ _).trans (min_le_right _ _)

/-- The source parameter family with the tightened “sufficiently small” scales selected above.
The only fields are the bare source data, the two scales, and their source smallness conditions. -/
structure DressedDispersionSourceFamilySmall where
  source : DressedSourceWitnessedData
  s₀ : {x : ℝ // 0 < x}
  bStar : ℝ
  bStar_pos : 0 < bStar
  s₀_small : s₀.1 ≤ dressedDispersionSourceSmallScale source
  bStar_small : bStar ≤ dressedDispersionSourceSmallScale source

/-- Forget the extra quantitative shrinkage and recover the ordinary source family carrier. -/
noncomputable def DressedDispersionSourceFamilySmall.toSourceFamily
    (F : DressedDispersionSourceFamilySmall) : DressedDispersionSourceFamily :=
  { source := F.source
    s₀ := F.s₀
    bStar := F.bStar
    bStar_pos := F.bStar_pos
    s₀_small := F.s₀_small.trans (dressedDispersionSourceSmallScale_spec F.source).2.1
    bStar_small := F.bStar_small.trans (dressedDispersionSourceSmallScale_spec F.source).2.1 }

/-- The moving plus zero is continuous on the tightened source parameter ball, by the smooth
local inverse branch (eq. (5.20) [`eq:physical-parameter-chart`]). -/
theorem DressedDispersionSourceFamilySmall.plusPoint_continuous
    (F : DressedDispersionSourceFamilySmall) :
    Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1 := by
  have h := dressedDispersionSourceFamily_plusPoint_continuous F.toSourceFamily
  convert h using 1 <;> rfl

/-- The paired minus zero is continuous because it is the negative of the plus zero
(§5.4.3 [`sec:physical-matching`]). -/
theorem DressedDispersionSourceFamilySmall.minusPoint_continuous
    (F : DressedDispersionSourceFamilySmall) :
    Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      -dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1 := by
  exact continuous_neg.comp F.plusPoint_continuous

/-- The parameterized adapted cutoffs have uniform Gevrey-two constants on the tightened source
parameter ball. The uniform matrix-entry bound is supplied by the proved two-zero chart bounds
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFamilySmall.adaptedCutoff_uniformGevreyTwo
    (F : DressedDispersionSourceFamilySmall) :
    UniformGevreyTwoFamily (DressedSourceParameter F.s₀.1 F.bStar) ℝ
      (fun y q => dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q) := by
  let C := dressedSourceChartControl F.source
  let M := fun y : DressedSourceParameter F.s₀.1 F.bStar =>
    dressedDispersionFamilyCoordinateMatrix F.source.chart F.s₀ y.1
  let L := fun y : DressedSourceParameter F.s₀.1 F.bStar =>
    (F.s₀.1⁻¹ : ℝ) • dressedChartMatrixApplyCLM (M y)
  let T : ℝ := 2 * C.matrixBound / F.s₀.1
  have hε := dressedDispersionSourceSmallScale_spec F.source
  have hsourceε := dressedSourceContinuityEpsilon_spec F.source
  have hs₀Chart : F.s₀.1 ≤ C.scaleBound := by
    calc
      F.s₀.1 ≤ dressedDispersionSourceSmallScale F.source := F.s₀_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hε.2.1
      _ ≤ dressedSourceChartEpsilon F.source := hsourceε.2.1
      _ = C.scaleBound := by rfl
  have hbChart : F.bStar ≤ C.scaleBound := by
    calc
      F.bStar ≤ dressedDispersionSourceSmallScale F.source := F.bStar_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hε.2.1
      _ ≤ dressedSourceChartEpsilon F.source := hsourceε.2.1
      _ = C.scaleBound := by rfl
  have hmatrixBoundPos : 0 < C.matrixBound := by
    exact (dressedSourceChartControl F.source).matrixBound_pos
  have hT : 0 ≤ T := by
    dsimp [T]
    exact div_nonneg (by positivity) F.s₀.property.le
  have hL : ∀ y, ‖L y‖ ≤ T := by
    intro y
    have hentries : ∀ i j, |M y i j| ≤ C.matrixBound := by
      intro i j
      exact (C.coordinateEntriesBound F.s₀.1 F.s₀.property hs₀Chart
        F.bStar F.bStar_pos hbChart y.1 y.2 i j)
    have hmatrix := dressedChartMatrixApplyCLM_opNorm_le (M y)
      C.matrixBound (le_of_lt hmatrixBoundPos) hentries
    have hinv : 0 ≤ F.s₀.1⁻¹ := inv_nonneg.mpr F.s₀.property.le
    calc
      ‖L y‖ = |F.s₀.1⁻¹| * ‖dressedChartMatrixApplyCLM (M y)‖ := by
        simp [L, norm_smul]
      _ = F.s₀.1⁻¹ * ‖dressedChartMatrixApplyCLM (M y)‖ := by
        rw [abs_of_nonneg hinv]
      _ ≤ F.s₀.1⁻¹ * (2 * C.matrixBound) :=
        mul_le_mul_of_nonneg_left hmatrix hinv
      _ = T := by
        dsimp [T]
        rw [div_eq_mul_inv]
        ring
  have huniform := uniformGevreyTwo_comp_linearMap F.source.chart.chi
    F.source.cutoffGevreyTwo L T hT hL
  have happly (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ) :
      L y q =
        ((dressedChartMatrixApply (M y) q).1 / F.s₀.1,
          (dressedChartMatrixApply (M y) q).2 / F.s₀.1) := by
    change (F.s₀.1⁻¹ : ℝ) • dressedChartMatrixApplyCLM (M y) q = _
    rw [dressedChartMatrixApplyCLM_apply]
    ext <;> simp [div_eq_mul_inv, smul_eq_mul] <;> ring
  have hcut (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ) :
      dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q =
        F.source.chart.chi (L y q) := by
    change F.source.chart.chi
      ((dressedChartMatrixApply (M y) q).1 / F.s₀.1,
        (dressedChartMatrixApply (M y) q).2 / F.s₀.1) = F.source.chart.chi (L y q)
    rw [← happly y q]
  unfold UniformGevreyTwoFamily at huniform ⊢
  rcases huniform with ⟨A, R, hA, hR, hsmooth, hderiv⟩
  refine ⟨A, R, hA, hR, ?_, ?_⟩
  · intro y
    have h := hsmooth y
    have hfun : (fun q => dressedDispersionFamilyAdaptedCutoff
        F.source.chart F.s₀ y.1 q) = fun q => F.source.chart.chi (L y q) := by
      funext q
      exact hcut y q
    simpa only [hfun] using h
  · intro y n q
    have h := hderiv y n q
    have hfun : (fun q => dressedDispersionFamilyAdaptedCutoff
        F.source.chart F.s₀ y.1 q) = fun q => F.source.chart.chi (L y q) := by
      funext q
      exact hcut y q
    simpa only [hfun] using h

private theorem momentumNorm_equivRealProd_source (z : ℂ) :
    momentumNorm (Complex.equivRealProd z) = ‖z‖ := by
  simp [momentumNorm, Complex.equivRealProd, Complex.norm_def, Complex.normSq, pow_two]

/-- Inside the centered fundamental chart, the torus representative is the ordinary
displacement (§5.4.3 [`sec:physical-matching`]). -/
theorem physicalTorusChartDifference_add_interior_source
    (p q : ℝ × ℝ)
    (h₁ : -Real.pi < q.1) (h₁' : q.1 < Real.pi)
    (h₂ : -Real.pi < q.2) (h₂' : q.2 < Real.pi) :
    physicalTorusChartDifference (p + q) p = q := by
  have hden : 0 < 2 * Real.pi := by positivity
  have hfloor₁ : ⌊(q.1 + Real.pi) / (2 * Real.pi)⌋ = (0 : ℤ) := by
    apply Int.floor_eq_zero_iff.mpr
    constructor
    · apply div_nonneg
      · linarith [h₁]
      · linarith
    · apply (div_lt_one hden).2
      linarith [h₁']
  have hfloor₂ : ⌊(q.2 + Real.pi) / (2 * Real.pi)⌋ = (0 : ℤ) := by
    apply Int.floor_eq_zero_iff.mpr
    constructor
    · apply div_nonneg
      · linarith [h₂]
      · linarith
    · apply (div_lt_one hden).2
      linarith [h₂']
  ext <;> simp [physicalTorusChartDifference, hfloor₁, hfloor₂] <;> ring

/-- The real coordinate map of the physical plus linearization is the chart matrix action. -/
private theorem physicalDispersionCoordinateMap_eq_chartMatrix
    (P : PhysicalDispersionSetup) (q : ℝ × ℝ) :
    physicalDispersionCoordinateMap P q =
      dressedChartMatrixApply
        (dressedChartCoordinateMatrix (physicalDispersionLinearCoefficient P)) q := by
  simp [physicalDispersionCoordinateMap, physicalDispersionLinearPlus,
    dressedChartCoordinateMatrix, dressedChartMatrixApply, Matrix.mulVec,
    Matrix.vecHead, Matrix.vecTail, Complex.mul_re, Complex.mul_im]

private theorem momentumNorm_sub_le_source (a b : ℝ × ℝ) :
    momentumNorm (a - b) ≤ momentumNorm a + momentumNorm b := by
  let ca : ℂ := (a.1 : ℂ) + a.2 * Complex.I
  let cb : ℂ := (b.1 : ℂ) + b.2 * Complex.I
  have hca : Complex.equivRealProd ca = a := by
    ext <;> simp [ca, Complex.equivRealProd]
  have hcb : Complex.equivRealProd cb = b := by
    ext <;> simp [cb, Complex.equivRealProd]
  have hsub : Complex.equivRealProd (ca - cb) = a - b := by
    ext <;> simp [ca, cb, Complex.equivRealProd, Complex.mul_re, Complex.mul_im] <;> ring
  rw [← hsub, momentumNorm_equivRealProd_source]
  have hca' : momentumNorm a = ‖ca‖ := by rw [← hca]; exact momentumNorm_equivRealProd_source ca
  have hcb' : momentumNorm b = ‖cb‖ := by rw [← hcb]; exact momentumNorm_equivRealProd_source cb
  rw [hca', hcb']
  exact norm_sub_le _ _

private theorem momentumNorm_add_le_source (a b : ℝ × ℝ) :
    momentumNorm (a + b) ≤ momentumNorm a + momentumNorm b := by
  have h := momentumNorm_sub_le_source a (-b)
  simpa [momentumNorm] using h

private theorem momentumNorm_neg_source (q : ℝ × ℝ) :
    momentumNorm (-q) = momentumNorm q := by
  simp [momentumNorm]

/-- The moving linear charts have one common positive lower bound, derived from the inverse
matrix entry bounds in the two-zero chart theorem (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFamilySmall.linearChart_uniformLowerBound
    (F : DressedDispersionSourceFamilySmall) :
    ∃ c : ℝ, 0 < c ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ q : ℝ × ℝ,
        c * momentumNorm q ≤ momentumNorm
          (dressedChartMatrixApply
            (dressedDispersionFamilyCoordinateMatrix F.source.chart F.s₀ y.1) q) := by
  let C := dressedSourceChartControl F.source
  let A := fun y : DressedSourceParameter F.s₀.1 F.bStar =>
    dressedDispersionFamilyCoordinateMatrix F.source.chart F.s₀ y.1
  let N := fun y : DressedSourceParameter F.s₀.1 F.bStar =>
    dressedChartInverseMatrix
      (dressedDispersionFamilyChartCoefficient F.source.chart F.s₀ y.1)
  let hsmall := dressedDispersionSourceSmallScale_spec F.source
  let hε := dressedSourceContinuityEpsilon_spec F.source
  have hs₀Chart : F.s₀.1 ≤ C.scaleBound := by
    calc
      F.s₀.1 ≤ dressedDispersionSourceSmallScale F.source := F.s₀_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = C.scaleBound := by rfl
  have hbChart : F.bStar ≤ C.scaleBound := by
    calc
      F.bStar ≤ dressedDispersionSourceSmallScale F.source := F.bStar_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = C.scaleBound := by rfl
  let c : ℝ := (4 * C.matrixBound)⁻¹
  have hc : 0 < c := by
    dsimp [c]
    exact inv_pos.mpr (mul_pos (by norm_num) C.matrixBound_pos)
  refine ⟨c, hc, ?_⟩
  intro y q
  have hentries : ∀ i j, |N y i j| ≤ C.matrixBound := by
    intro i j
    exact C.inverseEntriesBound F.s₀.1 F.s₀.property hs₀Chart
      F.bStar F.bStar_pos hbChart y.1 y.2 i j
  have hNop := dressedChartMatrixApplyCLM_opNorm_le (N y)
    C.matrixBound (le_of_lt C.matrixBound_pos) hentries
  have hleft : N y * A y = 1 :=
    C.inverseLeftIdentity F.s₀.1 F.s₀.property hs₀Chart
      F.bStar F.bStar_pos hbChart y.1 y.2
  have hcompose :
      dressedChartMatrixApply (N y) (dressedChartMatrixApply (A y) q) = q := by
    calc
      _ = dressedChartMatrixApply (N y * A y) q := dressedChartMatrixApply_mul _ _ _
      _ = dressedChartMatrixApply 1 q := by rw [hleft]
      _ = q := by
        simp [dressedChartMatrixApply, Matrix.mulVec, Matrix.vecHead,
          Matrix.vecTail, Matrix.one_apply]
  have hoperator := (dressedChartMatrixApplyCLM (N y)).le_opNorm
    (dressedChartMatrixApply (A y) q)
  rw [dressedChartMatrixApplyCLM_apply, hcompose] at hoperator
  have hprod : ‖q‖ ≤ 2 * C.matrixBound *
      ‖dressedChartMatrixApply (A y) q‖ := by
    calc
      ‖q‖ ≤ ‖dressedChartMatrixApplyCLM (N y)‖ *
          ‖dressedChartMatrixApply (A y) q‖ := hoperator
      _ ≤ (2 * C.matrixBound) *
          ‖dressedChartMatrixApply (A y) q‖ :=
        mul_le_mul_of_nonneg_right hNop (norm_nonneg _)
  have hmomentum : momentumNorm q ≤
      4 * C.matrixBound * momentumNorm (dressedChartMatrixApply (A y) q) := by
    calc
      momentumNorm q ≤ 2 * ‖q‖ := momentumNorm_le_two_prodNorm_source q
      _ ≤ 2 * (2 * C.matrixBound *
          ‖dressedChartMatrixApply (A y) q‖) := by gcongr
      _ = 4 * C.matrixBound * ‖dressedChartMatrixApply (A y) q‖ := by ring
      _ ≤ 4 * C.matrixBound *
          momentumNorm (dressedChartMatrixApply (A y) q) :=
        mul_le_mul_of_nonneg_left (prodNorm_le_momentumNorm_source _)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (le_of_lt C.matrixBound_pos))
  calc
    c * momentumNorm q ≤
        c * (4 * C.matrixBound *
          momentumNorm (dressedChartMatrixApply (A y) q)) :=
      mul_le_mul_of_nonneg_left hmomentum hc.le
    _ = momentumNorm (dressedChartMatrixApply (A y) q) := by
      dsimp [c]
      calc
        (4 * C.matrixBound)⁻¹ *
            (4 * C.matrixBound * momentumNorm (dressedChartMatrixApply (A y) q)) =
            ((4 * C.matrixBound)⁻¹ * (4 * C.matrixBound)) *
              momentumNorm (dressedChartMatrixApply (A y) q) := by rw [← mul_assoc]
        _ = momentumNorm (dressedChartMatrixApply (A y) q) := by
          rw [inv_mul_cancel₀ (ne_of_gt (mul_pos (by norm_num) C.matrixBound_pos))]
          simp

/-- The complex plus linearization inherits the chart's common lower bound on the whole small
parameter family (§5.4.3 [`sec:physical-matching`]). -/
theorem DressedDispersionSourceFamilySmall.plusLinear_uniformLowerBound
    (F : DressedDispersionSourceFamilySmall) :
    ∃ c : ℝ, 0 < c ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ q : ℝ × ℝ,
        c * momentumNorm q ≤
          ‖physicalDispersionLinearPlus
            (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖ := by
  obtain ⟨c, hc, hbound⟩ := F.linearChart_uniformLowerBound
  refine ⟨c, hc, ?_⟩
  intro y q
  let P := dressedDispersionSourceFamilySetup F.toSourceFamily y
  have hcoeff : physicalDispersionLinearCoefficient P =
      dressedDispersionFamilyChartCoefficient F.source.chart F.s₀ y.1 := by
    rfl
  have hcoordinates := physicalDispersionCoordinateMap_eq_chartMatrix P q
  have hchart :
      dressedChartMatrixApply
          (dressedDispersionFamilyCoordinateMatrix F.source.chart F.s₀ y.1) q =
        physicalDispersionCoordinateMap P q := by
    simpa [dressedDispersionFamilyCoordinateMatrix, hcoeff] using hcoordinates.symm
  have hnorm : momentumNorm (physicalDispersionCoordinateMap P q) =
      ‖physicalDispersionLinearPlus P q‖ := by
    change momentumNorm (Complex.equivRealProd (physicalDispersionLinearPlus P q)) = _
    exact momentumNorm_equivRealProd_source _
  calc
    c * momentumNorm q ≤
        momentumNorm (dressedChartMatrixApply
          (dressedDispersionFamilyCoordinateMatrix F.source.chart F.s₀ y.1) q) :=
      hbound y q
    _ = momentumNorm (physicalDispersionCoordinateMap P q) := by rw [hchart]
    _ = ‖physicalDispersionLinearPlus P q‖ := hnorm

private theorem dressedChartMatrixApply_one_source (q : ℝ × ℝ) :
    dressedChartMatrixApply 1 q = q := by
  simp [dressedChartMatrixApply, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail,
    Matrix.one_apply]

private theorem dressedChartMatrixApply_bijective_of_leftInverse_source
    (A N : Matrix (Fin 2) (Fin 2) ℝ) (hNA : N * A = 1) :
    Function.Bijective (fun q => dressedChartMatrixApply A q) := by
  have hAN : A * N = 1 := by
    exact (mul_eq_one_comm).mp hNA
  have hleft : ∀ q, dressedChartMatrixApply N (dressedChartMatrixApply A q) = q := by
    intro q
    calc
      dressedChartMatrixApply N (dressedChartMatrixApply A q) =
          dressedChartMatrixApply (N * A) q := dressedChartMatrixApply_mul N A q
      _ = dressedChartMatrixApply 1 q := by rw [hNA]
      _ = q := dressedChartMatrixApply_one_source q
  have hright : ∀ q, dressedChartMatrixApply A (dressedChartMatrixApply N q) = q := by
    intro q
    calc
      dressedChartMatrixApply A (dressedChartMatrixApply N q) =
          dressedChartMatrixApply (A * N) q := dressedChartMatrixApply_mul A N q
      _ = dressedChartMatrixApply 1 q := by rw [hAN]
      _ = q := dressedChartMatrixApply_one_source q
  constructor
  · intro q r h
    change dressedChartMatrixApply A q = dressedChartMatrixApply A r at h
    calc
      q = dressedChartMatrixApply N (dressedChartMatrixApply A q) := (hleft q).symm
      _ = dressedChartMatrixApply N (dressedChartMatrixApply A r) := by rw [h]
      _ = r := hleft r
  · intro q
    exact ⟨dressedChartMatrixApply N q, hright q⟩

/-- The physical plus linearization is an isomorphism for every parameter in a source family
ball. Its coordinate matrix has the inverse supplied by the two-zero chart estimate
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFamily.plusLinear_bijective
    (F : DressedDispersionSourceFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    Function.Bijective (physicalDispersionLinearPlus
      (dressedDispersionSourceFamilySetup F y)) := by
  let P := dressedDispersionSourceFamilySetup F y
  let A := dressedDispersionFamilyCoordinateMatrix F.source.chart F.s₀ y.1
  let N := dressedChartInverseMatrix
    (dressedDispersionFamilyChartCoefficient F.source.chart F.s₀ y.1)
  let C := dressedSourceChartControl F.source
  have hε := dressedSourceContinuityEpsilon_spec F.source
  have hs₀Chart : F.s₀.1 ≤ C.scaleBound := by
    calc
      F.s₀.1 ≤ dressedSourceContinuityEpsilon F.source := F.s₀_small
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = C.scaleBound := rfl
  have hbChart : F.bStar ≤ C.scaleBound := by
    calc
      F.bStar ≤ dressedSourceContinuityEpsilon F.source := F.bStar_small
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = C.scaleBound := rfl
  have hNA : N * A = 1 := C.inverseLeftIdentity F.s₀.1 F.s₀.property hs₀Chart
    F.bStar F.bStar_pos hbChart y.1 y.2
  have hmatrix := dressedChartMatrixApply_bijective_of_leftInverse_source A N hNA
  have hcoeff : physicalDispersionLinearCoefficient P =
      dressedDispersionFamilyChartCoefficient F.source.chart F.s₀ y.1 := rfl
  have hcoord (q : ℝ × ℝ) :
        Complex.equivRealProd (physicalDispersionLinearPlus P q) =
        dressedChartMatrixApply A q := by
    calc
      Complex.equivRealProd (physicalDispersionLinearPlus P q) =
          physicalDispersionCoordinateMap P q := rfl
      _ = dressedChartMatrixApply A q := by
        simpa [A, dressedDispersionFamilyCoordinateMatrix, hcoeff] using
          (physicalDispersionCoordinateMap_eq_chartMatrix P q)
  constructor
  · intro q r h
    apply hmatrix.1
    have heq := congrArg Complex.equivRealProd h
    rw [hcoord q, hcoord r] at heq
    exact heq
  · intro z
    obtain ⟨q, hq⟩ := hmatrix.2 (Complex.equivRealProd z)
    refine ⟨q, ?_⟩
    apply Complex.equivRealProdCLM.injective
    change Complex.equivRealProd (physicalDispersionLinearPlus P q) =
      Complex.equivRealProd z
    rw [hcoord q]
    exact hq

/-- The moving plus point stays within one eighth of the bare torus separation, uniformly over
the selected parameter ball. -/
theorem dressedDispersionSourceFamilySmall_pointDisplacement
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    momentumNorm (Complex.equivRealProd
      (dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1) -
        Complex.equivRealProd (F.source.chart.p 0)) ≤
      dressedSourceBareZeroSeparation F.source / 8 := by
  let G := dressedSourcePointEstimate F.source
  let ε := dressedDispersionSourceSmallScale F.source
  let δ := dressedSourceBareZeroSeparation F.source
  have hε := dressedDispersionSourceSmallScale_spec F.source
  have hscaleOne : F.s₀.1 ≤ 1 := F.s₀_small.trans hε.2.2.1
  have hG := G.point_spec F.s₀.1 F.s₀.property hscaleOne F.bStar F.bStar_pos ?_
  · have hpoint := hG y.1 y.2
    have hnormComplex :
        momentumNorm (Complex.equivRealProd
          (dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1) -
            Complex.equivRealProd (F.source.chart.p 0)) =
          ‖dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1 - F.source.chart.p 0‖ := by
      have hcoord : Complex.equivRealProd
          (dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1 -
            F.source.chart.p 0) =
          Complex.equivRealProd (dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1) -
            Complex.equivRealProd (F.source.chart.p 0) := by
        ext <;> simp [Complex.equivRealProd] <;> ring
      rw [← hcoord]
      exact momentumNorm_equivRealProd_source _
    rw [hnormComplex]
    have hnormY : physicalChartParameterNorm y.1 ≤ F.bStar * F.s₀.1 := y.2
    have hcoefNonneg : 0 ≤ G.pointBound * F.s₀.1 :=
      mul_nonneg G.pointBound_pos.le F.s₀.property.le
    have hmove : G.pointBound * F.s₀.1 *
        physicalChartParameterNorm y.1 ≤ G.pointBound * ε := by
      have h1 : F.s₀.1 ≤ ε := F.s₀_small
      have h2 : F.bStar * F.s₀.1 ≤ ε ^ 2 := by
        calc
          F.bStar * F.s₀.1 ≤ ε * ε := mul_le_mul F.bStar_small h1
            (le_of_lt F.s₀.property) (le_of_lt (dressedDispersionSourceSmallScale_spec F.source).1)
          _ = ε ^ 2 := by ring
      calc
        G.pointBound * F.s₀.1 * physicalChartParameterNorm y.1 ≤
            G.pointBound * F.s₀.1 * (F.bStar * F.s₀.1) :=
              mul_le_mul_of_nonneg_left hnormY hcoefNonneg
        _ = G.pointBound * (F.bStar * F.s₀.1) * F.s₀.1 := by ring
        _ ≤ G.pointBound * (ε ^ 2) * ε := by
              have hleft : G.pointBound * (F.bStar * F.s₀.1) ≤
                  G.pointBound * ε ^ 2 :=
                mul_le_mul_of_nonneg_left h2 (le_of_lt G.pointBound_pos)
              have hrightNonneg : 0 ≤ G.pointBound * ε ^ 2 :=
                mul_nonneg G.pointBound_pos.le (sq_nonneg ε)
              exact mul_le_mul hleft h1 F.s₀.property.le hrightNonneg
        _ = G.pointBound * ε ^ 3 := by ring
        _ ≤ G.pointBound * ε := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt G.pointBound_pos)
              have hepsle : ε ≤ 1 := hε.2.2.1
              have hepspos : 0 ≤ ε := le_of_lt hε.1
              nlinarith [mul_nonneg hepspos (by linarith : 0 ≤ 1 - ε)]
    have hconstant : G.pointBound * ε ≤ δ / 8 := by
      have hεδ := hε.2.2.2.2
      have hδpos : 0 < δ := dressedSourceBareZeroSeparation_spec F.source |>.1
      have hratio : G.pointBound / (G.pointBound + 1) ≤ 1 := by
        have hden : 0 < G.pointBound + 1 := by linarith [G.pointBound_pos]
        apply (div_le_one₀ hden).2
        linarith [G.pointBound_pos]
      calc
        G.pointBound * ε ≤ G.pointBound *
            (δ / (8 * (G.pointBound + 1))) :=
              mul_le_mul_of_nonneg_left hεδ (le_of_lt G.pointBound_pos)
        _ = (δ / 8) * (G.pointBound / (G.pointBound + 1)) := by
              field_simp
        _ ≤ δ / 8 := by
              nlinarith [mul_le_mul_of_nonneg_left hratio
                (show 0 ≤ δ / 8 by exact div_nonneg hδpos.le (by norm_num))]
    exact hpoint.trans (hmove.trans hconstant)
  · have hεpos : 0 < ε := hε.1
    have hεη : ε ≤ G.scaleBound / 2 := hε.2.2.2.1
    have hprod : F.bStar * F.s₀.1 ^ 2 ≤ ε ^ 3 := by
      calc
        F.bStar * F.s₀.1 ^ 2 ≤ ε * ε ^ 2 := by
          have hsquare : F.s₀.1 ^ 2 ≤ ε ^ 2 := by
            have hdiff : 0 ≤ ε - F.s₀.1 := sub_nonneg.mpr F.s₀_small
            have hsum : 0 ≤ ε + F.s₀.1 := add_nonneg hεpos.le F.s₀.property.le
            nlinarith [mul_nonneg hdiff hsum]
          exact mul_le_mul F.bStar_small hsquare (sq_nonneg F.s₀.1)
            (by positivity)
        _ = ε ^ 3 := by ring
    have hcube : ε ^ 3 ≤ ε := by
      have hεone : ε ≤ 1 := hε.2.2.1
      nlinarith [mul_nonneg (le_of_lt hεpos) (by linarith : 0 ≤ 1 - ε)]
    have : F.bStar * F.s₀.1 ^ 2 < G.scaleBound := by
      have hle : F.bStar * F.s₀.1 ^ 2 ≤ G.scaleBound / 2 :=
        (hprod.trans hcube).trans hεη
      linarith [G.scaleBound_pos]
    exact this

/-- A common positive torus-separation bound for the moving paired points. -/
theorem dressedDispersionSourceFamilySmall_zeroSeparation
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    dressedSourceBareZeroSeparation F.source / 2 ≤
      momentumTorusDistance
        (Complex.equivRealProd
          (dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1))
        (Complex.equivRealProd
          (-dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1)) := by
  let δ := dressedSourceBareZeroSeparation F.source
  let p := dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1
  let cPlus := Complex.equivRealProd p
  let cMinus := Complex.equivRealProd (-p)
  let bPlus := Complex.equivRealProd (F.source.chart.p 0)
  let bMinus := Complex.equivRealProd (F.source.chart.p 1)
  have hδ := dressedSourceBareZeroSeparation_spec F.source
  have hmove := dressedDispersionSourceFamilySmall_pointDisplacement F y
  have hmoveMinus : momentumNorm (cMinus - bMinus) ≤ δ / 8 := by
    have hpair : F.source.chart.p 1 = -F.source.chart.p 0 :=
      F.source.chart.minus_eq_neg_plus
    have hneg : cMinus - bMinus = -(cPlus - bPlus) := by
      ext <;> simp [cMinus, bMinus, bPlus, cPlus, p, hpair, Complex.equivRealProd] <;> ring_nf
    rw [hneg, momentumNorm_neg_source]
    exact hmove
  have hlower : ∀ m n : ℤ,
      δ / 2 ≤ momentumNorm (cPlus - cMinus -
        (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) := by
    intro m n
    let T : ℝ × ℝ := (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))
    let moving := cPlus - cMinus - T
    let bare := bPlus - bMinus - T
    let ePlus := cPlus - bPlus
    let eMinus := cMinus - bMinus
    have hdecomp : bare = (moving - ePlus) + eMinus := by
      ext <;> simp [bare, moving, ePlus, eMinus, T, bPlus, bMinus, cPlus,
        cMinus, p, F.source.chart.minus_eq_neg_plus,
        dressedDispersionFamilyPeriod] <;> ring
    have hbase : δ ≤ momentumNorm bare := by
      have h := hδ.2 m n
      simpa [bare, bPlus, bMinus, T, F.source.chart.minus_eq_neg_plus,
        Complex.equivRealProd, dressedDispersionFamilyPeriod] using h
    have htri : momentumNorm bare ≤ momentumNorm moving + momentumNorm ePlus +
        momentumNorm eMinus := by
      rw [hdecomp]
      calc
        momentumNorm ((moving - ePlus) + eMinus) ≤
            momentumNorm (moving - ePlus) + momentumNorm eMinus :=
              momentumNorm_add_le_source _ _
        _ ≤ momentumNorm moving + momentumNorm ePlus + momentumNorm eMinus := by
              gcongr
              exact momentumNorm_sub_le_source _ _
    have hplus : momentumNorm ePlus ≤ δ / 8 := by simpa [ePlus, cPlus, bPlus, p] using hmove
    have hminus : momentumNorm eMinus ≤ δ / 8 := by simpa [eMinus] using hmoveMinus
    dsimp [moving] at htri
    linarith
  let S : Set ℝ := {r | ∃ m n : ℤ,
    r = momentumNorm (cPlus - cMinus -
      (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))}
  have hSnonempty : S.Nonempty := by
    refine ⟨momentumNorm (cPlus - cMinus - (0, 0)), ?_⟩
    refine ⟨0, 0, ?_⟩
    simp
  have hSbound : ∀ r ∈ S, δ / 2 ≤ r := by
    intro r hr
    rcases hr with ⟨m, n, rfl⟩
    exact hlower m n
  have hInf : δ / 2 ≤ sInf S := le_csInf hSnonempty hSbound
  simpa [momentumTorusDistance, S, cPlus, cMinus, p, δ] using hInf

/-!
## Source cutoff bounds

Verbatim Lean statement:

```lean
theorem dressedDispersionSourceData_cutoff_bounds (F : DressedDispersionSourceData)
    (q : ℝ × ℝ) : 0 ≤ F.source.chart.chi q ∧ F.source.chart.chi q ≤ 1
```

* Bare radial cutoff: `F.chart.chi`.
* Arbitrary momentum: `q : ℝ × ℝ`.
* Radially nonincreasing source hypothesis: `F.cutoffAntitone` (§5.4.1 [`sec:infrared-scales`]).
* Unit plateau: `F.chart.chi_one` (§5.4.1 [`sec:infrared-scales`]).
* Vanishing outside radius two: `F.chart.chi_zero` (§5.4.1 [`sec:infrared-scales`]).
* Range conclusion: the two inequalities in the conjunction.
-/

/-!
## Moving paired point continuity

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFamilySmall.plusPoint_continuous
    (F : DressedDispersionSourceFamilySmall) :
    Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1
```

* Bare dispersion and paired chart: `F.source.chart` (§5.4.3 [`sec:physical-matching`]).
* Moving parameter `y` with `|y|≤b⋆s₀`: `DressedSourceParameter F.s₀.1 F.bStar`.
* Continuity of the inverse branch: `dressedDispersionSourceFamily_plusPoint_continuous`.
* Moving plus zero: the function in the conclusion.

The minus-point continuity statement is the same family quantifier and follows by negating the
plus-point map, using `p⁻(y)=-p⁺(y)` from §5.4.3 [`sec:physical-matching`].
-/

/-!
## Uniform moving zero separation

Verbatim Lean statement:

```lean
theorem dressedDispersionSourceFamilySmall_zeroSeparation
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    dressedSourceBareZeroSeparation F.source / 2 ≤
      momentumTorusDistance
        (Complex.equivRealProd
          (dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1))
        (Complex.equivRealProd
          (-dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1))
```

* Bare torus separation: `dressedSourceBareZeroSeparation_spec`, transcribing the paired-zero
  separation in `F.source.chart` (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
* Small moving scales: `F.s₀_small`, `F.bStar_small`, and the source-selected scale
  `dressedDispersionSourceSmallScale F.source`.
* Movement of the plus zero from its bare position: `dressedDispersionSourceFamilySmall_pointDisplacement`.
* Paired minus point: `F.source.chart.minus_eq_neg_plus`, matching §5.4.3 [`sec:physical-matching`].
* Uniform separation conclusion: the lower bound by half the selected bare separation.

The proof gives a common quantitative bound directly from the source chart movement estimate;
it does not assume a separation constant as a family-data field.
-/

/-!
## Source helper: bare simple-zero lower bounds

Verbatim Lean statement:

```lean
theorem dressedSourceBareLocalBounds_exists (F : DressedDispersionSourceData) :
    ∃ G : DressedSourceBareLocalBounds F, True
```

* Bare dispersion, its two real momentum centers, and real differentials:
  `dressedDispersionSourceData_bareShellData F`, built from the source Gevrey, periodicity,
  simple-zero, and separated-zero fields (§5.4.1 [`sec:infrared-scales`]).
* Each zero flavor: `∀ flavor` in `DressedSourceBareLocalBounds.lower`.
* Common radius and positive lower-bound constant: `G.radius` and `G.lowerConstant`.
* Nonlinear and linear lower bounds: `G.lower`, on the same neighborhood for both zeros.
* Source proof ingredient: `shellLocalLowerBounds_exists`, applied once per bare simple zero and
  combined by taking minima; the source statement itself gains no hypothesis.
-/

/-!
## Source helper: uniform adapted-cutoff Gevrey control

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFamilySmall.adaptedCutoff_uniformGevreyTwo
    (F : DressedDispersionSourceFamilySmall) :
    UniformGevreyTwoFamily (DressedSourceParameter F.s₀.1 F.bStar) ℝ
      (fun y q => dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q)
```

* Bare cutoff Gevrey hypothesis: `F.source.cutoffGevreyTwo` (§5.4.1 [`sec:infrared-scales`]).
* Moving chart parameter: `y : DressedSourceParameter F.s₀.1 F.bStar`.
* Common bound on the coordinate matrices: `dressedSourceChartControl_exists` and its
  `coordinateEntriesBound`, derived from `lem:dressed-dispersion-family#chart-bounds`
  (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
* Shared Gevrey constants and smoothness: the existential and two family clauses in
  `UniformGevreyTwoFamily`.
-/

/-!
## Source helper: uniform lower bound for moving chart maps

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFamilySmall.linearChart_uniformLowerBound
    (F : DressedDispersionSourceFamilySmall) :
    ∃ c : ℝ, 0 < c ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ q : ℝ × ℝ,
        c * momentumNorm q ≤ momentumNorm
          (dressedChartMatrixApply
            (dressedDispersionFamilyCoordinateMatrix F.source.chart F.s₀ y.1) q)
```

* Small parameter ball: `F.s₀`, `F.bStar`, and their source smallness fields.
* Inverse chart matrix bound: `DressedSourceChartControl.inverseEntriesBound`.
* Left inverse identity: `DressedSourceChartControl.inverseLeftIdentity`.
* Common lower bound: the existential `c` and final inequality, uniform over every `y` and `q`.
-/

/-!
## Source helper: physical complex linear lower bound

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFamilySmall.plusLinear_uniformLowerBound
    (F : DressedDispersionSourceFamilySmall) :
    ∃ c : ℝ, 0 < c ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ q : ℝ × ℝ,
        c * momentumNorm q ≤
          ‖physicalDispersionLinearPlus
            (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖
```

* Physical plus linearization: `physicalDispersionLinearPlus`, with coefficient
  `∇μ(p(y))−y₁` (§5.4.3 [`sec:physical-matching`]).
* Uniform real chart lower bound: `linearChart_uniformLowerBound`.
* Complex norm conversion: `momentumNorm_equivRealProd_source`.
* Common positive lower bound: the existential `c` and final inequality.
-/

/-!
## Source helper: bijective physical linearization

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFamily.plusLinear_bijective
    (F : DressedDispersionSourceFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    Function.Bijective (physicalDispersionLinearPlus
      (dressedDispersionSourceFamilySetup F y))
```

* Moving parameter: `y` in the source chart ball (§5.4.3 [`sec:physical-matching`]).
* Real coordinate matrix: `dressedDispersionFamilyCoordinateMatrix` (§5.4.3 [`sec:physical-matching`]).
* Matrix inverse: the chart theorem's `inverseLeftIdentity` and the two-by-two matrix
  left-inverse/right-inverse identity (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
* Complex linearization: `physicalDispersionLinearPlus`.
* Injectivity and surjectivity: `Function.Bijective` in the conclusion.
-/

end TiltedIsing.Impl.RG

