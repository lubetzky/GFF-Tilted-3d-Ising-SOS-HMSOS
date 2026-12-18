-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffRemainder
public import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
public import TiltedIsing.Impl.RG.InfraredCovarianceGram
public import TiltedIsing.Impl.RG.InfraredCovarianceGramRemainder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! # Position-space and Gram bounds for the adapted covariance remainder

This module transfers the fixed-coordinate symbol bounds to the source estimates for
`g_{j,ω} - g^lin_{j,ω}` at Lemma 5.18 [`lem:infrared-covariance`].
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff FourierTransform InnerProductSpace

namespace TiltedIsing.Impl.RG

/-- A fixed mixed derivative of the adapted remainder has both its stretched-exponential
pointwise bound and its weighted lattice sum. -/
theorem adaptedInfraredShellRemainder_uniform_weightedL1_multiPartial
    (D : AdaptedInfraredCutoffData) (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ j flavor,
      let g := fun x : ℤ × ℤ => shellMultiPartial
        (adaptedInfraredShellRemainderInterpolation D j flavor) (a, b) (x.1, x.2)
      Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
        (infraredScale D.shell j * momentumNorm (x.1, x.2))) * ‖g x‖) ∧
      infraredWeightedL1 (infraredScale D.shell j) c g ≤
        C * infraredScale D.shell j ^ (a + b) := by
  obtain ⟨A, c, hA, hc, hb⟩ :=
    adaptedInfraredShellRemainder_uniform_bound_multiPartial D a b
  obtain ⟨K, hK, hw⟩ := infraredWeightedL1_le_of_decay c D.shell.dStar.1
    hc D.shell.dStar.property
  refine ⟨K * A, c, mul_pos hK hA, hc, ?_⟩
  intro j flavor
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hsS : s ≤ D.shell.dStar.1 := infraredScale_le_dStar D.shell j
  have hpoint (x : ℤ × ℤ) :
      ‖(fun x : ℤ × ℤ => shellMultiPartial
        (adaptedInfraredShellRemainderInterpolation D j flavor) (a, b) (x.1, x.2)) x‖ ≤
        A * s ^ (2 + (a + b)) *
          Real.exp (-c * Real.sqrt (s * momentumNorm (x.1, x.2))) := by
    simpa [s] using hb j flavor (x.1, x.2)
  have hweighted := hw s (A * s ^ (2 + (a + b))) hs hsS (by positivity)
    (fun x : ℤ × ℤ => shellMultiPartial
      (adaptedInfraredShellRemainderInterpolation D j flavor) (a, b) (x.1, x.2)) hpoint
  have hpow : s ^ (2 + (a + b)) = s ^ 2 * s ^ (a + b) := by rw [pow_add]
  refine ⟨?_, ?_⟩
  · simpa [s] using hweighted.1
  · have hL1 : infraredWeightedL1 s c
        (fun x : ℤ × ℤ => shellMultiPartial
          (adaptedInfraredShellRemainderInterpolation D j flavor) (a, b) (x.1, x.2)) ≤
        K * A * s ^ (a + b) := by
      calc
        _ ≤ K * (A * s ^ (2 + (a + b))) / s ^ 2 := hweighted.2
        _ = K * A * s ^ (a + b) := by rw [hpow]; field_simp
    simpa [s, infraredWeightedL1, mul_assoc] using hL1

/-- All derivative orders `m` of the adapted covariance remainder, with a common decay rate and
weighted lattice bound uniform over the scale and flavor. -/
theorem adaptedInfraredShellRemainder_uniform_spatial_order
    (D : AdaptedInfraredCutoffData) (m : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ AdaptedInfraredRemainderSpatialEstimates D m C c := by
  classical
  choose A c hA hc hb using fun i : Fin (m + 1) =>
    adaptedInfraredShellRemainder_uniform_bound_multiPartial D i.val (m - i.val)
  let C₀ := 1 + ∑ i : Fin (m + 1), A i
  let c₀ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (m + 1) => c i)
  have hC₀ : 0 < C₀ := by
    have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hA i).le)
    dsimp [C₀]
    linarith
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact hc i
  have hci (i : Fin (m + 1)) : c₀ ≤ c i :=
    Finset.inf'_le (fun i : Fin (m + 1) => c i) (Finset.mem_univ i)
  have hAi (i : Fin (m + 1)) : A i ≤ C₀ := by
    have h := Finset.single_le_sum (f := fun i : Fin (m + 1) => A i)
      (fun i _ => (hA i).le) (Finset.mem_univ i)
    dsimp [C₀]
    linarith
  obtain ⟨K, hK, hw⟩ := infraredWeightedL1_le_of_decay c₀ D.shell.dStar.1
    hc₀ D.shell.dStar.property
  let C := (K + 1) * C₀
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro a b hab j flavor
  let i : Fin (m + 1) := ⟨a, by omega⟩
  have hindex : m - i.val = b := by dsimp [i]; omega
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hdecay (x : ℝ × ℝ) :
      ‖shellMultiPartial (adaptedInfraredShellRemainderInterpolation D j flavor)
        (a, b) x‖ ≤ C₀ * s ^ (2 + m) *
          Real.exp (-c₀ * Real.sqrt (s * momentumNorm x)) := by
    have h' := hb i j flavor x
    have hab' : i.val + b = m := by dsimp [i]; omega
    have h'' :
        ‖shellMultiPartial (adaptedInfraredShellRemainderInterpolation D j flavor)
          (a, b) x‖ ≤ A i * s ^ (2 + m) *
          Real.exp (-c i * Real.sqrt (s * momentumNorm x)) := by
      simpa [i, hindex, hab, hab'] using h'
    have hrate : Real.exp (-c i * Real.sqrt (s * momentumNorm x)) ≤
        Real.exp (-c₀ * Real.sqrt (s * momentumNorm x)) := by
      apply Real.exp_le_exp.mpr
      have hr := Real.sqrt_nonneg (s * momentumNorm x)
      have hcdiff : 0 ≤ c i - c₀ := sub_nonneg.mpr (hci i)
      nlinarith [mul_nonneg hcdiff hr]
    calc
      _ ≤ A i * s ^ (2 + m) * Real.exp (-c i * Real.sqrt (s * momentumNorm x)) := h''
      _ ≤ A i * s ^ (2 + m) * Real.exp (-c₀ * Real.sqrt (s * momentumNorm x)) := by
        exact mul_le_mul_of_nonneg_left hrate
          (mul_nonneg (hA i).le (pow_nonneg hs.le _))
      _ ≤ C₀ * s ^ (2 + m) * Real.exp (-c₀ * Real.sqrt (s * momentumNorm x)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hAi i) (pow_nonneg hs.le _))
          (Real.exp_nonneg _)
  let g : ℤ × ℤ → ℂ := fun x => shellMultiPartial
    (adaptedInfraredShellRemainderInterpolation D j flavor) (a, b) (x.1, x.2)
  have hdecayLattice (x : ℤ × ℤ) :
      ‖g x‖ ≤ C₀ * s ^ (2 + m) *
        Real.exp (-c₀ * Real.sqrt (s * momentumNorm (x.1, x.2))) := by
    change ‖shellMultiPartial (adaptedInfraredShellRemainderInterpolation D j flavor)
      (a, b) (x.1, x.2)‖ ≤ _
    exact hdecay (x.1, x.2)
  have hweighted := hw s (C₀ * s ^ (2 + m)) hs
    (infraredScale_le_dStar D.shell j) (by positivity) g hdecayLattice
  have hpow : s ^ (2 + m) = s ^ 2 * s ^ m := by rw [pow_add]
  refine ⟨?_, ?_⟩
  · intro x
    have h := hdecay x
    calc
      _ ≤ C₀ * s ^ (2 + m) * Real.exp (-c₀ * Real.sqrt (s * momentumNorm x)) := h
      _ ≤ C * s ^ (2 + m) * Real.exp (-c₀ * Real.sqrt (s * momentumNorm x)) := by
        dsimp [C]
        gcongr
        nlinarith [hK, hC₀]
  · have hsum : Summable (fun x : ℤ × ℤ => Real.exp
        ((c₀ / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) * ‖g x‖) := hweighted.1
    have hL1 : infraredWeightedL1 s c₀ g ≤ K * C₀ * s ^ m := by
      calc
        _ ≤ K * (C₀ * s ^ (2 + m)) / s ^ 2 := hweighted.2
        _ = K * C₀ * s ^ m := by rw [hpow]; field_simp
    have hL1' : infraredWeightedL1 s c₀ g ≤ (K + 1) * C₀ * s ^ m := by
      calc
        _ ≤ K * C₀ * s ^ m := hL1
        _ ≤ (K + 1) * C₀ * s ^ m := by
          gcongr
          linarith [hK]
    exact ⟨by simpa [g, s] using hsum, by simpa [g, s, C] using hL1'⟩

/-- Dilation of the actual-minus-linear adapted multiplier contributes the cubic
scale factor in two momentum dimensions. -/
theorem adaptedInfraredShellRemainder_integral_norm_rescale
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    (∫ q, ‖adaptedInfraredShellMultiplier D j flavor q -
        adaptedLinearInfraredShellMultiplier D j flavor q‖) =
      infraredScale D.shell j ^ 2 *
        ∫ q, ‖adaptedRescaledShellRemainderSymbol D j flavor q‖ := by
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have he : (fun q => ‖adaptedRescaledShellRemainderSymbol D j flavor q‖) =
      fun q => ‖adaptedInfraredShellMultiplier D j flavor (s • q) -
        adaptedLinearInfraredShellMultiplier D j flavor (s • q)‖ := by
    funext q
    rw [adaptedRescaledShellRemainderSymbol_eq_physicalDifference]
  have hscale := Measure.integral_comp_smul (volume : Measure (ℝ × ℝ))
    (fun q => ‖adaptedInfraredShellMultiplier D j flavor q -
      adaptedLinearInfraredShellMultiplier D j flavor q‖) s
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hdim, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs))] at hscale
  have hscale' :
      (∫ q, ‖adaptedInfraredShellMultiplier D j flavor (s • q) -
        adaptedLinearInfraredShellMultiplier D j flavor (s • q)‖) =
        (s ^ 2)⁻¹ * (∫ q, ‖adaptedInfraredShellMultiplier D j flavor q -
          adaptedLinearInfraredShellMultiplier D j flavor q‖) := by
    simpa [smul_eq_mul] using hscale
  rw [← he] at hscale'
  calc
    _ = s ^ 2 * ((s ^ 2)⁻¹ *
        (∫ q, ‖adaptedInfraredShellMultiplier D j flavor q -
          adaptedLinearInfraredShellMultiplier D j flavor q‖)) := by
      field_simp [show s ≠ 0 from hs.ne']
    _ = _ := by rw [hscale'.symm]

/-- A uniform L¹ bound for the normalized adapted remainder symbol. -/
theorem adaptedRescaledShellRemainderSymbol_uniform_integral_norm
    (D : AdaptedInfraredCutoffData) :
    ∃ B : ℝ, 0 < B ∧ ∀ j flavor,
      ∫ q, ‖adaptedRescaledShellRemainderSymbol D j flavor q‖ ≤ B := by
  obtain ⟨A, R, hA, hR, hj⟩ :=
    adaptedRescaledShellRemainderSymbol_uniform_coordinate_jets D
  let radius := 2 * max ‖D.A.symm.toContinuousLinearMap‖ 1
  let K := Metric.closedBall (0 : ℝ × ℝ) radius
  let B := A * ((volume K).toReal + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro j flavor
  have hsm : ContDiff ℝ ∞ (adaptedRescaledShellRemainderSymbol D j flavor) :=
    adaptedRescaledShellRemainderSymbol_contDiff D j flavor
  have hsup : Function.support (adaptedRescaledShellRemainderSymbol D j flavor) ⊆ K := by
    simpa [K, radius] using adaptedRescaledShellRemainderSymbol_support_ball D j flavor
  have hbound := infraredDirectionalJet_integral_le hsm (1, 0) 0
    (isCompact_closedBall (0 : ℝ × ℝ) radius) hsup A hA.le (fun q => by
      simpa [infraredDirectionalJet, shellMultiPartial, shellPartialXIterate,
        shellPartialYIterate] using hj j flavor q 0 0)
  change (∫ q, ‖adaptedRescaledShellRemainderSymbol D j flavor q‖) ≤
    A * (volume K).toReal at hbound
  dsimp [B]
  calc
    _ ≤ A * (volume K).toReal := hbound
    _ ≤ A * ((volume K).toReal + 1) := by
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by norm_num)) hA.le

/-- A scale-uniform L¹ bound for the actual-minus-linear multiplier of order `s_j²`. -/
theorem adaptedInfraredShellRemainder_uniform_integral_norm
    (D : AdaptedInfraredCutoffData) :
    ∃ B : ℝ, 0 < B ∧ ∀ j flavor,
      ∫ q, ‖adaptedInfraredShellMultiplier D j flavor q -
        adaptedLinearInfraredShellMultiplier D j flavor q‖ ≤
          B * infraredScale D.shell j ^ 2 := by
  obtain ⟨B, hB, hbound⟩ := adaptedRescaledShellRemainderSymbol_uniform_integral_norm D
  refine ⟨B, hB, ?_⟩
  intro j flavor
  rw [adaptedInfraredShellRemainder_integral_norm_rescale]
  calc
    _ ≤ infraredScale D.shell j ^ 2 * B :=
      mul_le_mul_of_nonneg_left (hbound j flavor) (sq_nonneg _)
    _ = B * infraredScale D.shell j ^ 2 := by ring

/-- The actual adapted multiplier is supported in its elliptic annulus. -/
theorem adaptedInfraredShellMultiplier_eq_zero_of_not_mem_annulus
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ)
    (hq : q ∉ adaptedInfraredMomentumAnnulus D j) :
    adaptedInfraredShellMultiplier D j flavor q = 0 := by
  by_contra hne
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hres : adaptedRescaledShellMultiplier D j flavor (s⁻¹ • q) ≠ 0 := by
    have heq := congrFun (adaptedInfraredShellMultiplier_eq_rescaled D j flavor) q
    rw [heq] at hne
    exact (mul_ne_zero_iff.mp hne).2
  have hw := adaptedRescaledShellMultiplier_ne_zero_implies_window D j flavor
    (s⁻¹ • q) hres
  have hAmap : D.A (s⁻¹ • q) = s⁻¹ • D.A q := D.A.map_smul _ _
  have hscale : momentumNorm (s⁻¹ • D.A q) = s⁻¹ * momentumNorm (D.A q) :=
    momentumNorm_scale (D.A q) s⁻¹ (by positivity)
  rw [hAmap, hscale] at hw
  apply hq
  change s / 2 ≤ momentumNorm (D.A q) ∧ momentumNorm (D.A q) ≤ 2 * s
  constructor
  · have h := mul_le_mul_of_nonneg_left hw.1 hs.le
    have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    calc
      s / 2 = s * (1 / 2) := by ring
      _ ≤ s * (s⁻¹ * momentumNorm (D.A q)) := h
      _ = momentumNorm (D.A q) := by rw [← mul_assoc, hinv, one_mul]
  · have h := mul_le_mul_of_nonneg_left hw.2 hs.le
    have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    calc
      momentumNorm (D.A q) = s * (s⁻¹ * momentumNorm (D.A q)) := by
        rw [← mul_assoc, hinv, one_mul]
      _ ≤ s * 2 := h
      _ = 2 * s := by ring

/-- The actual-minus-linear multiplier is supported in the adapted elliptic annulus. -/
theorem adaptedInfraredShellRemainderMultiplier_eq_zero_of_not_mem_annulus
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ)
    (hq : q ∉ adaptedInfraredMomentumAnnulus D j) :
    adaptedInfraredShellMultiplier D j flavor q -
      adaptedLinearInfraredShellMultiplier D j flavor q = 0 := by
  have hactual : adaptedInfraredShellMultiplier D j flavor q = 0 := by
    exact adaptedInfraredShellMultiplier_eq_zero_of_not_mem_annulus D j flavor q hq
  have hlinear : adaptedLinearInfraredShellMultiplier D j flavor q = 0 := by
    by_contra hn
    have hw := adaptedLinearInfraredShellMultiplier_ne_zero_implies_window D j flavor q hn
    exact hq ⟨hw.1, hw.2⟩
  simp [hactual, hlinear]

/-- An integrable multiplier on the adapted annulus has a plane-wave Gram representation
controlled by its L¹ norm. -/
theorem adaptedRemainder_hasGram_of_integral_norm_le
    (D : AdaptedInfraredCutoffData) (j : ℕ) (m : ℝ × ℝ → ℂ)
    (hm : Integrable m) (hsupp : ∀ q, q ∉ adaptedInfraredMomentumAnnulus D j → m q = 0)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∫ q, ‖m q‖ ≤ B) :
    HasAdaptedInfraredGramRepresentation D j (shellInverseFourier m)
      (Real.sqrt ((((2 * Real.pi) ^ 2)⁻¹) * B)) := by
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hN : 0 < N := by dsimp [N]; positivity
  let μ := volume.restrict (adaptedInfraredMomentumAnnulus D j)
  have hmi : Integrable (fun q => (N : ℂ) * m q) μ :=
    (hm.const_mul (N : ℂ)).restrict
  obtain ⟨A, B', hinner, hA, hB'⟩ := infraredGram_representation hmi
  have hmass : (∫ q, ‖(N : ℂ) * m q‖ ∂μ) ≤ N * B := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
    rw [integral_const_mul]
    have he : (∫ q, ‖m q‖ ∂μ) = ∫ q, ‖m q‖ := by
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun q hq => by rw [hsupp q hq, norm_zero])
    rw [he]
    exact mul_le_mul_of_nonneg_left hbound hN.le
  refine ⟨fun x => A ((x.1 : ℝ), (x.2 : ℝ)),
    fun y => B' ((y.1 : ℝ), (y.2 : ℝ)), ?_, ?_, ?_⟩
  · intro x y
    rw [← hinner]
    have he : (∫ q, (N : ℂ) * m q * Complex.exp
        (Complex.I * (momentumPairing q (((x.1 : ℝ), (x.2 : ℝ)) -
          ((y.1 : ℝ), (y.2 : ℝ))) : ℂ)) ∂μ) =
        ∫ q, (N : ℂ) * m q * Complex.exp
        (Complex.I * (momentumPairing q (((x.1 : ℝ), (x.2 : ℝ)) -
          ((y.1 : ℝ), (y.2 : ℝ))) : ℂ)) := by
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun q hq => by rw [hsupp q hq]; simp)
    rw [he]
    simp [shellInverseFourier, momentumPairing, N, Measure.volume_eq_prod,
      RCLike.real_smul_eq_coe_mul, ← integral_const_mul, mul_assoc]
  · intro x
    apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg hN.le hB)).mpr
    exact (hA _).trans_le hmass
  · intro y
    apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg hN.le hB)).mpr
    exact (hB' _).trans_le hmass

/-- The actual-minus-linear multiplier gives a Gram representation of its inverse transform. -/
theorem adaptedInfraredShellRemainder_hasGram_of_integral_bound
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∫ q, ‖adaptedInfraredShellMultiplier D j flavor q -
      adaptedLinearInfraredShellMultiplier D j flavor q‖ ≤ B) :
    HasAdaptedInfraredGramRepresentation D j
      (adaptedInfraredShellRemainder D j flavor)
      (Real.sqrt ((((2 * Real.pi) ^ 2)⁻¹) * B)) := by
  have hmActual : Integrable (adaptedInfraredShellMultiplier D j flavor) :=
    (adaptedInfraredShellMultiplier_contDiff D j flavor).continuous.integrable_of_hasCompactSupport
      (adaptedInfraredShellMultiplier_hasCompactSupport D j flavor)
  have hnLinear : Integrable (adaptedLinearInfraredShellMultiplier D j flavor) :=
    adaptedLinearInfraredShellMultiplier_integrable D j flavor
  have hm : Integrable (fun q => adaptedInfraredShellMultiplier D j flavor q -
      adaptedLinearInfraredShellMultiplier D j flavor q) := hmActual.sub hnLinear
  have hsupp (q : ℝ × ℝ) (hq : q ∉ adaptedInfraredMomentumAnnulus D j) :
      adaptedInfraredShellMultiplier D j flavor q -
        adaptedLinearInfraredShellMultiplier D j flavor q = 0 :=
    adaptedInfraredShellRemainderMultiplier_eq_zero_of_not_mem_annulus D j flavor q hq
  exact adaptedRemainder_hasGram_of_integral_norm_le D j
    (fun q => adaptedInfraredShellMultiplier D j flavor q -
      adaptedLinearInfraredShellMultiplier D j flavor q)
    hm hsupp B hB hbound

/-- Both annular Gram factors for the adapted covariance remainder are uniformly bounded by
`C s_j`. -/
theorem adaptedInfraredShellRemainder_uniform_gram
    (D : AdaptedInfraredCutoffData) :
    ∃ C : ℝ, 0 < C ∧ ∀ j flavor,
      HasAdaptedInfraredGramRepresentation D j
        (adaptedInfraredShellRemainder D j flavor)
        (C * infraredScale D.shell j) := by
  obtain ⟨B, hB, hbound⟩ := adaptedInfraredShellRemainder_uniform_integral_norm D
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let C := Real.sqrt (N * B)
  have hN : 0 < N := by dsimp [N]; positivity
  have hC : 0 < C := by dsimp [C]; exact Real.sqrt_pos.mpr (mul_pos hN hB)
  refine ⟨C, hC, ?_⟩
  intro j flavor
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have h := adaptedInfraredShellRemainder_hasGram_of_integral_bound D j flavor
    (B * s ^ 2) (mul_nonneg hB.le (sq_nonneg _)) (hbound j flavor)
  have hscale : Real.sqrt (N * (B * s ^ 2)) = C * s := by
    dsimp [C]
    rw [show N * (B * s ^ 2) = (N * B) * s ^ 2 by ring,
      Real.sqrt_mul (mul_nonneg hN.le hB.le), Real.sqrt_sq hs.le]
  rw [hscale] at h
  exact h

/-- The lattice remainder is exactly the difference of the two source covariances. -/
theorem adaptedInfraredShellRemainder_eq_covariance_sub
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    adaptedInfraredShellRemainder D j flavor = fun x =>
      adaptedInfraredShellCovariance D j flavor x -
        adaptedLinearInfraredShellCovariance D j flavor x := by
  funext x
  change shellInverseFourier (fun q => adaptedInfraredShellMultiplier D j flavor q -
      adaptedLinearInfraredShellMultiplier D j flavor q) x =
    shellInverseFourier (adaptedInfraredShellMultiplier D j flavor) x -
      shellInverseFourier (adaptedLinearInfraredShellMultiplier D j flavor) x
  rw [shellInverseFourier_sub
    ((adaptedInfraredShellMultiplier_contDiff D j flavor).continuous.integrable_of_hasCompactSupport
      (adaptedInfraredShellMultiplier_hasCompactSupport D j flavor))
    (adaptedLinearInfraredShellMultiplier_integrable D j flavor)]

end TiltedIsing.Impl.RG

end
