-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeAnalyticResponse
import all TiltedIsing.Impl.RG.CriticalFlowNativeAnalyticResponse
import Mathlib.Tactic

/-! # Uniform analytic assembly across coefficient families -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Filter Lozenge Topology Transfer
open scoped ENNReal

/-- The numerical response constant depends only on the common decay
rate and the Taylor bound. It is chosen before the admissible family,
temperature, slope, weight and native trajectory. The UV and each
shell term remain the native functions (Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem analyticResponse_uniform_of_nativeTaylor
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (r : Finset CoefficientRgEdge → ℝ)
    (hr : ∀ E, 0 < r E) :
    ∃ Cr > 0,
    ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d),
      let U (E : Finset CoefficientRgEdge) := T.uvSource (E := E)
      let G (j : ℕ) (E : Finset CoefficientRgEdge) := T.shellSource (E := E) j
      let s := infraredScale T.native.shell
      let uv (m : ℕ) (e : Fin m → CoefficientRgEdge) := coefficientRgSourceTupleReadout U e
      let shell (j m : ℕ) (e : Fin m → CoefficientRgEdge) :=
        coefficientRgSourceTupleReadout (G j) e
      (∀ E, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (U E) p 0 (ENNReal.ofReal (r E))) →
      (∀ j E, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (G j E) p 0 (ENNReal.ofReal (r E))) →
      (∀ m e, ‖uv m e‖ ≤ C ^ m * Real.exp (-c * Real.sqrt (s 0 * coefficientRgEdgeTupleDiameter e))) →
      (∀ j m e, ‖shell j m e‖ ≤ C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
        Real.exp (-c * Real.sqrt (s j * coefficientRgEdgeTupleDiameter e))) →
      (∀ j (e : Fin 2 → CoefficientRgEdge), ‖shell j 2 e‖ ≤ C ^ 2 *
        ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j - k) *
          ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 * k) *
          Real.exp (-c * Real.sqrt (s k * coefficientRgEdgeTupleDiameter e))) →
      (∀ m (e : Fin m → CoefficientRgEdge) (a : HexCoord),
        let e' := fun i => ((e i).1 + a, (e i).2)
        uv m e' = uv m e ∧ ∀ j, shell j m e' = shell j m e) →
      ∃ B : HmsosCanonicalAnalyticBulkResponse,
        B.C = Cr ∧ B.s₀ = s 0 ∧
        (∀ E, (B.sourceFunctional E).radius = min (r E) (1 / (2 * C * ((E.card : ℝ) + 1)))) ∧
        (∀ E, (B.sourceFunctional E).ultraviolet = U E) ∧
        ∀ E j, (B.sourceFunctional E).scaleTerm j = G j E := by
  classical
  obtain ⟨Cm, _, hMerge⟩ := twoSourceScaleSum_le (θ := 3 / 4) (by norm_num) (by norm_num) hc
  obtain ⟨Cd, hCd, hdy⟩ := dyadicSourceSum_le (θ := 3 / 4) (by norm_num) (by norm_num) (half_pos hc)
  let K := max 1 (2 * Cd)
  let Cr := max (C * K) (4 * Cd * (C ^ 2 * Cm))
  have hK : 1 ≤ K := le_max_left _ _
  have hCr : 0 < Cr := (mul_pos hC (zero_lt_one.trans_le hK)).trans_le (le_max_left _ _)
  refine ⟨Cr, hCr, ?_⟩
  intro F β x y hb hx w d T U G s uv shell hU hG hUv hShell hTwo hTrans
  choose Pu hPu using hU
  choose Pg hPg using hG
  have expanded (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (ha : ‖A‖ < r E) :
      (∀ j, HasSum (fun m => coefficientRgSourceTaylorSum m (fun e => shell j m (Subtype.val ∘ e)) A)
        (G j E A)) ∧ HasSum (fun m => coefficientRgSourceTaylorSum m
          (fun e => uv m (Subtype.val ∘ e)) A) (U E A) := by
    have hball : A ∈ Metric.eball 0 (ENNReal.ofReal (r E)) := by
      rwa [Metric.mem_eball, edist_lt_ofReal, dist_zero_right]
    constructor
    · intro j
      simpa only [show ∀ m (e : Fin m → E),
        shell j m (Subtype.val ∘ e) = coefficientRgSourceTaylorReadout (G j E) e from
        fun _ => nativeReadout_on_support (G j) (hPg j E) (fun h => fun A' => T.shellSource_extend h A' j)]
        using coefficientRgSourceTaylor_hasSum_of_powerSeries (hPg j E) hball
    · simpa only [show ∀ m (e : Fin m → E),
        uv m (Subtype.val ∘ e) = coefficientRgSourceTaylorReadout (U E) e from
        fun _ => nativeReadout_on_support U (hPu E) T.uvSource_extend]
        using coefficientRgSourceTaylor_hasSum_of_powerSeries (hPu E) hball
  let ctl (E : Finset CoefficientRgEdge) := coefficientRgSourceTaylorControlOfKernels
    (F := E) (Suv := U E) (S := fun j => G j E) shell uv C (r E) hC (hr E)
    (fun j m e => (hShell j m e).trans
      (mul_exp_neg_sqrt_le (by positivity) hc.le))
    (fun m e => (hUv m e).trans (mul_exp_neg_sqrt_le (by positivity) hc.le))
    (fun j e => by simp [shell, coefficientRgSourceTupleReadout, coefficientRgSourceTaylorReadout,
      T.shellSource_zero, G])
    (fun e => by simp [uv, coefficientRgSourceTupleReadout, coefficientRgSourceTaylorReadout,
      T.uvSource_zero, U]) (expanded E)
  let resp (m : ℕ) (e : Fin m → CoefficientRgEdge) :=
    (m.factorial : ℂ) * (uv m e + ∑' j, shell j m e)
  have hSym (P : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → ℂ)
      {E : Finset CoefficientRgEdge} {p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ}
      {R : ℝ≥0∞} (hP : HasFPowerSeriesOnBall (P E) p 0 R)
      (hRest : ∀ {E'} (h : E' ⊆ E) A, P E (coefficientRgSourceExtend h A) = P E' A)
      (m : ℕ) (e : Fin m → E)
      (σ : Equiv.Perm (Fin m)) :
      coefficientRgSourceTupleReadout P (Subtype.val ∘ e ∘ σ) =
        coefficientRgSourceTupleReadout P (Subtype.val ∘ e) := by
    rw [show Subtype.val ∘ e ∘ σ = Subtype.val ∘ (e ∘ σ) from rfl,
      nativeReadout_on_support P hP hRest (e ∘ σ), nativeReadout_on_support P hP hRest e]
    unfold coefficientRgSourceTaylorReadout
    exact congrArg ((m.factorial : ℂ)⁻¹ * ·)
      (hP.analyticAt.contDiffAt.iteratedFDeriv_comp_perm (fun i => Pi.single (e i) (1 : ℂ)) σ)
  have hDiff (E : Finset CoefficientRgEdge) (m : ℕ) (e : Fin m → CoefficientRgEdge) (he : ∀ i, e i ∈ E) :
      resp m e = iteratedFDeriv ℂ m (ctl E).functional.limit 0
        (fun i => Pi.single ⟨e i, he i⟩ (1 : ℂ)) := by
    change _ = iteratedFDeriv ℂ m (coefficientRgSourceSeriesLimit (U E) (fun j => G j E)) 0 _
    rw [(ctl E).iteratedFDeriv_limit_single m (fun i => ⟨e i, he i⟩)]
    have hs (σ : Equiv.Perm (Fin m)) :
        (ctl E).coefficient m (fun i => ⟨e (σ i), he (σ i)⟩) = uv m e + ∑' j, shell j m e := by
      change uv m (e ∘ σ) + ∑' j, shell j m (e ∘ σ) = _
      have hu : uv m (e ∘ σ) = uv m e :=
        hSym U (hPu E) T.uvSource_extend m (fun i => ⟨e i, he i⟩) σ
      rw [hu]
      simp_rw [show ∀ j, shell j m (e ∘ σ) = shell j m e from
        fun j => hSym (G j) (hPg j E) (fun h A => T.shellSource_extend h A j) m
          (fun i => ⟨e i, he i⟩) σ]
    simp only [resp, hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  have hs₀ : 0 < s 0 := by simp [s, infraredScale, T.native.shell.dStar.property]
  have hR {m} (e : Fin m → CoefficientRgEdge) : 0 ≤ s 0 * coefficientRgEdgeTupleDiameter e :=
    mul_nonneg hs₀.le (coefficientRgEdgeTupleDiameter_nonneg e)
  have hExp (R : ℝ) : Real.exp (-c * Real.sqrt R) ≤ Real.exp (-(c / 2) * Real.sqrt R) :=
    Real.exp_le_exp.mpr (by linarith [mul_nonneg hc.le (Real.sqrt_nonneg R)])
  have hSum (m : ℕ) (e : Fin m → CoefficientRgEdge) :
      ‖uv m e + ∑' j, shell j m e‖ ≤ 2 * Cd * C ^ m *
        (1 + s 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ)) := by
    apply native_summed_kernel_bound (half_pos hc).le (hR e) (pow_nonneg hC.le m) hdy
    · exact (hUv m e).trans (mul_le_mul_of_nonneg_left (hExp _) (pow_nonneg hC.le m))
    · intro j
      rw [← infraredScale_mul_eq_div T.native.shell j, ← two_rpow_neg_three_mul_div_four_eq, ← mul_assoc]
      exact (hShell j m e).trans (mul_le_mul_of_nonneg_left (hExp _) (by positivity))
  have hPair (e : Fin 2 → CoefficientRgEdge) :
      ‖uv 2 e + ∑' j, shell j 2 e‖ ≤ 2 * Cd * (C ^ 2 * Cm) *
        (1 + s 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 2 : ℝ)) := by
    let R := s 0 * coefficientRgEdgeTupleDiameter e
    let P := (1 + R) ^ (-(3 / 4 : ℝ))
    have hP : 0 ≤ P := Real.rpow_nonneg (by linarith [hR e]) _
    have he (j : ℕ) : s j * coefficientRgEdgeTupleDiameter e = R / 2 ^ j :=
      infraredScale_mul_eq_div _ _ _
    have hG' (j : ℕ) := mul_le_mul_of_nonneg_left (hMerge R (hR e) j) (pow_nonneg hC.le 2)
    have hW (j : ℕ) := (hTwo j e).trans (by simpa only [he] using hG' j)
    have h0 := hMerge R (hR e) 0
    norm_num at h0
    have hU' : ‖uv 2 e‖ ≤ C ^ 2 * Cm * P * Real.exp (-(c / 2) * Real.sqrt R) := by
      simpa only [P, neg_mul, mul_assoc] using (hUv 2 e).trans
        (mul_le_mul_of_nonneg_left (show Real.exp (-c * Real.sqrt R) ≤ _ from by
          simpa only [neg_mul, mul_assoc] using h0) (pow_nonneg hC.le 2))
    have hW' (j : ℕ) :
        ‖shell j 2 e‖ ≤ C ^ 2 * Cm * P *
          (((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ j * Real.exp (-(c / 2) * Real.sqrt (R / 2 ^ j))) := by
      refine (hW j).trans_eq ?_
      simp only [P, neg_mul]
      ring
    refine (native_summed_kernel_bound (half_pos hc).le (hR e) (by positivity)
      hdy _ _ hU' hW').trans_eq ?_
    rw [← one_add_rpow_three_quarters_sq (hR e)]
    change 2 * Cd * (C ^ 2 * Cm * P) * P = _
    ring
  refine ⟨{
    sourceFunctional := fun E => (ctl E).functional
    source_restriction_compatible := fun _ _ h A => (T.sourceLimit_extend h A).symm
    coefficient := resp
    translation_covariant := fun m e a => by
      unfold resp
      rw [(hTrans m e a).1]
      simp_rw [(hTrans m e a).2]
    C := Cr
    C_pos := hCr
    s₀ := s 0
    s₀_pos := hs₀
    one_source_bound := ?_
    response_decay := ?_
    pair_response_decay := ?_
    coefficient_is_source_derivative := fun E m _ e he => hDiff E m e he },
    rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  · intro e
    dsimp only [resp]
    rw [norm_mul, Nat.factorial_one, Nat.cast_one, norm_one, one_mul]
    have hp := Real.rpow_le_one_of_one_le_of_nonpos
      (x := 1 + s 0 * coefficientRgEdgeTupleDiameter (fun _ : Fin 1 => e))
      (by linarith [hR (fun _ : Fin 1 => e)]) (by norm_num : -(3 / 4 : ℝ) ≤ 0)
    refine (hSum 1 _).trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_)
    rw [pow_one, mul_one, mul_comm (2 * Cd) C]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 (2 * Cd)) hC.le).trans
      (show C * K ≤ Cr from le_max_left _ _)
  · intro m hm e
    dsimp only [resp]
    rw [norm_mul, Complex.norm_natCast]
    have hp := Real.rpow_nonneg
      (by linarith [hR e] : 0 ≤ 1 + s 0 * coefficientRgEdgeTupleDiameter e) (-(3 / 4 : ℝ))
    have hPow : 2 * Cd * C ^ m ≤ Cr ^ m := calc
      _ ≤ K ^ m * C ^ m := mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_self_pow₀ hK (by omega))) (by positivity)
      _ = (C * K) ^ m := by rw [mul_pow, mul_comm]
      _ ≤ Cr ^ m := pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
    refine (mul_le_mul_of_nonneg_left (hSum m e) (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (Nat.cast_nonneg _)) hp
  · intro e
    dsimp only [resp]
    rw [norm_mul, Complex.norm_natCast, Nat.factorial_two, Nat.cast_ofNat]
    have hp := Real.rpow_nonneg
      (by linarith [hR e] : 0 ≤ 1 + s 0 * coefficientRgEdgeTupleDiameter e) (-(3 / 2 : ℝ))
    calc
      _ ≤ 2 * (2 * Cd * (C ^ 2 * Cm) * _) :=
        mul_le_mul_of_nonneg_left (hPair e) (by norm_num)
      _ = (4 * Cd * (C ^ 2 * Cm)) * _ := by ring
      _ ≤ Cr * _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hp

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
