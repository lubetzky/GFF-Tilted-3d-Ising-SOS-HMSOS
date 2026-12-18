-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardShellVacuumCompensation
public import TiltedIsing.Impl.Reference.C3WardShellContraction
public import TiltedIsing.Impl.Reference.C3WardShellImages
import all TiltedIsing.Impl.Reference.NativeUVInputC3ShellResidualGram
import TiltedIsing.Impl.Reference.C3WardCalibration
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import Mathlib.Tactic

/-! # The outgoing-cutoff line in the scalar Ward shell -/

@[expose] public section

open scoped ContDiff InnerProductSpace

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters

/-- The momentum symbol of the scalar shell after removing its kinetic
counterterm. The outgoing cutoff occurs in its kinetic denominator. -/
noncomputable def packet7C3WardVacuumMultiplier
    (P : GMT20Parameters) (c : ℝ) (j : ℕ) (z : ℂ) (w : ℤˣ) (q : ℝ × ℝ) : ℂ :=
  (P.irShell c j q : ℂ) / (1 + z * (P.irCutoff c (j+1) q : ℂ)) /
    P.dispersion w (P.chart q)

/-- The position line associated with the scalar shell covariance. -/
noncomputable def packet7C3WardVacuumPosition
    (P : GMT20Parameters) (c L : ℝ) (j : ℕ) (z : ℂ) (w : ℤˣ) (x : ℝ × ℝ) : ℂ :=
  (((L ^ 2)⁻¹ : ℝ) : ℂ) * ∑ n ∈ irModes c L,
    packet7C3WardVacuumMultiplier P c j z w (adaptedMode L n) *
      Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) x : ℂ))

/-- Exact signed Fourier contraction of the scalar shell. -/
theorem packet7C3WardVacuumProbe_contract
    (P : GMT20Parameters) (c L : ℝ) (hL : 0 < L) (j : ℕ)
    (z : ℂ) (v w : ℤˣ) (x y : ℝ × ℝ) :
    (∑ i, packet7C3WardShellProbe c L v x i *
      packet7C3WardShellVacuumCovariance P c L j z i *
      packet7C3WardShellProbe c L w (-y) i) =
      if v = w then packet7C3WardVacuumPosition P c L j z v (x-y) else 0 := by
  classical
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  by_cases hvw : v = w
  · subst w
    rw [ite_eq_left rfl, ← (irEquiv c L).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [packet7C3WardShellProbe, packet7C3WardShellVacuumCovariance,
      Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single v]
    · rw [packet7C3WardVacuumPosition, Finset.mul_sum, ← Finset.sum_coe_sort (irModes c L)]
      refine Finset.sum_congr rfl fun n _ => ?_
      have he :
          Complex.exp (Complex.I * (momentumPairing (adaptedMode L n.val) x : ℂ)) *
            Complex.exp (Complex.I * (momentumPairing (adaptedMode L n.val) (-y) : ℂ)) =
            Complex.exp (Complex.I * (momentumPairing (adaptedMode L n.val) (x-y) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [momentumPairing, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
        push_cast
        ring
      rw [← he]
      simp only [packet7C3WardVacuumMultiplier, modeMomentum, Complex.ofReal_inv,
        Complex.ofReal_pow, ite_true]
      field_simp [hL']
    · intro u _ hu
      simp [hu]
    · intro hv
      exact (hv (Finset.mem_univ v)).elim
  · rw [ite_eq_right hvw]
    apply Finset.sum_eq_zero
    intro i _
    have h (hi : ((irEquiv c L).symm i).2 = v) : ((irEquiv c L).symm i).2 ≠ w :=
      fun hw => hvw (hi.symm.trans hw)
    by_cases hi : ((irEquiv c L).symm i).2 = v
    · simp [packet7C3WardShellProbe, h hi]
    · simp [packet7C3WardShellProbe, hi]

/-- Pointwise comparison to the bare shell for the discrete Gram norm. -/
theorem packet7C3WardVacuumMultiplier_norm_le
    (P : GMT20Parameters) (c : ℝ) (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (w : ℤˣ) (q : ℝ × ℝ) :
    ‖packet7C3WardVacuumMultiplier P c j z w q‖ ≤
      2 * ‖P.shellMultiplier c j 0 w q‖ := by
  let χ := (P.irCutoff c (j+1) q : ℂ)
  have hχ : ‖χ‖ ≤ 1 := by
    simpa only [χ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (P.irCutoff_mem c (j+1) q).1] using (P.irCutoff_mem c (j+1) q).2
  have hm : ‖z * χ‖ ≤ 1/2 := by
    rw [norm_mul, ← mul_one (1/2 : ℝ)]
    exact mul_le_mul hz hχ (norm_nonneg _) (by norm_num)
  have hlower : 1/2 ≤ ‖1 + z * χ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-(z * χ))
    rw [sub_neg_eq_add, norm_one, norm_neg] at h
    linarith
  have hinv : ‖(1 + z * χ)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    calc
      _ ≤ (1/2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlower
      _ = 2 := by norm_num
  have he : packet7C3WardVacuumMultiplier P c j z w q =
      (1 + z * χ)⁻¹ * P.shellMultiplier c j 0 w q := by
    simp only [packet7C3WardVacuumMultiplier, GMT20Parameters.shellMultiplier, absorbedShell,
      zero_mul, add_zero, mul_one, χ, div_eq_mul_inv]
    ring
  rw [he, norm_mul]
  exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)

/-- The outgoing-cutoff position line has a discrete Fourier Gram
representation with both squared norms bounded before the period. -/
theorem packet7C3WardVacuumPosition_gram
    (P : GMT20Parameters) (c L : ℝ) (hc : 0 < c) (hL : 0 < L) (j : ℕ)
    (z : ℂ) (hz : ‖z‖ ≤ 1/2) (w : ℤˣ) :
    ∃ A B : (ℝ × ℝ) → MeasureTheory.Lp ℂ 2
        (infraredDiscreteMomentumMeasure (irModes c L) (adaptedMode L) (L ^ 2)⁻¹),
      (∀ x y, packet7C3WardVacuumPosition P c L j z w (x-y) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖ ^ 2 ≤ 2 * (192*c/(Real.pi^2*P.sqrtDisc)/2^j)) ∧
      (∀ y, ‖B y‖ ^ 2 ≤ 2 * (192*c/(Real.pi^2*P.sqrtDisc)/2^j)) := by
  obtain ⟨A, B, hAB, hA, hB⟩ := infraredDiscreteGram_representation (irModes c L)
    (adaptedMode L) (L ^ 2)⁻¹ (by positivity) (packet7C3WardVacuumMultiplier P c j z w)
  have hK := P.sum_norm_shellMultiplier_le_scale c hc hL j
    (z := 0) (by simp) w
  have hm : (L^2)⁻¹ * ∑ n ∈ irModes c L,
      ‖packet7C3WardVacuumMultiplier P c j z w (adaptedMode L n)‖ ≤
        2 * (192*c/(Real.pi^2*P.sqrtDisc)/2^j) := by
    calc
      _ ≤ (L^2)⁻¹ * ∑ n ∈ irModes c L, 2 * ‖P.shellMultiplier c j 0 w (adaptedMode L n)‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ =>
          packet7C3WardVacuumMultiplier_norm_le P c j z hz w _) (by positivity)
      _ = 2 * ((L^2)⁻¹ * ∑ n ∈ irModes c L, ‖P.shellMultiplier c j 0 w (adaptedMode L n)‖) := by
        rw [← Finset.mul_sum, mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hK (by norm_num)
  exact ⟨A, B, hAB, fun x => (hA x).le.trans hm, fun y => (hB y).le.trans hm⟩

/-- The signed outgoing-cutoff line controls the residual determinant
of every vacuum BBF contraction on the native torus. -/
theorem packet7C3WardVacuumResidualIntegral_le
    {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
    (P : GMT20Parameters) (c L : ℝ) (hc : 0 < c) (hL : 0 < L) (j : ℕ)
    (z : ℂ) (hz : ‖z‖ ≤ 1/2) (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ)
    (S : Finset (ForestPair V)) (b w : Fin m → V)
    (H : ContractionHistory m S.toList.length) :
    let U (a : Bool) : ℤˣ := if a then 1 else -1
    let C := Matrix.of (fun i k => if χ i = ψ k then
      -packet7C3WardVacuumPosition P c L j z (U (χ i)) (x i - y k) else 0)
    ‖∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S b w C t H).det‖ ≤
        (2 * (192*c/(Real.pi^2*P.sqrtDisc)/2^j))^(m-S.toList.length) := by
  classical
  intro U C
  choose A B hK hA hB using fun a : Bool =>
    packet7C3WardVacuumPosition_gram P c L hc hL j z hz (U a)
  have hΓ : 0 ≤ 2 * (192*c/(Real.pi^2*P.sqrtDisc)/2^j) := by
    have h := P.sqrtDisc_pos
    positivity
  exact residualIntegral_le_of_signedChiralGram _ _ hΓ A B hK hA hB χ ψ x y S b w H

/-- In unit momentum coordinates the kinetic denominator of the scalar
shell uses the cutoff evaluated at twice the unit momentum. -/
theorem packet7C3WardVacuumMultiplier_eq_unit
    (G : AdaptedInfraredCutoffData) (c : ℝ) (hc : 0 < c)
    (j : ℕ) (z : ℂ) (w : ℤˣ) (q : ℝ × ℝ) :
    let P := packet7C3Parameters G
    let s := c / (2 * (2 : ℝ)^j)
    packet7C3WardVacuumMultiplier P c j z w q =
      ((s * P.sqrtDisc : ℝ) : ℂ)⁻¹ *
        packet7C3UnitShellMultiplier 2 z (decide (w = 1)) (s⁻¹ • q) := by
  intro P s
  have hs : 0 < s := by dsimp [s]; positivity
  have hq : momentumNorm ((2 : ℝ) • (s⁻¹ • q)) = 2 * (s⁻¹ * planeNorm q) := by
    calc
      _ = 2 * momentumNorm (s⁻¹ • q) :=
        momentumNorm_scale (s⁻¹ • q) 2 (by norm_num)
      _ = _ := congrArg (2 * ·) (momentumNorm_scale q _ (inv_pos.mpr hs))
  have hc₁ : P.irCutoff c (j+1) q =
      GMT17Native.chartProfile (momentumNorm ((2 : ℝ) • (s⁻¹ • q))) := by
    rw [hq]
    unfold irCutoff irProfile
    change GMT17Native.chartProfile _ = GMT17Native.chartProfile _
    congr 1
    dsimp [s]
    rw [pow_succ]
    field_simp
  have hb := packet7C3_shellMultiplier_eq_dressedUnit G c hc j 0 w q
  change P.shellMultiplier c j 0 w q = _ at hb
  simp only [packet7C3DressedUnitMultiplier, zero_mul, add_zero, inv_one, mul_one, one_mul] at hb
  have hf : packet7C3WardVacuumMultiplier P c j z w q =
      P.shellMultiplier c j 0 w q * (1 + z * (P.irCutoff c (j+1) q : ℂ))⁻¹ := by
    simp only [packet7C3WardVacuumMultiplier, GMT20Parameters.shellMultiplier,
      absorbedShell, zero_mul, add_zero, mul_one, div_eq_mul_inv]
    ring
  rw [hf, hb, hc₁, packet7C3UnitShellMultiplier, mul_assoc]

/-- The scalar vacuum line has a planar Gevrey bound with the physical
amplitude (s / \sqrt{\Delta}). -/
theorem packet7C3WardVacuumMultiplier_inverse_fourier_decay :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (G : AdaptedInfraredCutoffData) (c : ℝ),
      0 < c → ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (w : ℤˣ) (x : ℝ × ℝ),
      let P := packet7C3Parameters G
      let s := c / (2 * (2 : ℝ)^j)
      ‖shellInverseFourierInterpolation (packet7C3WardVacuumMultiplier P c j z w) x‖ ≤
        (C * s / P.sqrtDisc) * Real.exp (-a * Real.sqrt (s * momentumNorm x)) := by
  obtain ⟨C,a,hC,ha,H⟩ :=
    packet7C3UnitShellMultiplier_inverse_fourier_decay 2 (by norm_num)
  refine ⟨C,a,hC,ha,?_⟩
  intro G c hc j z hz w x P s
  let F := packet7C3UnitShellMultiplier 2 z (decide (w = 1))
  let m := packet7C3WardVacuumMultiplier P c j z w
  have hs : 0 < s := by dsimp [s]; positivity
  have hm : m = fun q => ((s * P.sqrtDisc : ℝ) : ℂ)⁻¹ * F (s⁻¹ • q) :=
    funext (packet7C3WardVacuumMultiplier_eq_unit G c hc j z w)
  have hscale : shellInverseFourierInterpolation m x =
      ((s / P.sqrtDisc : ℝ) : ℂ) * shellInverseFourierInterpolation F (s • x) := by
    have h := shellInverseFourierInterpolation_rescale m s hs x
    have h' : (fun q => (s : ℂ) * m (s • q)) = fun q => (P.sqrtDisc : ℂ)⁻¹ * F q := by
      funext q
      rw [hm]
      simp only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul, Complex.ofReal_mul, mul_inv_rev]
      have hcs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
      calc
        _ = (P.sqrtDisc : ℂ)⁻¹ * (((s : ℂ)⁻¹ * (s : ℂ)) * F q) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hcs, one_mul]
    rw [h, h', shellInverseFourierInterpolation_const_mul]
    simp only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc]
  change ‖shellInverseFourierInterpolation m x‖ ≤ _
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos hs P.sqrtDisc_pos)]
  have h := H z hz (decide (w = 1)) (s • x)
  rw [show momentumNorm (s • x) = s * momentumNorm x from momentumNorm_scale x s hs] at h
  refine (mul_le_mul_of_nonneg_left h (div_nonneg hs.le P.sqrtDisc_pos.le)).trans_eq ?_
  ring

/-- Exact antiperiodic periodization of the scalar vacuum line. -/
theorem packet7C3WardVacuumPosition_eq_image
    (G : AdaptedInfraredCutoffData) (c : ℝ) (hc : 0 < c)
    (L : ℝ) (hL : 0 < L) (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (w : ℤˣ) (x : ℝ × ℝ) :
    let P := packet7C3Parameters G
    packet7C3WardVacuumPosition P c L j z w x =
      ∑' n : ℤ × ℤ, imageSign n *
        shellInverseFourierInterpolation (packet7C3WardVacuumMultiplier P c j z w)
          (x - (L * (n.1 : ℝ), L * (n.2 : ℝ))) := by
  intro P
  let s := c / (2 * (2 : ℝ)^j)
  have hs : 0 < s := by dsimp [s]; positivity
  let m := packet7C3WardVacuumMultiplier P c j z w
  obtain ⟨A,B,hA,hB,H⟩ := packet7C3UnitShellMultiplier_jets 2 (by norm_num) (decide (w = 1))
  have hF : m = fun q => ((s * P.sqrtDisc : ℝ) : ℂ)⁻¹ *
      packet7C3UnitShellMultiplier 2 z (decide (w = 1)) (s⁻¹ • q) :=
    funext (packet7C3WardVacuumMultiplier_eq_unit G c hc j z w)
  have hdiff : ContDiff ℝ ∞ m := by
    rw [hF]
    exact contDiff_const.mul ((H z hz).1.comp (contDiff_id.const_smul _))
  refine irModeSum_eq_image hc m hdiff (fun q hq => ?_) hL x
  have hbare := P.shellMultiplier_eq_zero_of_le c hc j 0 w hq
  have hb := packet7C3WardVacuumMultiplier_norm_le P c j z hz w q
  rw [hbare, norm_zero, mul_zero] at hb
  exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))

end TiltedIsing.Impl.Reference
