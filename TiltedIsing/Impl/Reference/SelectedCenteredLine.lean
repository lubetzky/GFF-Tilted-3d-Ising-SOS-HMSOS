-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
public import TiltedIsing.Impl.Reference.ContinuumSourceMoment
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplingDecay
public import TiltedIsing.Impl.Reference.ReceivingInteraction
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import all TiltedIsing.Impl.Reference.ContinuumSourceMoment
import TiltedIsing.Impl.Reference.GMT17NativeInnerDefectCalculus
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleGram
import TiltedIsing.Impl.RG.InfraredCovarianceRemainderDecay
import all TiltedIsing.Impl.RG.InfraredAdaptedCutoffCovariance
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplingDecay
import all TiltedIsing.Impl.Reference.ContinuumTorusEnvelope
import TiltedIsing.Impl.Reference.NativeUVInputC3Statement
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # The covariance mark in the signed centered native readout -/

public section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters GMT17NativeShell

private theorem hasCompactSupport_square {G : ℝ × ℝ → ℂ} (hG : HasCompactSupport G) :
    HasCompactSupport (fun q => G q ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact hG (fun q hq =>
    subset_closure (show q ∈ Function.support G from fun hz => hq (by simp [hz])))

private theorem squareShell_unit_coordinateDecay (Q : GMT20Parameters) (w : ℤˣ)
    (a b : ℕ) :
    ∃ B d : ℝ, 0 < B ∧ 0 < d ∧
      ∀ (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ y : ℝ × ℝ,
        ‖shellMultiPartial (shellInverseFourierInterpolation
          (fun q => Q.shellMultiplier 1 0 z w q ^ 2)) (a, b) y‖ ≤
          B * Real.exp (-d * √‖y‖) := by
  obtain ⟨A, R, hA, hR, hj⟩ := absorbedShellMultiplier_unit_coordinateJets Q zero_lt_one w
  obtain ⟨B, d, hB, hd, hdec⟩ :=
    shellRescaled_momentumPower_uniform_fourier_decay 1 (A * A) (2 * R)
      zero_lt_one (mul_pos hA hA) (by positivity) a b
  refine ⟨((2 * Real.pi) ^ 2)⁻¹ * B, d / √(2 * Real.pi * √2),
    by positivity, by positivity, fun z hz y => ?_⟩
  let G := Q.shellMultiplier 1 0 z w
  let H := fun q => G q * G q
  have hG : ContDiff ℝ ∞ G := (hj z hz).1
  have hH : ContDiff ℝ ∞ H := hG.mul hG
  have hsupp : Function.support H ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 :=
    (Function.support_mul_subset_left _ _).trans
      (absorbedShellMultiplier_unit_support Q zero_lt_one w z)
  have hcomp : HasCompactSupport H := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) hsupp
  have hjet (q : ℝ × ℝ) (i k : ℕ) :
      ‖shellMultiPartial H (i, k) q‖ ≤ A * A * (2 * R) ^ (i + k) *
        (Nat.factorial (i + k) : ℝ) ^ 2 :=
    InnerDefectJetBound.mul isOpen_univ (mem_univ q) hG.contDiffOn hG.contDiffOn
      hA.le hA.le hR.le (fun i k => (hj z hz).2 i k q)
      (fun i k => (hj z hz).2 i k q) i k
  rw [show (fun q => Q.shellMultiplier 1 0 z w q ^ 2) = H by funext q; simp [H, G, pow_two],
    shellInverseFourierInterpolation_multiPartial hH hcomp]
  have h := infrared_scaledInverse_bound hB hd (hdec H hH hsupp hjet) 1 one_pos 0 y
  simp only [Complex.ofReal_one, pow_zero, one_mul, one_smul, pow_zero, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  exact mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt (momentumProductNorm_le y))
    (neg_nonpos.mpr (by positivity))

private theorem squareShell_unit_decay (Q : GMT20Parameters) :
    ∃ A B d : ℝ, 0 < A ∧ 0 < B ∧ 0 < d ∧
      ∀ (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (w : ℤˣ) (y : ℝ × ℝ),
        let H := shellInverseFourierInterpolation (fun q => Q.shellMultiplier 1 0 z w q ^ 2)
        ‖H y‖ ≤ A * Real.exp (-d * √‖y‖) ∧
          ‖fderiv ℝ H y‖ ≤ B * Real.exp (-d * √‖y‖) := by
  have coord (a b : ℕ) :
      ∃ A d : ℝ, 0 < A ∧ 0 < d ∧
        ∀ (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (w : ℤˣ) (y : ℝ × ℝ),
          ‖shellMultiPartial (shellInverseFourierInterpolation
              (fun q => Q.shellMultiplier 1 0 z w q ^ 2)) (a, b) y‖ ≤
            A * Real.exp (-d * √‖y‖) := by
    obtain ⟨A, c, hA, hc, hp⟩ := squareShell_unit_coordinateDecay Q 1 a b
    obtain ⟨B, d, hB, hd, hm⟩ := squareShell_unit_coordinateDecay Q (-1) a b
    refine ⟨max A B, min c d, hA.trans_le (le_max_left _ _), lt_min hc hd, ?_⟩
    intro z hz w y
    rcases Int.units_eq_one_or w with rfl | rfl
    · have hmin : min c d ≤ c := min_le_left _ _
      have hmax : A ≤ max A B := le_max_left _ _
      exact (hp z hz y).trans (by gcongr)
    · have hmin : min c d ≤ d := min_le_right _ _
      have hmax : B ≤ max A B := le_max_right _ _
      exact (hm z hz y).trans (by gcongr)
  obtain ⟨A, a, hA, ha, h₀⟩ := coord 0 0
  obtain ⟨B, b, hB, hb, h₁⟩ := coord 1 0
  obtain ⟨C, c, hC, hc, h₂⟩ := coord 0 1
  let d := min a (min b c)
  refine ⟨A, B + C, d, hA, by positivity, lt_min ha (lt_min hb hc), ?_⟩
  intro z hz w y H
  have hda : d ≤ a := min_le_left _ _
  have hdb : d ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hdc : d ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨(h₀ z hz w y).trans (by gcongr), ?_⟩
  have hz' : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  have hf := (Q.contDiff_shellMultiplier 1 zero_lt_one 0 hz' w).pow 2
  have hs := hasCompactSupport_square (Q.hasCompactSupport_shellMultiplier 1 zero_lt_one 0 z w)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [show fderiv ℝ H y u = fderiv ℝ (shellMultiPartial H (0, 0)) y u by rfl]
  rw [shellInverseFourierInterpolation_jet_fderiv_apply hf hs]
  calc
    _ ≤ ‖u.1‖ * ‖shellMultiPartial H (1, 0) y‖ +
        ‖u.2‖ * ‖shellMultiPartial H (0, 1) y‖ := by
      simpa only [norm_smul] using norm_add_le
        (u.1 • shellMultiPartial H (1, 0) y) (u.2 • shellMultiPartial H (0, 1) y)
    _ ≤ ‖u‖ * (B * Real.exp (-d * √‖y‖)) + ‖u‖ * (C * Real.exp (-d * √‖y‖)) := by
      apply add_le_add
      · exact mul_le_mul (norm_fst_le _) ((h₁ z hz w y).trans (by gcongr))
          (norm_nonneg _) (norm_nonneg _)
      · exact mul_le_mul (norm_snd_le _) ((h₂ z hz w y).trans (by gcongr))
          (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

private theorem squareShell_change_parameters (P Q : GMT20Parameters) (hχ : P.chi = Q.chi)
    {c : ℝ} (hc : 0 < c) (j : ℕ) (z : ℂ) (w : ℤˣ) (y : ℝ × ℝ) :
    let t := c * ((2 : ℝ) ^ j)⁻¹
    shellInverseFourierInterpolation (fun q => P.shellMultiplier c j z w q ^ 2) y =
      ((Q.sqrtDisc / P.sqrtDisc : ℝ) : ℂ) ^ 2 *
        shellInverseFourierInterpolation (fun q => Q.shellMultiplier 1 0 z w q ^ 2) (t • y) := by
  intro t
  let r := ((2 : ℝ) ^ j)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have ht : 0 < t := mul_pos hc hr
  have hm (q : ℝ × ℝ) : (t : ℂ) * P.shellMultiplier c j z w (t • q) =
      ((Q.sqrtDisc / P.sqrtDisc : ℝ) : ℂ) * Q.shellMultiplier 1 0 z w q := by
    have hj := congrFun (shellRescaled_absorbed_eq Q 1 j z w) q
    change (r : ℂ) * Q.shellMultiplier 1 j z w (r • q) = _ at hj
    calc
      _ = (r : ℂ) * ((c : ℂ) * P.shellMultiplier c j z w (c • (r • q))) := by
        rw [show t = c * r from rfl, mul_smul, Complex.ofReal_mul]
        ring
      _ = _ := by rw [absorbedShellMultiplier_change_parameters P Q hχ hc, mul_left_comm, hj]
  have hms : (fun q => (t : ℂ) * P.shellMultiplier c j z w (t • q) ^ 2) =
      fun q => ((t : ℂ)⁻¹ * ((Q.sqrtDisc / P.sqrtDisc : ℝ) : ℂ) ^ 2) *
        Q.shellMultiplier 1 0 z w q ^ 2 := by
    funext q
    have h := congrArg (· ^ 2) (hm q)
    rw [mul_pow, mul_pow] at h
    rw [mul_assoc, ← h]
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  rw [shellInverseFourierInterpolation_rescale _ t ht, hms,
    shellInverseFourierInterpolation_const_mul, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'), one_mul]

/-- The square of the absorbed multiplier in the centered covariance
derivative has a dimension-zero spatial envelope. Its spatial derivative
gains the receiving radius. The disc and constants are uniform over all
charts sharing the same profile and lower discriminant bound. -/
theorem absorbedPlanarShell_square_decay (Q : GMT20Parameters) {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) :
    ∃ A B d : ℝ, 0 < A ∧ 0 < B ∧ 0 < d ∧
      ∀ (P : GMT20Parameters), P.chi = Q.chi → Δ₀ ≤ P.sqrtDisc →
      ∀ {c : ℝ}, 0 < c → ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 →
        ∀ (w : ℤˣ) (y : ℝ × ℝ),
          let t := c * ((2 : ℝ) ^ j)⁻¹
          let H := shellInverseFourierInterpolation (fun q => P.shellMultiplier c j z w q ^ 2)
          ‖H y‖ ≤ A * Real.exp (-d * √(t * ‖y‖)) ∧
            ‖fderiv ℝ H y‖ ≤ B * t * Real.exp (-d * √(t * ‖y‖)) := by
  obtain ⟨A, B, d, hA, hB, hd, h⟩ := squareShell_unit_decay Q
  let E := (Q.sqrtDisc / Δ₀) ^ 2
  have hE : 0 < E := by dsimp [E]; positivity [Q.sqrtDisc_pos]
  refine ⟨E * A, E * B, d, by positivity, by positivity, hd, ?_⟩
  intro P hχ hΔ c hc j z hz w y t H
  let e := (Q.sqrtDisc / P.sqrtDisc) ^ 2
  have he : 0 < e := by dsimp [e]; positivity [Q.sqrtDisc_pos, P.sqrtDisc_pos]
  have heE : e ≤ E := pow_le_pow_left₀ (by positivity [Q.sqrtDisc_pos, P.sqrtDisc_pos])
    (div_le_div_of_nonneg_left Q.sqrtDisc_pos.le hΔ₀ hΔ) _
  let H₀ := shellInverseFourierInterpolation (fun q => Q.shellMultiplier 1 0 z w q ^ 2)
  have ht : 0 < t := by dsimp [t]; positivity
  let : Invertible (e : ℂ) := invertibleOfNonzero (Complex.ofReal_ne_zero.mpr he.ne')
  have hnorm : ‖t • y‖ = t * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
  have hEq : H = (e : ℂ) • (fun p => H₀ (t • p)) := by
    funext p
    simpa only [Pi.smul_apply, smul_eq_mul, e, Complex.ofReal_pow] using
      squareShell_change_parameters P Q hχ hc j z w p
  obtain ⟨h₀, h₁⟩ := h z hz w (t • y)
  change ‖H₀ (t • y)‖ ≤ _ at h₀
  change ‖fderiv ℝ H₀ (t • y)‖ ≤ _ at h₁
  rw [hnorm] at h₀ h₁
  rw [hEq, fderiv_const_smul_of_invertible, fderiv_comp_smul]
  simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg he.le,
    Real.norm_of_nonneg ht.le]
  constructor
  · exact (mul_le_mul heE h₀ (norm_nonneg _) hE.le).trans_eq (by ring)
  · exact (mul_le_mul heE (mul_le_mul_of_nonneg_left h₁ ht.le) (by positivity)
      hE.le).trans_eq (by ring)

private theorem bilinearPhase_diagonal (p : ℝ × ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    sourceBilinearPhase p p x = Complex.exp (Complex.I * (momentumPairing p (x.1 - x.2) : ℂ)) := by
  unfold sourceBilinearPhase
  rw [show momentumPairing p (x.1 - x.2) = momentumPairing p x.1 - momentumPairing p x.2 by
    simp only [momentumPairing, Prod.fst_sub, Prod.snd_sub]; ring]

private theorem inverseFourier_centered_mark (G : ℝ × ℝ → ℂ)
    (hG : Continuous G) (hK : HasCompactSupport G)
    (p y : ℝ × ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    shellInverseFourierInterpolation
        (fun q => G q ^ 2 * (sourceBilinearPhase q q x - sourceBilinearPhase p p x)) y =
      shellInverseFourierInterpolation (fun q => G q ^ 2) (y + (x.1 - x.2)) -
        sourceBilinearPhase p p x * shellInverseFourierInterpolation (fun q => G q ^ 2) y := by
  have hp (v : ℝ × ℝ) : Continuous (fun q => Complex.exp (Complex.I * (momentumPairing q v : ℂ))) := by
    unfold momentumPairing
    fun_prop
  have hK' := hasCompactSupport_square hK
  have hI (v : ℝ × ℝ) : Integrable (fun q =>
      G q ^ 2 * Complex.exp (Complex.I * (momentumPairing q v : ℂ))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((hG.pow 2).mul (hp v)).integrable_of_hasCompactSupport hK'.mul_right
  have hsplit (q : ℝ × ℝ) :
      G q ^ 2 * (sourceBilinearPhase q q x - sourceBilinearPhase p p x) *
        Complex.exp (Complex.I * (momentumPairing q y : ℂ)) =
      G q ^ 2 * Complex.exp (Complex.I * (momentumPairing q (y + (x.1 - x.2)) : ℂ)) -
        sourceBilinearPhase p p x *
          (G q ^ 2 * Complex.exp (Complex.I * (momentumPairing q y : ℂ))) := by
    rw [bilinearPhase_diagonal q x]
    rw [show momentumPairing q (y + (x.1 - x.2)) =
        momentumPairing q (x.1 - x.2) + momentumPairing q y by
      simp only [momentumPairing, Prod.fst_add, Prod.snd_add]; ring,
      Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  simp only [shellInverseFourierInterpolation, hsplit]
  rw [integral_sub (hI _) ((hI _).const_mul _), integral_const_mul,
    smul_sub]
  simp only [Complex.real_smul]
  ring

private theorem sqrt_norm_le_of_displacement {t : ℝ} (ht : 0 ≤ t) {u y : ℝ × ℝ} {D : ℝ}
    (h : ‖u - y‖ ≤ D) : √(t * ‖y‖) ≤ √(t * ‖u‖) + √(t * D) := by
  have hD := (norm_nonneg _).trans h
  have hn : ‖y‖ ≤ ‖u‖ + D := by
    have h' := norm_sub_norm_le y u
    rw [norm_sub_rev] at h'
    linarith
  calc
    _ ≤ √(t * ‖u‖ + t * D) := Real.sqrt_le_sqrt (by rw [← mul_add]; gcongr)
    _ ≤ _ := by
      have h₁ := Real.sq_sqrt (mul_nonneg ht (norm_nonneg u))
      have h₂ := Real.sq_sqrt (mul_nonneg ht hD)
      have h₃ := Real.sq_sqrt (show 0 ≤ t * ‖u‖ + t * D by positivity)
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
      nlinarith [mul_nonneg (Real.sqrt_nonneg (t * ‖u‖)) (Real.sqrt_nonneg (t * D))]

/-- The actual covariance variation in the centered readout, with the
phase at the finite probe kept in the subtraction. The marked spatial
line spends one receiving-scale first moment and the explicit
displacement weight. The probe momentum may be zero or the native
finite zero-index mode once its momentum is inside the receiving radius
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem absorbedPlanarShell_centeredMark_decay (Q : GMT20Parameters) {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧
      ∀ (P : GMT20Parameters), P.chi = Q.chi → Δ₀ ≤ P.sqrtDisc →
      ∀ {c : ℝ}, 0 < c → ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 →
        ∀ (w : ℤˣ) (p y : ℝ × ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)),
          let t := c * ((2 : ℝ) ^ j)⁻¹
          let D := ‖x.1‖ + ‖x.2‖
          ‖p‖ ≤ t →
          ‖shellInverseFourierInterpolation
            (fun q => P.shellMultiplier c j z w q ^ 2 *
              (sourceBilinearPhase q q x - sourceBilinearPhase p p x)) y‖ ≤
            A * (t * D) * Real.exp (d * √(t * D)) * Real.exp (-d * √(t * ‖y‖)) := by
  obtain ⟨K, B, d, hK, hB, hd, hdec⟩ := absorbedPlanarShell_square_decay Q hΔ₀
  refine ⟨B + 2 * K, d, by positivity, hd, ?_⟩
  intro P hχ hΔ c hc j z hz w p y x t D hp
  let G := P.shellMultiplier c j z w
  let H := shellInverseFourierInterpolation (fun q => G q ^ 2)
  let a := x.1 - x.2
  let M := Real.exp (d * √(t * D)) * Real.exp (-d * √(t * ‖y‖))
  have ht : 0 < t := by dsimp [t]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have ha : ‖a‖ ≤ D := norm_sub_le _ _
  have hG := P.contDiff_shellMultiplier c hc j (hz.trans_lt (by norm_num)) w
  have hGcomp := P.hasCompactSupport_shellMultiplier c hc j z w
  have hGcomp' := hasCompactSupport_square hGcomp
  have hHd : Differentiable ℝ H :=
    (shellInverseFourierInterpolation_contDiff_of_smooth_compact _ (hG.pow 2)
      hGcomp').differentiable (by norm_num)
  have hbound (u : ℝ × ℝ) (hu : u ∈ Metric.closedBall y D) :
      ‖fderiv ℝ H u‖ ≤ B * t * M := by
    have hnorm : ‖u - y‖ ≤ D := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hs := sqrt_norm_le_of_displacement ht.le hnorm
    refine ((hdec P hχ hΔ hc j z hz w u).2).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp only [M]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hmove : ‖H (y + a) - H y‖ ≤ B * t * M * D := by
    have hy : y ∈ Metric.closedBall y D := Metric.mem_closedBall_self hD
    have hy' : y + a ∈ Metric.closedBall y D := by simpa [Metric.mem_closedBall, dist_eq_norm] using ha
    have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => hHd u) hbound (convex_closedBall y D) hy hy'
    simpa using hh.trans (mul_le_mul_of_nonneg_left (show ‖y + a - y‖ ≤ D by simpa using ha)
      (by dsimp [M]; positivity))
  have hphase := norm_momentumPairing_le p a
  have hphase' : ‖1 - sourceBilinearPhase p p x‖ ≤ 2 * (t * D) := by
    rw [norm_sub_rev, bilinearPhase_diagonal]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (hphase.trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hp ha (norm_nonneg _) ht.le) (by norm_num)
  have hM : Real.exp (-d * √(t * ‖y‖)) ≤ M := by
    dsimp [M]
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
  rw [inverseFourier_centered_mark G hG.continuous hGcomp]
  change ‖H (y + a) - sourceBilinearPhase p p x * H y‖ ≤ _
  rw [show H (y + a) - sourceBilinearPhase p p x * H y =
      (H (y + a) - H y) + (1 - sourceBilinearPhase p p x) * H y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hbase : ‖H y‖ ≤ K * M := ((hdec P hχ hΔ hc j z hz w y).1).trans
    (mul_le_mul_of_nonneg_left hM hK.le)
  calc
    _ ≤ B * t * M * D + (2 * (t * D)) * (K * M) :=
      add_le_add hmove (mul_le_mul hphase' hbase (norm_nonneg _) (by positivity))
    _ = _ := by dsimp [M]; ring

private theorem torusProbeKernel_centered_mark (c L : ℝ) (G : ℝ × ℝ → ℂ)
    (p y : ℝ × ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    torusProbeKernel c L
        (fun q => G q ^ 2 * (sourceBilinearPhase q q x - sourceBilinearPhase p p x)) y =
      torusProbeKernel c L (fun q => G q ^ 2) (y + (x.1 - x.2)) -
        sourceBilinearPhase p p x * torusProbeKernel c L (fun q => G q ^ 2) y := by
  simp only [torusProbeKernel, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  let q := adaptedMode L n
  change _ * (G q ^ 2 * (sourceBilinearPhase q q x - sourceBilinearPhase p p x) * _) = _
  rw [bilinearPhase_diagonal q x,
    show momentumPairing q (y + (x.1 - x.2)) = momentumPairing q (x.1 - x.2) + momentumPairing q y by
      simp only [momentumPairing, Prod.fst_add, Prod.snd_add]; ring,
    Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-- The antiperiodic centered covariance line converges with the
actual finite probe subtraction. The finite zero-index phase tends
to the contact phase only after taking the limit. This is the marked
line in the finite covariance derivative, in spatial units. -/
theorem tendsto_absorbedTorusShell_centeredMark (P : GMT20Parameters) {c : ℝ} (hc : 0 < c)
    (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (w : ℤˣ)
    (y : ℝ × ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    let G := P.shellMultiplier c j z w
    Tendsto (fun L : ℝ => torusProbeKernel c L
      (fun q => G q ^ 2 *
        (sourceBilinearPhase q q x - sourceBilinearPhase (adaptedMode L (0, 0))
          (adaptedMode L (0, 0)) x)) y) atTop
      (𝓝 (shellInverseFourierInterpolation
        (fun q => G q ^ 2 * (sourceBilinearPhase q q x - sourceBilinearPhase 0 0 x)) y)) := by
  intro G
  let m := fun q => G q ^ 2
  have hf := P.contDiff_shellMultiplier c hc j hz w
  have hK := P.hasCompactSupport_shellMultiplier c hc j z w
  have hm : ∀ q, c ≤ planeNorm q → m q = 0 := by
    intro q hq
    simp [m, G, P.shellMultiplier_eq_zero_of_le c hc j z w hq]
  have ht (v : ℝ × ℝ) :
      Tendsto (fun L => torusProbeKernel c L m v) atTop (𝓝 (shellInverseFourierInterpolation m v)) :=
    tendsto_torusProbeKernel_atTop c hc m (hf.pow 2) hm tendsto_const_nhds
  have hφ : Continuous (fun p => sourceBilinearPhase p p x) := by
    unfold sourceBilinearPhase momentumPairing
    fun_prop
  have ht₀ : Tendsto (fun L : ℝ => adaptedMode L (0, 0)) atTop (𝓝 0) := by
    have h : Tendsto (fun L : ℝ => 2 * Real.pi / L * (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := 2 * Real.pi)).div_atTop
        (tendsto_id (α := ℝ))).mul_const (1 / 2 : ℝ)
    change Tendsto (fun L : ℝ => adaptedMode L (0, 0)) atTop (𝓝 ((0 : ℝ), (0 : ℝ)))
    simpa only [adaptedMode, Int.cast_zero, zero_add] using h.prodMk_nhds h
  have hp := (hφ.continuousAt (x := 0)).tendsto.comp ht₀
  rw [inverseFourier_centered_mark G hf.continuous hK]
  simpa only [torusProbeKernel_centered_mark, Function.comp_apply] using
    (ht (y + (x.1 - x.2))).sub (hp.mul (ht y))

/-- Weighted Haar mass of the marked planar line, with the receiving
radius in both the first moment and the engineering factor for the
position integral. The signed subtraction is taken inside the line. -/
theorem absorbedPlanarShell_centeredMark_weightedMass (Q : GMT20Parameters)
    {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧
      ∀ (P : GMT20Parameters), P.chi = Q.chi → Δ₀ ≤ P.sqrtDisc →
      ∀ {c : ℝ}, 0 < c → ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 →
        ∀ (w : ℤˣ) (p : ℝ × ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (κ s : ℝ),
          0 ≤ κ → κ ≤ d / 4 → 0 ≤ s →
          let t := c * ((2 : ℝ) ^ j)⁻¹
          let D := ‖x.1‖ + ‖x.2‖
          s ≤ t → ‖p‖ ≤ t →
          (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (s • y) 0) *
            ‖shellInverseFourierInterpolation
                (fun q => P.shellMultiplier c j z w q ^ 2 *
                  (sourceBilinearPhase q q x - sourceBilinearPhase p p x)) y‖ₑ) ≤
            ENNReal.ofReal (A * (t * D) * Real.exp (d * √(t * D)) / t ^ 2) := by
  obtain ⟨A, d, hA, hd, hdec⟩ := absorbedPlanarShell_centeredMark_decay Q hΔ₀
  obtain ⟨B, hB, hmass⟩ := weightedShellMass_of_decay hd
  refine ⟨A * B, d, by positivity, hd, ?_⟩
  intro P hχ hΔ c hc j z hz w p x κ s hκ hκ' hs t D hst hp
  have ht : 0 < t := by dsimp [t]; positivity
  let C := A * (t * D) * Real.exp (d * √(t * D))
  have hC : 0 ≤ C := by dsimp [C, D]; positivity
  refine (hmass ht hC hκ hκ' hs hst _ (fun y => ?_)).trans_eq ?_
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hdec P hχ hΔ hc j z hz w p y x hp)
  · congr 1
    dsimp [C]
    ring

private theorem torusProbeKernel_weightedMass_le_planar {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (m : ℝ × ℝ → ℂ)
    (hm : ContDiff ℝ ∞ m) (hsupp : ∀ q, c ≤ planeNorm q → m q = 0)
    {κ s : ℝ} (hκ : 0 ≤ κ) :
    let W (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (s • x) 0)
    (∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L / 2), W x * ‖torusProbeKernel c L m x‖ₑ) ≤
      ∫⁻ x, W x * ‖shellInverseFourierInterpolation m x‖ₑ := by
  intro W
  let H := shellInverseFourierInterpolation m
  let D (k : ℤ × ℤ) : ℝ × ℝ := (L * (k.1 : ℝ), L * (k.2 : ℝ))
  have hW : Measurable W := by
    unfold W referenceUV_steinerEdgeWeight
    simp only [dist_zero_right]
    exact (by fun_prop : Continuous (fun x : ℝ × ℝ =>
      (1 + ‖s • x‖)^2 * Real.exp (2 * κ * √‖s • x‖))).measurable.ennreal_ofReal
  have hH : Continuous H := (shellInverseFourierInterpolation_contDiff_of_smooth_compact _
    hm (hasCompactSupport_probeMultiplier c hsupp)).continuous
  calc
    _ ≤ ∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L / 2), ∑' k : ℤ × ℤ,
        W (x + D k) * ‖H (x + D k)‖ₑ := by
      refine lintegral_mono_ae ((ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).2
        (Eventually.of_forall fun x hx => ?_))
      rw [torusProbeKernel, irModeSum_eq_image hc m hm hsupp hL]
      change W x * ‖∑' k : ℤ × ℤ, imageSign k * H (x - D k)‖ₑ ≤ _
      refine (mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm).trans ?_
      rw [← ENNReal.tsum_mul_left]
      conv_lhs => rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
      apply ENNReal.tsum_le_tsum
      intro k
      have hD : x - D (-k) = x + D k := by
        apply Prod.ext <;> simp [D, mul_neg, sub_neg_eq_add]
      have hnx : ‖x‖ ≤ L / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hWle : W x ≤ W (x + D k) := by
        have hnorm := norm_le_norm_sub_image hL hnx (-k)
        change ‖x‖ ≤ ‖x - D (-k)‖ at hnorm
        rw [hD] at hnorm
        apply ENNReal.ofReal_le_ofReal
        simp only [referenceUV_steinerEdgeWeight, dist_zero_right, norm_smul]
        gcongr
      rw [Equiv.neg_apply, hD, enorm_mul, ← ofReal_norm (imageSign _), norm_imageSign,
        ENNReal.ofReal_one, one_mul]
      exact mul_le_mul' hWle le_rfl
    _ = _ := lintegral_square_images_eq L hL (fun x => W x * ‖H x‖ₑ) (hW.mul hH.enorm.measurable)

/-- The Fourier-marked line of the selected finite native step has
a weighted Haar bound uniform over the selected chart, ratio, depth,
chirality and period. The large-period condition ensures that the
zero-index mode used in the finite subtraction is inside the shell's
outer radius. The ratio is the actual one entering the native weight. -/
theorem selectedNativeCenteredMark_weightedMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
        (w : ℤˣ) {L : ℝ}, 0 < L → ∀ (x : (ℝ × ℝ) × (ℝ × ℝ)) (κ σ : ℝ),
        0 ≤ κ → κ ≤ d / 4 → 0 ≤ σ →
        let G := packet7C3SelectedChart P i
        let c := packet7InitialRadius G
        let t := c * ((2 : ℝ) ^ j)⁻¹
        let z := nativeStepRatio G g j
        let p := adaptedMode L (0, 0)
        let X := ‖x.1‖ + ‖x.2‖
        let m q := (packet7C3Parameters G).shellMultiplier c j z w q ^ 2 *
          (sourceBilinearPhase q q x - sourceBilinearPhase p p x)
        ‖z‖ ≤ 1 / 2 → σ ≤ t → ‖p‖ ≤ t →
        (∫⁻ y in Metric.closedBall (0 : ℝ × ℝ) (L / 2),
          ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (σ • y) 0) *
            ‖torusProbeKernel c L m y‖ₑ) ≤
          ENNReal.ofReal (A * (t * X) * Real.exp (d * √(t * X)) / t ^ 2) := by
  obtain ⟨A, d, hA, hd, H⟩ := absorbedPlanarShell_centeredMark_weightedMass
    nativeUVC3Parameters s.property
  refine ⟨A, d, hA, hd, ?_⟩
  intro i g j w L hL x κ σ hκ hκ' hσ G c t z p X m hz hσt hp
  let Q := packet7C3Parameters G
  have hc : 0 < c := by
    unfold c packet7InitialRadius
    exact div_pos (by positivity [G.shell.dStar.property])
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos G))
  have hΔ : s.val ≤ Q.sqrtDisc := packet7C3SelectedChart_sqrtDisc_ge P i
  have hphase : ContDiff ℝ ∞ (fun q => sourceBilinearPhase q q x - sourceBilinearPhase p p x) := by
    have he (q : ℝ × ℝ) : sourceBilinearPhase q q x =
        Complex.exp (Complex.I * (momentumPairingCLM (x.1 - x.2) q : ℂ)) := by
      rw [bilinearPhase_diagonal, momentumPairingCLM_apply]
      congr 2
      simp [momentumPairing, mul_comm]
    simp_rw [he]
    exact (Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (momentumPairingCLM (x.1 - x.2)).contDiff))).sub contDiff_const
  have hm : ContDiff ℝ ∞ m :=
    ((Q.contDiff_shellMultiplier c hc j (hz.trans_lt (by norm_num)) w).pow 2).mul hphase
  have hsupp (q : ℝ × ℝ) (hq : c ≤ planeNorm q) : m q = 0 := by
    change Q.shellMultiplier c j z w q ^ 2 * _ = 0
    rw [Q.shellMultiplier_eq_zero_of_le c hc j z w hq, zero_pow (by decide), zero_mul]
  exact (torusProbeKernel_weightedMass_le_planar hc hL m hm hsupp hκ).trans
    (H Q rfl hΔ hc j z hz w p x κ σ hκ hκ' hσ hσt hp)

/-- Discrete Fourier mass of the marked line. In a residual determinant
one can charge a marked entry with this bound and keep the ordinary
Gram bound on its cofactor. The area normalization is the one used by
the native position propagator. -/
theorem sum_norm_absorbedTorusShell_centeredMark_le (P : GMT20Parameters)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (w : ℤˣ) (p : ℝ × ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    let t := c * ((2 : ℝ) ^ j)⁻¹
    let X := ‖x.1‖ + ‖x.2‖
    let m q := P.shellMultiplier c j z w q ^ 2 *
      (sourceBilinearPhase q q x - sourceBilinearPhase p p x)
    ‖p‖ ≤ t →
    (L ^ 2)⁻¹ * ∑ n ∈ irModes c L, ‖m (adaptedMode L n)‖ ≤
      9216 / (Real.pi ^ 2 * P.sqrtDisc ^ 2) * (t * X) := by
  intro t X m hp
  let G := P.shellMultiplier c j z w
  let a := x.1 - x.2
  let B := 48 / P.sqrtDisc * X
  have hB : 0 ≤ B := by dsimp [B, X]; positivity [P.sqrtDisc_pos]
  have ht : 0 < t := by dsimp [t]; positivity
  have ha : ‖a‖ ≤ X := norm_sub_le _ _
  have hphase (q : ℝ × ℝ) (hq : ‖q‖ ≤ t) :
      ‖sourceBilinearPhase q q x - 1‖ ≤ 2 * (t * X) := by
    rw [bilinearPhase_diagonal]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ((norm_momentumPairing_le q a).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hq ha (norm_nonneg _) ht.le) (by norm_num)
  have hG (q : ℝ × ℝ) : ‖G q‖ ≤ 12 / (P.sqrtDisc * t) := by
    refine (P.norm_shellMultiplier_le_scale c hc j hz w q).trans_eq ?_
    dsimp [t]
    field_simp [P.sqrtDisc_pos.ne', hc.ne']
  have hm (q : ℝ × ℝ) : ‖m q‖ ≤ B * ‖G q‖ := by
    by_cases hq : ‖q‖ ≤ t
    · have hφ : ‖sourceBilinearPhase q q x - sourceBilinearPhase p p x‖ ≤ 4 * (t * X) := by
        rw [show sourceBilinearPhase q q x - sourceBilinearPhase p p x =
            (sourceBilinearPhase q q x - 1) - (sourceBilinearPhase p p x - 1) by ring]
        refine (norm_sub_le _ _).trans ((add_le_add (hphase q hq) (hphase p hp)).trans_eq ?_)
        ring
      change ‖G q ^ 2 * _‖ ≤ _
      rw [norm_mul, norm_pow]
      calc
        _ = (‖G q‖ * ‖sourceBilinearPhase q q x - sourceBilinearPhase p p x‖) * ‖G q‖ := by ring
        _ ≤ (12 / (P.sqrtDisc * t) * (4 * (t * X))) * ‖G q‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hG q) hφ (norm_nonneg _) (by positivity [P.sqrtDisc_pos])) (norm_nonneg _)
        _ = _ := by
          dsimp only [B]
          field_simp [P.sqrtDisc_pos.ne', ht.ne']
          ring
    · have hcq : c ≤ (2 : ℝ) ^ j * planeNorm q := by
        have hq' : c / (2 : ℝ) ^ j < ‖q‖ := by simpa only [t, div_eq_mul_inv] using lt_of_not_ge hq
        rw [div_lt_iff₀ (by positivity)] at hq'
        rw [mul_comm] at hq'
        exact hq'.le.trans (mul_le_mul_of_nonneg_left (norm_le_planeNorm q)
          (show (0 : ℝ) ≤ 2 ^ j by positivity))
      have hh : G q = 0 := by
        have hcut : P.irShell c j q = 0 := by
          rw [P.irShell_scale c j]
          apply P.irShell_zero_eq_zero_of_le c hc
          simpa only [planeNorm_smul, abs_of_pos (show (0 : ℝ) < 2 ^ j by positivity)]
            using hcq
        simp [G, GMT20Parameters.shellMultiplier, absorbedShell, hcut]
      change ‖G q ^ 2 * _‖ ≤ _
      simp [hh]
  calc
    _ ≤ (L ^ 2)⁻¹ * ∑ n ∈ irModes c L, B * ‖G (adaptedMode L n)‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hm (adaptedMode L n)) (by positivity)
    _ = B * ((L ^ 2)⁻¹ * ∑ n ∈ irModes c L, ‖G (adaptedMode L n)‖) := by
      rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ B * (192 * c / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ j) :=
      mul_le_mul_of_nonneg_left (P.sum_norm_shellMultiplier_le_scale c hc hL j hz w) hB
    _ = _ := by
      dsimp only [B, t]
      field_simp [P.sqrtDisc_pos.ne', Real.pi_pos.ne']
      ring

end TiltedIsing.Impl.Reference.Packet7R1
