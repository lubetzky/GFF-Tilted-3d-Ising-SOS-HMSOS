-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopFourierBand
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
import Mathlib.Tactic

/-! # Fourier units for the selected annular marked coefficient -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

/-- In the scaled square torus, the phase of a native point field is the
canonical black phase for the minus generator and the white phase for
the plus generator. The position transforms by the transpose chart. -/
theorem packet7C3_modePhase_dilate (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s)
    (hL : 0 < L) (n : ℤ × ℤ) (x : ℝ × ℝ) (plus : Bool) :
    let y := s • P.chartTranspose x
    P.modePhase L plus n x =
      Complex.exp (referenceDensityTorusRawFourierPhase (s*L) n (if plus then -y else y)) := by
  intro y
  have he : dot (P.modeMomentum L n) x = dot (adaptedMode (s*L) n) y := by
    rw [modeMomentum, P.dot_chart, nativeUVC3_adaptedMode_dilate s L hs hL n]
    simp only [dot, y, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [modePhase, he]
  congr 1
  change _ = -Complex.I * (dot (adaptedMode (s*L) n) (if plus then -y else y) : ℂ)
  cases plus <;> simp [dot, mul_add]

/-- The sign and scale of the native covariance on each Fourier label
agree with the canonical transported UV band. The factor on each
generator pair is (s^{-3}/\sqrt{\Delta}) in the old Fourier units. -/
theorem packet7C3_uvCovariance_eq_topBand
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (N : ℤ)
    (top : NativeUVC3TopDilation) (M : ℕ)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L N n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (i : Fin (irDim (gmt20NativeUVRadius N) L)) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let T := s * L
    let a := (irEquiv (gmt20NativeUVRadius N) L).symm i
    gmt20NativeUVCovariance P packet7C3UVProfile (packet7InitialRadius G) L N i =
      (((s : ℂ)^3 * (P.sqrtDisc : ℂ))⁻¹) *
        ((T : ℂ)^2 * nativeUVC3TopBandMultiplier T top 0 M (decide (a.2 = 1)) a.1.val) := by
  intro s P T a
  let n := a.1.val
  let p := adaptedMode T n
  have hs : 0 < s := by
    unfold s packet7InitialRadius
    exact div_pos (div_pos (mul_pos (by norm_num) G.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos G))) (by norm_num)
  have htop' : GMT17Native.chartProfile (s * (2 : ℝ)^(-N) * planeNorm p) =
      nativeUVC3TopCutoff T top M n := by
    rw [← nativeUVC3_uvCutoff_dilate s L hs hL, nativeUVC3ScaleCutoff_eq_uvCutoff]
    exact htop n
  have hir : P.irCutoff 2 0 p = nativeUVC3ScaleCutoff T 0 n := by
    simp [irCutoff, irProfile, nativeUVC3ScaleCutoff, P, packet7C3Parameters, p]
    rfl
  have hd : P.dispersion a.2 (P.chart p) = (P.sqrtDisc : ℂ) *
      referenceDensityShellDispersion (decide (a.2 = 1)) p := by
    rw [P.dispersion_chart]
    rcases Int.units_eq_one_or a.2 with h | h <;>
      norm_num [h, referenceDensityShellDispersion, referenceDensityDiracDispersion,
        Complex.mul_re, Complex.mul_im]
  rw [packet7C3_uvCovariance_dilate G L hL N]
  change ((s : ℂ)^3)⁻¹ * ((T : ℂ)^2 *
    ((GMT17Native.chartProfile (s * (2 : ℝ)^(-N) * planeNorm p) - P.irCutoff 2 0 p : ℝ) : ℂ) /
      P.dispersion a.2 (P.chart p)) = _
  rw [htop', hir, hd, nativeUVC3TopBandMultiplier]
  change _ = (((s : ℂ)^3 * (P.sqrtDisc : ℂ))⁻¹) *
    ((T : ℂ)^2 * (((nativeUVC3TopCutoff T top M n - nativeUVC3ScaleCutoff T 0 n : ℝ) : ℂ) /
      referenceDensityShellDispersion (decide (a.2 = 1)) p))
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The cofinal choice of indices supplies the carrier inclusion
and the exact multiplier on the same real upper dilation. -/
theorem packet7C3_selectedTopCarrier (G : AdaptedInfraredCutoffData) :
    let s := packet7InitialRadius G / 2
    0 < s ∧ ∃ k : ℤ, (2 : ℝ)^k ≤ s ∧ ∃ top : NativeUVC3TopDilation,
      ∀ (L : ℝ), 0 < L → ∀ (M : ℕ) (n : ℤ × ℤ),
        (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
          nativeUVC3TopCutoff (s*L) top M n := by
  intro s
  have hs : 0 < s := by
    unfold s packet7InitialRadius
    exact div_pos (div_pos (mul_pos (by norm_num) G.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos G))) (by norm_num)
  obtain ⟨k, hlo, hhi⟩ := nativeUVC3_dyadicShift_exists s hs
  have hp : 0 < (2 : ℝ)^(k+1) := by positivity
  have hk : (2 : ℝ)^(k+1) = 2 * (2 : ℝ)^k := by
    rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
  let top : NativeUVC3TopDilation := ⟨s / (2 : ℝ)^(k+1), by
    refine ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr (by simpa using hhi)⟩
    rw [hk]
    linarith only [hlo]⟩
  refine ⟨hs, k, hlo, top, fun L hL M n => ?_⟩
  rw [← nativeUVC3ScaleCutoff_eq_uvCutoff, nativeUVC3_uvCutoff_dilate s L hs hL]
  have he : -((M : ℤ)+k+1) = -(M : ℤ) - (k+1) := by omega
  unfold nativeUVC3TopCutoff
  rw [he, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  change s * (_ / (2 : ℝ)^(k+1)) * planeNorm (adaptedMode (s*L) n) =
    s / (2 : ℝ)^(k+1) * _ * planeNorm (adaptedMode (s*L) n)
  ring

/-- All old carrier labels embed in the transported partial-top carrier
when the original cutoff index is translated by `k+1`. Inactive old
labels may survive this embedding. -/
theorem packet7C3_uvMode_mem_topCarrier (s L : ℝ) (hs : 0 < s) (hL : 0 < L)
    (k : ℤ) (hk : (2 : ℝ)^k ≤ s) (M : ℕ) (n : ℤ × ℤ)
    (hn : n ∈ irModes (gmt20NativeUVRadius ((M : ℤ)+k+1)) L) :
    n ∈ referenceDensityRetainedModeSet (s*L) (M+1) := by
  have hnorm := (Finset.mem_filter.mp hn).2
  rw [nativeUVC3_adaptedMode_dilate s L hs hL n, planeNorm_smul, abs_of_pos hs] at hnorm
  have hrad : gmt20NativeUVRadius ((M : ℤ)+k+1) =
      (2 : ℝ)^k * (2*(2 : ℝ)^(M+1)) := by
    unfold gmt20NativeUVRadius
    rw [show (M : ℤ)+k+1+1 = k + (M+1 : ℕ) + 1 by push_cast; ring,
      zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_one, zpow_natCast]
    ring
  rw [hrad] at hnorm
  rw [nativeUVC3_mem_retainedModeSet_iff]
  change planeNorm (adaptedMode (s*L) n) < _
  apply (mul_lt_mul_iff_right₀ hs).mp
  exact hnorm.trans_le (mul_le_mul_of_nonneg_right hk (by positivity))

/-- The old mode and chirality identify a unique slot of the scaled
canonical carrier. The embedding is independent of the active masks. -/
noncomputable def packet7C3_uvMode_topEmbedding
    (s L : ℝ) (hs : 0 < s) (hL : 0 < L) (k : ℤ) (hk : (2 : ℝ)^k ≤ s) (M : ℕ) :
    IRPair (gmt20NativeUVRadius ((M : ℤ)+k+1)) L ↪
      ReferenceDensityTorusFieldMode (s*L) (mul_pos hs hL) (M+1) where
  toFun a := (decide (a.2 = 1),
    ⟨a.1.val, packet7C3_uvMode_mem_topCarrier s L hs hL k hk M a.1.val a.1.property⟩)
  inj' := by
    intro a b h
    refine Prod.ext (Subtype.ext (congrArg (fun x => x.2.val) h)) ?_
    have hχ := congrArg Prod.fst h
    change decide (a.2 = 1) = decide (b.2 = 1) at hχ
    rcases Int.units_eq_one_or a.2 with ha | ha <;> rcases Int.units_eq_one_or b.2 with hb | hb <;>
      simp_all

/-- The covariance matrix in the coordinates of the native algebra is
the pulled-back transported band with the exact scalar factor. -/
theorem packet7C3_uvCovariance_eq_topSubmatrix
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    (top : NativeUVC3TopDilation) (M : ℕ)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let N : ℤ := (M : ℤ)+k+1
    let T := s*L
    let e := fun i => referenceDensityTorusFieldModeEquiv T (mul_pos hs hL) (M+1)
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M ((irEquiv (gmt20NativeUVRadius N) L).symm i))
    Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile (packet7InitialRadius G) L N) =
      (((s : ℂ)^3 * (P.sqrtDisc : ℂ))⁻¹) •
        (nativeUVC3TopBandCovariance T (mul_pos hs hL) top 0 M).submatrix e e := by
  intro s P N T e
  have he : Function.Injective e :=
    (referenceDensityTorusFieldModeEquiv T (mul_pos hs hL) (M+1)).injective.comp
      ((packet7C3_uvMode_topEmbedding s L hs hL k hk M).injective.comp
        (irEquiv (gmt20NativeUVRadius N) L).symm.injective)
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul,
      nativeUVC3TopBandCovariance, referenceDensityTorusDecode, e, Equiv.symm_apply_apply]
    exact packet7C3_uvCovariance_eq_topBand G L hL N top M htop i
  · simp only [Matrix.diagonal_apply_ne _ h, Matrix.smul_apply, Matrix.submatrix_apply,
      nativeUVC3TopBandCovariance, Matrix.diagonal_apply_ne _ (fun hj => h (he hj)), smul_zero]

/-- After the length change, an ordered density pair carries the factor
(s/\sqrt{\Delta}). The minus on the native negative generator cancels
the sign from exchanging the two generators to canonical density order. -/
theorem packet7C3_density_modeFactor (s L Δroot : ℝ) (hs : 0 < s) (hL : 0 < L)
    (hΔ : 0 < Δroot) :
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * Δroot) : ℂ)⁻¹
    (-((((L : ℂ)^2)⁻¹)^2 * a * (-a)) =
      ((s : ℂ) / (Δroot : ℂ)) * (((T : ℂ)^2)⁻¹)^2) := by
  intro T a
  have ha : a*a = ((s : ℂ)^3 * (Δroot : ℂ))⁻¹ := by
    dsimp only [a]
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  rw [show ∀ X z : ℂ, -(X*z*(-z)) = X*(z*z) by intros; ring, ha]
  dsimp [T]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne', Complex.ofReal_ne_zero.mpr hL.ne',
    Complex.ofReal_ne_zero.mpr hΔ.ne']

end TiltedIsing.Impl.Reference
