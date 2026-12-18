-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardLabelledWeight
public import TiltedIsing.Impl.Reference.C3AnnularCanonicalDensity
import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedFourier
import Mathlib.Tactic

/-! # Periodized Ward source insertions on the transported C.3 carrier

The signed field conversion is applied to the point density before
testing. Haar orthogonality then gives the Ward Fourier insertion with
the area and initial density normalization of the selected chart.
-/

public section

open MeasureTheory
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- The spatial trigonometric polynomial with the prescribed normalized
Fourier coefficients. Its index set can be fixed before the UV cutoff. -/
@[expose] noncomputable def packet7C3WardSpatialProfile (T : ℝ)
    (S : Finset (ℤ × ℤ)) (a : (ℤ × ℤ) → ℂ) (z : ReferenceUVSquareTorus T) : ℂ :=
  ∑ k ∈ S, a k * referenceUV_densityPhase T (-k) z

theorem packet7C3WardSpatialProfile_continuous (T : ℝ)
    (S : Finset (ℤ × ℤ)) (a : (ℤ × ℤ) → ℂ) :
    Continuous (packet7C3WardSpatialProfile T S a) := by
  unfold packet7C3WardSpatialProfile
  apply continuous_finsetSum
  intro k _
  unfold referenceUV_densityPhase
  exact (((fourier _).continuous.comp continuous_fst).mul
    ((fourier _).continuous.comp continuous_snd)).const_mul _

private theorem wardDensityPhase_mul (T : ℝ) (p q : ℤ × ℤ)
    (z : ReferenceUVSquareTorus T) :
    referenceUV_densityPhase T p z * referenceUV_densityPhase T q z =
      referenceUV_densityPhase T (p+q) z := by
  simp only [referenceUV_densityPhase, Prod.fst_add, Prod.snd_add, neg_add, fourier_add]
  ring

/-- The profile extracts a single transfer with the unnormalized Haar
factor of the transported torus. -/
theorem packet7C3WardSpatialProfile_fourier (T : ℝ) [Fact (0 < T)]
    (S : Finset (ℤ × ℤ)) (a : (ℤ × ℤ) → ℂ) (p : ℤ × ℤ) :
    referenceUV_potentialFourier T (packet7C3WardSpatialProfile T S a) p =
      if p ∈ S then (T : ℂ)^2 * a p else 0 := by
  unfold referenceUV_potentialFourier
  simp only [packet7C3WardSpatialProfile, Finset.sum_mul, mul_assoc, wardDensityPhase_mul]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, referenceUV_densityPhase_integral, mul_ite, mul_zero]
    by_cases hp : p ∈ S
    · rw [ite_eq_left hp, Finset.sum_eq_single_of_mem p hp]
      · simp [mul_comm]
      · intro k _ hk
        simp [neg_add_eq_sub, sub_eq_zero, Ne.symm hk]
    · rw [ite_eq_right hp]
      apply Finset.sum_eq_zero
      intro k hk
      have hkp : p ≠ k := fun h => hp (h ▸ hk)
      simp [neg_add_eq_sub, sub_eq_zero, hkp]
  · intro k _
    have h : Continuous (referenceUV_densityPhase T (-k+p)) := by
      unfold referenceUV_densityPhase
      exact ((fourier _).continuous.comp continuous_fst).mul
        ((fourier _).continuous.comp continuous_snd)
    exact (h.const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem wardDensityPhase_dilate (G : AdaptedInfraredCutoffData)
    (s L : ℝ) (hs : 0 < s) (hL : 0 < L) (p : ℤ × ℤ) (x : ℝ × ℝ) :
    packet7C3WardDensityPhase G L p x =
      referenceUV_densityPhase (s*L) p
        (referenceUV_toSquareTorus (s*L) (s • (packet7C3Parameters G).chartTranspose x)) := by
  rw [referenceUV_densityPhase_toSquareTorus]
  unfold packet7C3WardDensityPhase referenceDensityTorusDifferencePhase
  rw [(packet7C3Parameters G).dot_chart]
  congr 1
  simp only [dot, packet7C3WardPeriodicMode, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Complex.ofReal_add]
  push_cast
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  field_simp

private theorem wardIntegrateDensityPolynomial {m : ℕ} (T : ℝ) [Fact (0 < T)]
    (S D : Finset (ℤ × ℤ)) (a : (ℤ × ℤ) → ℂ) (ha : ∀ k ∉ S, a k = 0)
    (v : (ℤ × ℤ) → Algebra m) :
    (∫ z : ReferenceUVSquareTorus T, packet7C3WardSpatialProfile T S a z •
      ∑ k ∈ D, referenceUV_densityPhase T k z • v k) =
      (T : ℂ)^2 • ∑ k ∈ D, a k • v k := by
  let fieldAdd : IsTopologicalAddGroup (Algebra m) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  let scalarBound : IsBoundedSMul ℂ (Algebra m) :=
    IsBoundedSMul.of_norm_smul_le NormedAlgebra.norm_smul_le
  let fieldSMul : ContinuousSMul ℂ (Algebra m) := IsBoundedSMul.continuousSMul
  let f (k : ℤ × ℤ) (z : ReferenceUVSquareTorus T) :=
    (packet7C3WardSpatialProfile T S a z * referenceUV_densityPhase T k z) • v k
  have hf (k : ℤ × ℤ) : Integrable (f k) := by
    have h : Continuous (referenceUV_densityPhase T k) := by
      unfold referenceUV_densityPhase
      exact ((fourier _).continuous.comp continuous_fst).mul
        ((fourier _).continuous.comp continuous_snd)
    exact (((packet7C3WardSpatialProfile_continuous T S a).mul h).smul
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ z, ∑ k ∈ D, f k z := by simp only [Finset.smul_sum, smul_smul, f]
    _ = ∑ k ∈ D, ∫ z, f k z := integral_finsetSum D (fun k _ => hf k)
    _ = _ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (∫ z, f k z) =
        referenceUV_potentialFourier T (packet7C3WardSpatialProfile T S a) k • v k from
        integral_smul_const _ _, packet7C3WardSpatialProfile_fourier]
      by_cases hk : k ∈ S
      · simp [hk, smul_smul]
      · simp [hk, ha k hk]

/-- An actual tested native insertion becomes the same spatial Fourier
profile on the transported carrier. The area factor uses the original
period in the insertion and the transported period in the Haar integral.
The profile and its two masks can be used for either chirality. -/
theorem packet7C3WardTestedDensity_eq_transportedSpatial
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (g : ℂ) (ω : ℤˣ) (S : Finset (ℤ × ℤ)) (a : (ℤ × ℤ) → ℂ)
    (ha : ∀ p ∉ S, a p = 0) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let N : ℤ := (M : ℤ)+k+1
    let T := s*L
    let hT := mul_pos hs hL
    let b := gmt20NativeUVRadius N
    let m := irDim b L
    let E := referenceDensityTorusFieldModeEquiv T hT (M+1)
    let e := ((irEquiv b L).symm.toEmbedding.trans
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans E.toEmbedding
    let c : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let keep i := nativeUVC3TopCutoff T top M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
    let R := ExteriorAlgebra.map (packet7C3FourierMask keep)
    let F := (ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e c)).comp (gmt20NativeUVBareColourMap m)
    let J := packet7C3WardSpatialProfile T S a
    F (packet7C3WardTestedDensity G g L N ω a) =
      ((s : ℂ) * (L : ℂ)^2 / ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity G g ω)) •
        R (∫ z : ReferenceUVSquareTorus T,
          J z • referenceUV_densityOnTorus T hT (M+1) (decide (ω = 1)) z) := by
  intro s P N T hT b m E e c keep R F J
  let A := packet7C3WardTransferSet L N
  let v p := F (packet7C3WardDensityMode G L N ω p)
  let d := (s : ℂ) / (P.sqrtDisc : ℂ)
  let ρ := referenceUV_densityOnTorus T hT (M+1) (decide (ω = 1))
  have hρ : Continuous ρ := referenceUV_densityOnTorus_continuous T hT (M+1) _
  have heq (z : ReferenceUVSquareTorus T) :
      (∑ p ∈ A, referenceUV_densityPhase T p z • v p) = d • R (ρ z) := by
    let y := referenceUV_squareCellLift T z
    let x := P.chartInvTranspose (s⁻¹ • y)
    have hx : s • P.chartTranspose x = y := by
      rw [show x = P.chartInvTranspose (s⁻¹ • y) from rfl,
        P.chartTranspose_chartInvTranspose, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    have hz : referenceUV_toSquareTorus T (s • P.chartTranspose x) = z := by
      rw [hx]
      exact referenceUV_squareCellLift_quotient T z
    have hv := packet7C3_bareDensity_eq_maskedTorusDensity G L hL k hs hk top M htop ω x
    change F (packet7C3PointField G L N true ω x * packet7C3PointField G L N false ω x) =
      d • R (ρ (referenceUV_toSquareTorus T (s • P.chartTranspose x))) at hv
    rw [packet7C3Ward_pointDensity_eq_fourierSum, hz] at hv
    simp only [map_sum, map_smul] at hv
    change referenceUV_toSquareTorus (s*L) (s • (packet7C3Parameters G).chartTranspose x) = z at hz
    simpa only [wardDensityPhase_dilate G s L hs hL, hz, A, v] using hv
  have hJ : Continuous J := packet7C3WardSpatialProfile_continuous T S a
  let n := Fintype.card (ReferenceDensityTorusFieldMode T hT (M+1))
  let fieldAdd : IsTopologicalAddGroup (Algebra n) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  let scalarBound : IsBoundedSMul ℂ (Algebra n) :=
    IsBoundedSMul.of_norm_smul_le NormedAlgebra.norm_smul_le
  let fieldSMul : ContinuousSMul ℂ (Algebra n) := IsBoundedSMul.continuousSMul
  let R' : Algebra n →L[ℂ] Algebra n := R.toLinearMap.toContinuousLinearMap
  have hint : Integrable (fun z => J z • ρ z) :=
    (hJ.smul hρ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htotal :
      (T : ℂ)^2 • ∑ p ∈ A, a p • v p =
        d • R (∫ z : ReferenceUVSquareTorus T, J z • ρ z) := by
    calc
      _ = ∫ z : ReferenceUVSquareTorus T, J z •
          ∑ p ∈ A, referenceUV_densityPhase T p z • v p :=
        (wardIntegrateDensityPolynomial T S A a ha v).symm
      _ = ∫ z : ReferenceUVSquareTorus T, d • R (J z • ρ z) := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [heq, map_smul, smul_comm (J z) d]
      _ = _ := (d • R').integral_comp_comm hint
  have hT' : (T : ℂ)^2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hT.ne')
  have hsum : (∑ p ∈ A, a p • v p) =
      (((T : ℂ)^2)⁻¹ * d) • R (∫ z : ReferenceUVSquareTorus T, J z • ρ z) := by
    rw [← smul_smul, ← htotal, smul_smul, inv_mul_cancel₀ hT', one_smul]
  change F (((L : ℂ)^2 / packet7C3WardInitialDensity G g ω) •
    ∑ p ∈ A, a p • packet7C3WardDensityMode G L N ω p) = _
  simp only [map_smul, map_sum]
  change ((L : ℂ)^2 / packet7C3WardInitialDensity G g ω) • (∑ p ∈ A, a p • v p) = _
  rw [hsum, smul_smul]
  congr 1
  simp only [d, div_eq_mul_inv, mul_inv_rev]
  ring

end TiltedIsing.Impl.Reference
