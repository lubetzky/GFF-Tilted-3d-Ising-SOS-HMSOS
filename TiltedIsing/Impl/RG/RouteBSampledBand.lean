-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.RG.JointConvergenceCards
import TiltedIsing.Impl.RG.StatementCards
import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests
import TiltedIsing.Impl.RG.ReferenceLatticeUVSchwartzPoisson

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open MeasureTheory
open scoped FourierTransform RealInnerProductSpace SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem inverseFourier_translate_spectrum
    (F : 𝓢(ReferenceSamplingPlane, ℂ)) (u x : ReferenceSamplingPlane) :
    (𝓕⁻ (SchwartzMap.compSubConstCLM ℝ u (𝓕 F)) : 𝓢(ReferenceSamplingPlane, ℂ)) x =
      Complex.exp (↑(2 * Real.pi * inner ℝ u x) * Complex.I) * F x := by
  let G : 𝓢(ReferenceSamplingPlane, ℂ) := 𝓕 F
  have hInv : (𝓕⁻ G : 𝓢(ReferenceSamplingPlane, ℂ)) = F := by simp [G]
  rw [← congrArg (fun g : 𝓢(ReferenceSamplingPlane, ℂ) => g x) hInv]
  -- Keep the translated spectrum fixed while using the inverse transform of G.
  change (𝓕⁻ (SchwartzMap.compSubConstCLM ℝ u G) : 𝓢(ReferenceSamplingPlane, ℂ)) x =
    _ * (𝓕⁻ G : 𝓢(ReferenceSamplingPlane, ℂ)) x
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq', Real.fourierInv_eq']
  let f (y : ReferenceSamplingPlane) :=
    Complex.exp (↑(2 * Real.pi * inner ℝ (y + u) x) * Complex.I) * G y
  have h : (fun y => Complex.exp (↑(2 * Real.pi * inner ℝ y x) * Complex.I) *
      SchwartzMap.compSubConstCLM ℝ u G y) = fun y => f (y - u) := by
    funext y
    simp [f]
  simp only [smul_eq_mul]
  rw [h, integral_sub_right_eq_self]
  simp only [f, inner_add_left, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by ring

private theorem sampledProfiles_band_of_scale
    {m : ℕ} {ε R r : ℝ} {S : ℕ × ℕ → ℝ}
    {a : Fin m → EdgeSourceProfiles} (ha : Packet10UniformAnnularEdgeProfiles ε R S a)
    (k : ℕ+) (hk : R / ((k : ℕ) : ℝ) ≤ r) (i : Fin m) (t : Fin 3) :
    RouteBBandProfile r (fun z => packet9LatticeProfiles a k i (z,t)) := by
  let K : ℝ := (k : ℕ)
  have hK : 0 < K := Nat.cast_pos.mpr k.pos
  let A := packet9ComplexProfile (a i) k
  let F : 𝓢(ReferenceSamplingPlane, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (packet9Dilation k) (A t)
  have hEval (z : ℤ × ℤ) : packet9LatticeProfiles a k i (z,t) =
      K⁻¹ • F (WithLp.toLp 2 ![(z.1 : ℝ),(z.2 : ℝ)]) := by
    simp only [packet9LatticeProfiles, smoothSource_latticeProfile, F, A,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, packet9Dilation_apply]
    congr 4
    apply WithLp.ofLp_injective
    funext j
    fin_cases j <;> simp [referenceLatticePoint, finTwoArrowEquiv]
  refine ⟨(smoothSource_latticeProfile_summable_norm hK A).comp_injective
    (fun _ _ h => congrArg Prod.fst h), ?_⟩
  intro θ hθ
  let u : ReferenceSamplingPlane :=
    (2 * Real.pi)⁻¹ • WithLp.toLp 2 ![θ.1,-θ.2]
  let G : 𝓢(ReferenceSamplingPlane, ℂ) := SchwartzMap.compSubConstCLM ℝ u (𝓕 F)
  let M : 𝓢(ReferenceSamplingPlane, ℂ) := 𝓕⁻ G
  have hCharacter (z : ℤ × ℤ) :
      Complex.exp (↑(2 * Real.pi * inner ℝ
        (WithLp.toLp 2 ![(z.1 : ℝ),(z.2 : ℝ)] : ReferenceSamplingPlane) u) * Complex.I) =
      renormalizedLatticeCharacter θ (selectedPatchFourierCoord z) := by
    rw [renormalizedLatticeCharacter, mul_comm Complex.I]
    congr 2
    rw [show (2 * Real.pi * inner ℝ
        (WithLp.toLp 2 ![(z.1 : ℝ),(z.2 : ℝ)] : ReferenceSamplingPlane) u) =
        sourceMomentumDot θ (rgIntegerDisplacement (selectedPatchFourierCoord z)) by
      simp [u, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two, selectedPatchFourierCoord, rgIntegerDisplacement,
        sourceMomentumDot]
      field_simp [Real.pi_ne_zero]]
  have hRead (z : ℤ × ℤ) :
      packet9LatticeProfiles a k i (z,t) *
        renormalizedLatticeCharacter θ (selectedPatchFourierCoord z) =
      ((K⁻¹ : ℝ) : ℂ) * M (WithLp.toLp 2 ![(z.1 : ℝ),(z.2 : ℝ)]) := by
    have hChar := hCharacter z
    rw [real_inner_comm] at hChar
    rw [hEval, show M _ = _ from inverseFourier_translate_spectrum F u _,
      hChar, Complex.real_smul]
    ring
  have hPoisson := referenceLattice_shifted_poisson_schwartz M 0
  simp only [zero_add] at hPoisson
  simp_rw [hRead, tsum_mul_left, hPoisson]
  have hFT : (𝓕 M : 𝓢(ReferenceSamplingPlane, ℂ)) = G := by simp [M]
  have hZero (n : Fin 2 → ℤ) : G (referenceLatticePoint n) = 0 := by
    let v := referenceLatticePoint n - u
    let p : ReferenceSamplingPlane := (2 * Real.pi) • (K • v)
    have hFourier : G (referenceLatticePoint n) =
        (K ^ 2 : ℝ) • logKernelFourierTransform (a i k t) p := by
      change (𝓕 F : 𝓢(ReferenceSamplingPlane, ℂ)) v = _
      rw [SchwartzMap.fourier_coe]
      change 𝓕 (fun x : ReferenceSamplingPlane => A t (K⁻¹ • x)) v = _
      rw [packet9_fourier_dilate _ hK, logKernelFourierTransform_eq_mathlib]
      have hp : (2 * Real.pi)⁻¹ • p = K • v := by
        dsimp only [p]
        rw [smul_smul, inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_smul]
      rw [hp]
      rfl
    rw [hFourier]
    have hOutside : R < ‖p‖ := by
      let g : ℝ × ℝ := (2 * Real.pi * (n 0 : ℝ), 2 * Real.pi * (-(n 1 : ℤ) : ℝ))
      have hg : InfraredReciprocalMomentum g := ⟨n 0, -(n 1), by simp [g]⟩
      have hp₀ : p.ofLp 0 = -(K * (θ - g).1) := by
        change _ = -(K * (θ.1 - g.1))
        simp [p, v, u, referenceLatticePoint, g]
        field_simp [Real.pi_ne_zero]
        ring
      have hp₁ : p.ofLp 1 = K * (θ - g).2 := by
        change _ = K * (θ.2 - g.2)
        simp [p, v, u, referenceLatticePoint, g]
        field_simp [Real.pi_ne_zero]
        ring
      have h₀ : |(θ - g).1| ≤ ‖p‖ / K := by
        apply (le_div_iff₀ hK).mpr
        have h : |p.ofLp 0| ≤ ‖p‖ := by simpa using PiLp.norm_apply_le p 0
        rw [hp₀, abs_neg, abs_mul, abs_of_pos hK, mul_comm K] at h
        exact h
      have h₁ : |(θ - g).2| ≤ ‖p‖ / K := by
        apply (le_div_iff₀ hK).mpr
        have h : |p.ofLp 1| ≤ ‖p‖ := by simpa using PiLp.norm_apply_le p 1
        rw [hp₁, abs_mul, abs_of_pos hK, mul_comm K] at h
        exact h
      have hp : ‖θ - g‖ ≤ ‖p‖ / K := by
        simpa only [Prod.norm_def, Real.norm_eq_abs] using max_le h₀ h₁
      exact (div_lt_div_iff_of_pos_right hK).mp (hk.trans_lt ((hθ g hg).trans_le hp))
    have hNot : p ∉ Function.support (fun q => logKernelFourierTransform (a i k t) q) := by
      intro hp
      exact (not_lt_of_ge ((ha.2.2.2.1 i k t) (subset_closure hp)).2) hOutside
    rw [Function.notMem_support.mp hNot, smul_zero]
  simp_rw [hFT, hZero, zero_mul, tsum_zero, mul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
