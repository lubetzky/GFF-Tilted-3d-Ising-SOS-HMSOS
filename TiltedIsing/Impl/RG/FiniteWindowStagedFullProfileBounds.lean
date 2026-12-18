-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialProfileLimit
import TiltedIsing.Impl.RG.FiniteWindowStagedProfileImageBounds
import TiltedIsing.Impl.RG.SourceTransportComparison
import TiltedIsing.Impl.RG.ReferenceLatticeUVSchwartzPoisson
import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import Mathlib.Tactic

/-! # Full Schwartz profile bounds for the stage-zero test -/

public section

open MeasureTheory Filter Set
open scoped ENNReal SchwartzMap FourierTransform

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1

private noncomputable def spectralChart (D : AdaptedInfraredCutoffData) :
    ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane :=
  let Q := packet7C3Parameters D
  let E : ReferenceSamplingPlane ≃ₗ[ℝ] ReferenceSamplingPlane :=
    { toFun := fun x => referencePairCoordinates.symm (Q.chart (referencePairCoordinates x))
      invFun := fun x => referencePairCoordinates.symm (Q.chartInv (referencePairCoordinates x))
      left_inv := fun x => by
        change referencePairCoordinates.symm (Q.chartInv (referencePairCoordinates (referencePairCoordinates.symm (Q.chart (referencePairCoordinates x))))) = x
        rw [ContinuousLinearEquiv.apply_symm_apply, chartInv_chart, ContinuousLinearEquiv.symm_apply_apply]
      right_inv := fun x => by
        change referencePairCoordinates.symm (Q.chart (referencePairCoordinates (referencePairCoordinates.symm (Q.chartInv (referencePairCoordinates x))))) = x
        rw [ContinuousLinearEquiv.apply_symm_apply, chart_chartInv, ContinuousLinearEquiv.symm_apply_apply]
      map_add' := fun x y => by
        apply WithLp.ofLp_injective
        funext i
        fin_cases i <;>
          simp [referencePairCoordinates, chart, mul_add] <;> ring
      map_smul' := fun t x => by
        apply WithLp.ofLp_injective
        funext i
        fin_cases i <;>
          simp [referencePairCoordinates, chart] <;> ring }
  E.toContinuousLinearEquiv

private noncomputable def scaledSpectralChart (D : AdaptedInfraredCutoffData) :
    ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane :=
  let s := packet7InitialRadius D/2
  let hs : 0 < s := packet7C3PositionScale_pos D
  (LinearEquiv.smulOfNeZero ℝ ReferenceSamplingPlane s hs.ne').toContinuousLinearEquiv.trans
    (spectralChart D)

private noncomputable def planeProfile (D : AdaptedInfraredCutoffData)
    (J : 𝓢(ReferenceSamplingPlane, ℂ)) : 𝓢(ReferenceSamplingPlane, ℂ) :=
  𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaledSpectralChart D) (𝓕 J))

private theorem spatialProfile_images (D : AdaptedInfraredCutoffData)
    (J : 𝓢(ReferenceSamplingPlane, ℂ)) {L : ℝ} (hL : 0 < L) :
    let s := packet7InitialRadius D/2
    let T := s*L
    ∀ x : ℝ × ℝ,
      (∑' n, packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J) n *
        referenceUV_densityPhase T (-n) (referenceUV_toSquareTorus T x)) =
      ∑' n : ℤ × ℤ, (s : ℂ)^2 * planeProfile D J
        (referencePairCoordinates.symm (x + (T*(n.1 : ℝ), T*(n.2 : ℝ)))) := by
  intro s T x
  have hs : 0 < s := packet7C3PositionScale_pos D
  have hT : 0 < T := mul_pos hs hL
  let E := (LinearEquiv.smulOfNeZero ℝ ReferenceSamplingPlane T hT.ne' :
    ReferenceSamplingPlane ≃ₗ[ℝ] ReferenceSamplingPlane).toContinuousLinearEquiv
  let F := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ E (planeProfile D J)
  let a : Fin 2 → ℝ := ![x.1/T, x.2/T]
  have h := referenceLattice_shifted_poisson_schwartz F a
  have hleft (n : ℤ × ℤ) :
      F (WithLp.toLp 2 (a + ![(n.1 : ℝ), (n.2 : ℝ)])) =
        planeProfile D J (referencePairCoordinates.symm (x + (T*(n.1 : ℝ), T*(n.2 : ℝ)))) := by
    change planeProfile D J
      (T • (WithLp.toLp 2 (a + ![(n.1 : ℝ), (n.2 : ℝ)]) : ReferenceSamplingPlane)) = _
    congr 1
    apply WithLp.ofLp_injective
    funext i
    fin_cases i <;> simp [a, referencePairCoordinates, mul_add] <;> field_simp [hT.ne']
  simp_rw [hleft] at h
  let e := finTwoArrowEquiv ℤ
  have hh := h.trans (e.symm.tsum_eq _).symm
  have hterm (n : ℤ × ℤ) :
      (s : ℂ)^2 * (𝓕 F (referenceLatticePoint (e.symm n)) *
        UnitAddTorus.mFourier (e.symm n) (fun i => (a i : UnitAddCircle))) =
      packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J) n *
        referenceUV_densityPhase T (-n) (referenceUV_toSquareTorus T x) := by
    have hmode : scaledSpectralChart D (T⁻¹ • referenceLatticePoint (e.symm n)) =
        (2 * Real.pi)⁻¹ • referencePairCoordinates.symm
          ((packet7C3Parameters D).chart (packet7C3WardPeriodicMode L n)) := by
      change referencePairCoordinates.symm ((packet7C3Parameters D).chart
        (referencePairCoordinates (s • (T⁻¹ • referenceLatticePoint (e.symm n))))) = _
      rw [smul_smul]
      apply WithLp.ofLp_injective
      funext i
      fin_cases i <;>
        simp [e, finTwoArrowEquiv, referencePairCoordinates, referenceLatticePoint,
          packet7C3WardPeriodicMode, chart, T] <;>
        field_simp [hL.ne', hs.ne', Real.pi_ne_zero]
    have hf : 𝓕 F (referenceLatticePoint (e.symm n)) =
        (T : ℂ)⁻¹ ^ 2 * packet8ProfileFourier J (chart (packet7C3Parameters D)
          (packet7C3WardPeriodicMode L n)) := by
      rw [SchwartzMap.fourier_coe]
      change 𝓕 (fun y => planeProfile D J (T • y)) _ = _
      have hd := packet9_fourier_dilate (planeProfile D J) (inv_pos.mpr hT)
        (referenceLatticePoint (e.symm n))
      simp only [inv_inv] at hd
      rw [hd, ← SchwartzMap.fourier_coe]
      simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv]
      have hPoint (y : ℝ × ℝ) :
          referencePairCoordinates.symm y = WithLp.toLp 2 ![y.1, y.2] := by
        apply WithLp.ofLp_injective
        funext i
        fin_cases i <;> rfl
      simp only [planeProfile, FourierTransform.fourier_fourierInv_eq,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply, hmode, packet8ProfileFourier,
        Function.comp_apply, hPoint, SchwartzMap.fourier_coe]
    have hp : UnitAddTorus.mFourier (e.symm n) (fun i => (a i : UnitAddCircle)) =
        referenceUV_densityPhase T (-n) (referenceUV_toSquareTorus T x) := by
      simp [UnitAddTorus.mFourier, referenceUV_densityPhase, referenceUV_toSquareTorus,
        e, finTwoArrowEquiv, a, Fin.prod_univ_two]
      congr 1 <;> congr 1 <;> ring
    rw [hf, hp, packet7C3WardPeriodizedFourier]
    have hcT : (T : ℂ) = (s : ℂ) * (L : ℂ) := by simp [T]
    rw [hcT]
    have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp [hsc, hLc]
  rw [tsum_mul_left, hh, ← tsum_mul_left]
  simp_rw [hterm]

/-- At fixed chart and test, the complete stage-zero Fourier profile has
an absolute integral and a supremum bounded uniformly for all side lengths at least one. -/
theorem packet9StageZero_fullProfile_norms (D : AdaptedInfraredCutoffData)
    (J : 𝓢(ReferenceSamplingPlane, ℂ)) :
    let s := packet7InitialRadius D / 2
    ∃ B P : ℝ, ∀ L, ∀ hL : 0 < L, 1 ≤ s * L →
      let T := s * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7C3PositionScale_pos D) hL⟩
      let f := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J)
      let Z (x : ReferenceUVSquareTorus T) := ∑' q, f q * referenceUV_densityPhase T (-q) x
      (∫⁻ x, ‖Z x‖ₑ) ≤ ENNReal.ofReal B ∧ ∀ x, ‖Z x‖ ≤ P := by
  intro s
  let F : 𝓢(ReferenceSamplingPlane, ℂ) := ((s : ℂ)^2) • planeProfile D J
  obtain ⟨B, P, hBound⟩ := packet9_periodizedSchwartzProfile_norms_of_images F
  refine ⟨B, P, fun L hL hSide => ?_⟩
  let T := s * L
  letI : Fact (0 < T) := ⟨mul_pos (packet7C3PositionScale_pos D) hL⟩
  apply hBound T hSide
  intro z
  have h := spatialProfile_images D J hL (referenceUV_squareCellLift T z)
  rw [referenceUV_squareCellLift_quotient] at h
  exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
