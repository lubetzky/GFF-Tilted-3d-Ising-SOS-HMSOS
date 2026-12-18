-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedRetainedFourier
public import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import Mathlib.Tactic

/-! # Pinned Fourier pairing and physical field normalization of the UV leaf -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

private theorem retainedPhase_integrable {f : ℕ} (T : ℝ) (n : Fin f → ℤ × ℤ) (ε : Fin f → Bool)
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    μ.Integrable (packet7C3RetainedFourierPhase T n ε) := by
  have hm : Measurable (packet7C3RetainedFourierPhase T n ε) := by
    unfold packet7C3RetainedFourierPhase
    apply Finset.measurable_prod
    intro i _
    have hc : Continuous (fun x : ℝ × ℝ => Complex.exp
        (referenceDensityTorusRawFourierPhase T (n i) (packet7C3RetainedPhaseSign (ε i) • x))) := by
      unfold referenceDensityTorusRawFourierPhase
      fun_prop
    exact hc.measurable.comp (measurable_pi_apply _)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  unfold packet7C3RetainedFourierPhase
  rw [norm_prod]
  simp only [referenceDensityTorusRawFourierPhase, neg_mul, Complex.norm_exp, Complex.neg_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_self, neg_zero, Real.exp_zero, Finset.prod_const_one, le_refl]

/-- The sum of ordinary restored Haar pairings at a neutral retained
word is the pinned signed Fourier sum. There is one restored area for
the coefficient, and one inverse area and field conversion per leg. -/
theorem packet7C3WardRetainedTest_pair_restored_eq_pinnedFourier
    (c L T : ℝ) [Fact (0 < T)] (hT : 0 < T) (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (i : Fin u.card → Fin (irDim c L)) (p : Fin u.card → Bool)
    (hu : ∀ k, u.orderEmbOfFin rfl k = phiIdx (i k) (p k))
    (μ : (Fin u.card → Bool × Bool) → VectorMeasure ((Fin u.card ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hμ : ∀ β, IsFiniteMeasure (μ β).variation) :
    let m k := (irEquiv c L).symm (i k)
    let labels k := (decide ((m k).2 = 1), !(p k))
    (∑ k, packet7C3RetainedPhaseSign (!(p k)) • referenceDensityShellMomentum T (m k).1.val) = 0 →
    (∑ β, ∫ᵛ x, packet7C3WardRetainedTest c L T a u β Fin.elim0 x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (μ β)]) =
      ((a⁻¹ * ((T : ℂ)^2)⁻¹)^u.card * (T : ℂ)^2 * (∏ k, if p k then (1 : ℂ) else -1)) *
        ∑ π : Equiv.Perm (Fin u.card), (π.sign : ℂ) *
          ∫ᵛ x, packet7C3RetainedFourierPhase T (fun k => (m (π k)).1.val) (fun k => !(p (π k))) x
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ (labels ∘ π)] := by
  classical
  intro m labels hzero
  let E := (a⁻¹ * ((T : ℂ)^2)⁻¹)^u.card * (∏ k, if p k then (1 : ℂ) else -1)
  let F (π : Equiv.Perm (Fin u.card)) := packet7C3RetainedFourierPhase T
    (fun k => (m (π k)).1.val) (fun k => !(p (π k)))
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hβ β :
      (∫ᵛ x, packet7C3WardRetainedTest c L T a u β Fin.elim0 x
        ∂[B; referenceUV_restoreCoefficient T (μ β)]) =
      E * ∑ π : Equiv.Perm (Fin u.card), if β = labels ∘ π then
        (π.sign : ℂ) * ((T : ℂ)^2 * (∫ᵛ x, F π x ∂[B; μ β])) else 0 := by
    let finitePinned := hμ β
    let R := referenceUV_restoreCoefficient T (μ β)
    let finiteRestored : IsFiniteMeasure R.variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le _ _)
    let Q (π : Equiv.Perm (Fin u.card)) x := (π.sign : ℂ) * (if β = labels ∘ π then F π x else 0)
    have hQ (π : Equiv.Perm (Fin u.card)) : R.Integrable (Q π) := by
      by_cases h : β = labels ∘ π
      · simpa only [Q, ite_eq_left h, F] using
          (retainedPhase_integrable T _ _ R).const_mul (π.sign : ℂ)
      · simp [Q, h]
    simp only [packet7C3WardRetainedTest_eq_fourierSum c L T a u i p hu]
    change (∫ᵛ x, E * ∑ π, Q π x ∂[B; R]) = _
    rw [referenceUV_pair_const_mul _ _
      (VectorMeasure.Integrable.fun_finsetSum _ (fun π _ => hQ π)),
      VectorMeasure.integral_finsetSum _ (fun π _ => hQ π)]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    by_cases h : β = labels ∘ π
    · simp only [Q, h, ite_true]
      rw [referenceUV_pair_const_mul _ _ (retainedPhase_integrable T _ _ R)]
      have hz := (Equiv.sum_comp π (fun k =>
        packet7C3RetainedPhaseSign (!(p k)) • referenceDensityShellMomentum T (m k).1.val)).trans hzero
      rw [← h]
      exact congrArg ((π.sign : ℂ) * ·)
        (packet7C3RetainedFourierPhase_restored_eq_area_mul_pinned T hT _ _ hz (μ β))
    · simp [Q, h]
  change (∑ β, ∫ᵛ x, packet7C3WardRetainedTest c L T a u β Fin.elim0 x
    ∂[B; referenceUV_restoreCoefficient T (μ β)]) = _
  simp_rw [hβ]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum (π : Equiv.Perm (Fin u.card)) :
      (∑ β, if β = labels ∘ π then (π.sign : ℂ) *
        ((T : ℂ)^2 * (∫ᵛ x, F π x ∂[B; μ β])) else 0) =
      (T : ℂ)^2 * ((π.sign : ℂ) * (∫ᵛ x, F π x ∂[B; μ (labels ∘ π)])) := by
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    ring
  simp_rw [hsum]
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  ring

/-- After removing the native inverse area per leg, the remaining
prefactor is the physical degree factor times the original torus area.
This identity applies to the exact inverse field conversion of the
ordinary UV restart. -/
theorem packet7C3SeedRetainedArea_eq_physicalFactor
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (f : ℕ) :
    let s := packet7InitialRadius G / 2
    let T := s*L
    let d : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹
    ((L : ℂ)^2)^f * ((d⁻¹ * ((T : ℂ)^2)⁻¹)^f * (T : ℂ)^2) =
      (L : ℂ)^2 * (packet7C3SeedPhysicalFactor G f : ℂ) := by
  intro s T d
  have hs : 0 < s := packet7C3PositionScale_pos G
  have hsqrt : Real.sqrt (s^3 * (packet7C3Parameters G).sqrtDisc) =
      s * Real.sqrt (infraredScale G.shell 0) := by
    rw [packet7C3SeedScale_eq G]
    change Real.sqrt (s^3 * (packet7C3Parameters G).sqrtDisc) =
      s * Real.sqrt (s * (packet7C3Parameters G).sqrtDisc)
    rw [show s^3 * (packet7C3Parameters G).sqrtDisc =
      s^2 * (s * (packet7C3Parameters G).sqrtDisc) by ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  have hT : (T : ℂ) = (s : ℂ) * (L : ℂ) := by simp [T]
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hleg : (L : ℂ)^2 * (d⁻¹ * ((T : ℂ)^2)⁻¹) =
      (Real.sqrt (infraredScale G.shell 0) : ℂ) / (s : ℂ) := by
    simp only [d, inv_inv, hsqrt, Complex.ofReal_mul, hT]
    field_simp
  rw [← mul_assoc, ← mul_pow, hleg, hT]
  change _ = (L : ℂ)^2 * ((s^2 * (Real.sqrt (infraredScale G.shell 0) / s)^f : ℝ) : ℂ)
  push_cast
  ring

end TiltedIsing.Impl.Reference
