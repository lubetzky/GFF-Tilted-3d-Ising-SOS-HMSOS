-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeCoefficientFiniteMass
public import TiltedIsing.Impl.Reference.NativeCoefficientPlateau
import TiltedIsing.Impl.Reference.C3NativeOccurrenceTransport
import all TiltedIsing.Impl.Reference.C3SeedFourierTransport
import Mathlib.Tactic

/-! # The native coefficient lift at conserved receiving momenta -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock Packet7R1

/-- In the square C.3 chart the P-composed row and the pinned continuum row
have the same restored Fourier pairing at conserved receiving momenta. -/
theorem packet7C3NativeCoefficientLift_receivingFourier
    (G : AdaptedInfraredCutoffData) (j n : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius G / 2 * L)]
    (i : Fin (n + 1) → Fin (irDim (packet7InitialRadius G) L))
    (hi : ∀ l, i l ∈ lowShellModes (packet7InitialRadius G) L j)
    (α : Fin (n + 1) → Fin 4)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ x ∂μ.variation, x 0 = 0) :
    let c := packet7InitialRadius G
    let T := c / 2 * L
    let k l := ((irEquiv c L).symm (i l)).1.val
    let ε l := (referenceTorus_jetToLabel (α l)).2
    let F := packet7C3RetainedFourierPhase T k ε
    let U := μ.map (fun x => Sum.elim x Fin.elim0)
    let V := packet7C3SquareOccurrenceMeasure G
      (packet7C3NativeCoefficientLift G j (fun _ : Unit => n) (fun _ => μ) ())
    (∑ l, packet7C3RetainedPhaseSign (ε l) • referenceDensityShellMomentum T (k l)) = 0 →
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T V]) =
      ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U] := by
  intro c T k ε F U V hzero
  let P := packet7C3Parameters G
  let s := c / 2
  have hs : 0 < s := packet7C3PositionScale_pos G
  let q l := jetLabelSign (α l) • P.modeMomentum L (k l)
  have hk (l : Fin (n+1)) :
      referenceDensityShellMomentum T (k l) = s⁻¹ • adaptedMode L (k l) := by
    change adaptedMode (s * L) (k l) = s⁻¹ • adaptedMode L (k l)
    rw [nativeUVC3_adaptedMode_dilate s L hs hL, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hqChart (l : Fin (n+1)) :
      s⁻¹ • P.chartInv (q l) =
        -(packet7C3RetainedPhaseSign (ε l) • referenceDensityShellMomentum T (k l)) := by
    rw [hk]
    have hlinear : P.chartInv (q l) = jetLabelSign (α l) • adaptedMode L (k l) := by
      change P.chartLinearEquiv.symm (jetLabelSign (α l) • P.modeMomentum L (k l)) = _
      rw [map_smul, show P.chartLinearEquiv.symm (P.modeMomentum L (k l)) =
        adaptedMode L (k l) from P.chartInv_modeMomentum L _]
    rw [hlinear, jetLabelSign_eq_colour]
    cases h : ε l <;>
      simp only [ε] at h <;>
      simp [packet7C3RetainedPhaseSign, h, smul_neg]
  let e := (nativeUVC3PositionEquiv P s hs).symm
  let ν := μ.map (fun x => e ∘ x)
  let _ : IsFiniteMeasure ν.variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hνpin : ∀ᵐ x ∂ν.variation, x 0 = 0 :=
    referencePlanar_positionMap_pin e 0 μ hpin
  have hrows := packet7C3NativePComposition_summable_of_pinned G j n ν hνpin
  have hqzero : ∑ l, q l = 0 := by
    apply P.chartLinearEquiv.symm.injective
    rw [map_zero, map_sum]
    apply smul_right_injective (M := ℝ × ℝ) (inv_ne_zero hs.ne')
    change s⁻¹ • (∑ l, P.chartLinearEquiv.symm (q l)) = s⁻¹ • (0 : ℝ × ℝ)
    rw [smul_zero, Finset.smul_sum]
    change (∑ l, s⁻¹ • P.chartInv (q l)) = 0
    simp_rw [hqChart]
    rw [Finset.sum_neg_distrib, hzero, neg_zero]
  have hafter :=
    packet7C3NativeCoefficientLift_restoredRetainedFourier G j n L hL α k μ hpin
      (fun l => packet7C3NativeLowMode_signed_mem_samplingPlateau G j L (α l) (i l) (hi l))
      hqzero hzero hrows
  let _ : IsFiniteMeasure U.variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  change (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T V]) =
    (T : ℂ)^2 * ∫ᵛ x, (∏ l, o4WardSamplingPhase (s⁻¹ • P.chartInv (q l)) (x l))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ] at hafter
  rw [hafter, packet7C3RetainedFourierPhase_restored_eq_area_mul_pinned T Fact.out k ε hzero U]
  congr 1
  have hF : Measurable F := by
    unfold F packet7C3RetainedFourierPhase
    apply Finset.measurable_prod
    intro l _
    exact (show Continuous (fun x : ℝ × ℝ => Complex.exp
      (referenceDensityTorusRawFourierPhase T (k l)
        (packet7C3RetainedPhaseSign (ε l) • x))) by
      unfold referenceDensityTorusRawFourierPhase
      fun_prop).measurable.comp (measurable_pi_apply (Sum.inl l))
  have hmap : Measurable (fun x : Fin (n+1) → ℝ × ℝ => Sum.elim x (Fin.elim0 : Fin 0 → ℝ × ℝ)) := by
    apply Measurable.of_eval
    intro l
    cases l with
    | inl l => exact measurable_pi_apply l
    | inr l => exact Fin.elim0 l
  have hphase (x : Fin (n+1) → ℝ × ℝ) :
      F (Sum.elim x Fin.elim0) = ∏ l, o4WardSamplingPhase
        (s⁻¹ • P.chartInv (q l)) (x l) := by
    unfold F packet7C3RetainedFourierPhase
    apply Finset.prod_congr rfl
    intro l _
    rw [hqChart]
    unfold referenceDensityTorusRawFourierPhase o4WardSamplingPhase momentumPairing
    simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    congr 1
    ring
  have hint : μ.Integrable (F ∘ fun x => Sum.elim x Fin.elim0) := by
    apply Integrable.of_bound (hF.comp hmap).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun x => by
      change ‖F (Sum.elim x Fin.elim0)‖ ≤ 1
      rw [hphase]
      simp [norm_prod, o4WardSamplingPhase_norm]
  change _ = ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ;
    μ.map (fun x => Sum.elim x Fin.elim0)]
  rw [VectorMeasure.integral_map hmap hF.aestronglyMeasurable hint]
  exact congrArg (fun H => ∫ᵛ x, H x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) (funext hphase).symm

end TiltedIsing.Impl.Reference
