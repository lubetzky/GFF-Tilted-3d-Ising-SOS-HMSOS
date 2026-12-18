-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarShapeWick
public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarHaarPin
import all TiltedIsing.Impl.RG.SelectedFiniteWindowScalarProfileWick
import all TiltedIsing.Impl.RG.SelectedFiniteWindowConnectedScalar
import Mathlib.Tactic

/-! # The signed read of a fixed scalar shape on the physical window -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- When the product of the two normalized source tests is the periodic
displacement test, the restored scalar cumulant on a selected shape is
the signed sum of its placed rows. The shape factorial and the common
physical area appear once. -/
theorem packet8_finiteWindowScalarShape_read_eq_placed
    (w : Window) (g : ℝ) (j : ℕ) [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (d : SelectedP180ScalarShape) (U : SelectedPlaneWords) (col : Fin 2 → Fin 3)
    (G : ∀ i, Pos (d.fields i) (d.sources i) → ℂ)
    (hG : ∀ i, Measurable (G i)) (B : Fin (d.r+1) → ℝ) (hB : ∀ i y, ‖G i y‖ ≤ B i)
    (φ : (ℝ × ℝ) → ℂ) (Bφ : ℝ) :
    let c := packet7InitialRadius w.D
    let s := c/2
    let T := s*w.L
    let τ := packet8PeriodicShellTest s w.L φ
    let A := selectedPlaneOccurrenceFamily d
    let V := selectedPlaneVertexInput d U col
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let W i (y : Pos (d.fields i) (d.sources i)) :=
      ExteriorAlgebra.ιMulti ℂ (d.fields i) (fun l =>
        nativeOrdinaryOccurrenceJet c w.L T a (d.legs i l).1
          ((selectedPlaneDirections (d.legs i l)).map E) (y (.inl l)))
    let Q i := ∑ u : Finset (Fin (4*irDim c w.L)),
      (∫ᵛ y, G i y * (basis _).coord u (W i y) ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_restoreCoefficient T (V i)]) • basis _ u
    (∀ i, IsFiniteMeasure (V i).variation) →
    (Measurable τ ∧ ∀ x, ‖τ x‖ ≤ Bφ) →
    (∀ y : ∀ i, Pos (d.fields i) (d.sources i), let x (l : Fin 2) := y (d.sourceSlots l).1 (.inr (d.sourceSlots l).2)
      (∏ i, G i (y i)) = ((w.L : ℂ)^2)⁻¹ * τ (x 0 - x 1)) →
    selectedPlaneOccurrenceFactor d * scalarPart (phiEmbed
      (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => splitAlg (substitute (Q i))))) =
      ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        (s : ℂ)^2 * ∫ᵛ x, τ (x (.inr 0) - x (.inr 1)) ∂[ContinuousLinearMap.mul ℝ ℂ;
          selectedP180FiniteWindowOccurrenceTerm w g j U ⟨col,d,H⟩] := by
  classical
  intro c s T τ A V a C E W Q hV hφ hGprod
  let (i : Fin (d.r+1)) := hV i
  let F := selectedPlaneOccurrenceFactor d
  let Y := ∀ i, Pos (d.fields i) (d.sources i)
  let Dir i l := selectedPlaneDirections (d.legs i l)
  let pos (y : Y) (p : JetKernelOneStepInputSlots d.fields) := y p.1 (.inl p.2)
  let b (k : Fin d.q) := d.pick (.inl k)
  let e (k : Fin d.q) := d.pick (.inr (.inl k))
  let χ := selectedPlaneBlackColour d
  let ψ := selectedPlaneWhiteColour d
  let cov (p : (Fin d.q → ℝ × ℝ) × (Fin d.q → ℝ × ℝ)) :=
    (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L).covariance χ ψ p.1 p.2
      (fun k => Dir (b k).1 (b k).2) (fun k => Dir (e k).1 (e k).2)
  let coords (y : Y) := (pos y ∘ b, pos y ∘ e)
  let M (y : Y) := cov (coords y)
  let x (y : Y) (l : Fin 2) := y (d.sourceSlots l).1 (.inr (d.sourceSlots l).2)
  let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (V i))
  let : ∀ i, IsFiniteMeasure (referenceUV_restoreCoefficient T (V i)).variation :=
    fun i => isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (V i))
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite _
  let κ (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (y : Y) :=
    τ (x y 0 - x y 1) * nativePositionHistoryDensity A (M y) H.1.val H.2.val
  have hCoords : Measurable coords := by
    exact (Measurable.of_eval fun l => (measurable_pi_apply
      (Sum.inl (b l).2 : Fin (d.fields (b l).1) ⊕ Fin (d.sources (b l).1))).comp
      (measurable_pi_apply (b l).1)).prodMk
      (Measurable.of_eval fun l => (measurable_pi_apply
        (Sum.inl (e l).2 : Fin (d.fields (e l).1) ⊕ Fin (d.sources (e l).1))).comp
        (measurable_pi_apply (e l).1))
  obtain ⟨hC,K,hK,hIn⟩ := selectedTorusGeometryAtRatio_covariance_continuous_bounded w.D w.L
    (zAt w g j) j χ ψ (fun k => Dir (b k).1 (b k).2) (fun k => Dir (e k).1 (e k).2)
  have hx (l : Fin 2) : Measurable (x · l) :=
    (measurable_pi_apply (Sum.inr (d.sourceSlots l).2)).comp (measurable_pi_apply (d.sourceSlots l).1)
  have hInt (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) : μ.Integrable (κ H) := by
    have hcont := continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val
    have hi := finiteWindowHistoryDensity_integrable μ.variation (cov ∘ coords)
      (hC.measurable.comp hCoords) _ hcont K hK (fun y => hIn (coords y))
    exact hi.bdd_mul (hφ.1.comp ((hx 0).sub (hx 1))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hφ.2 _)
  have hCumulant := packet8_finiteWindow_profileCumulant_eq_integral w g j
    (fun i l => (d.legs i l).1) (fun i l => (Dir i l).map E) V G hG B hB scalarPart
  change F * scalarPart (phiEmbed
    (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => splitAlg (substitute (Q i))))) = _
  rw [hCumulant]
  have hRead :
      (∫ᵛ y, (∏ i, G i (y i)) * scalarPart (phiEmbed
        (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (substitute (W i (y i)))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ((w.L : ℂ)^2)⁻¹ * ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        ∫ᵛ y, κ H y ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
    rw [← VectorMeasure.integral_finsetSum Finset.univ (fun H _ => hInt H),
      ← referenceTorus_vectorIntegral_const_mul]
    apply VectorMeasure.integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    have hw := scalarCumulant_eq_fastWedge c w.L T a (Matrix.diagonal C)
      (fun i l => (d.legs i l).1) (fun i l => (Dir i l).map E) (fun i l => y i (.inl l))
    change _ * scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (W i (y i)))))) = _
    rw [hw, packet8_finiteWindowScalarShape_eq_wickDensities w g j d y, hGprod y]
    simp only [κ, ← Finset.mul_sum, mul_assoc]
    rfl
  rw [hRead, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro H _
  have hPin := packet8_finiteWindowScalarHistory_restoredPair_eq_placed d.fields_even
    w g j A d.pick H 0 χ ψ Dir d.sourceSlots V φ Bφ hφ
  change (∫ᵛ y, κ H y ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = _ at hPin
  rw [hPin]
  let row (factor : ℂ) := nativePositionPlacedHistoryRow
    (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L) A d.pick H 0 χ ψ Dir
    d.sourceSlots (.inr 1) V factor
  let read (ν : VM 0 2) := ∫ᵛ x, τ (x (.inr 0) - x (.inr 1)) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]
  have hScaled : read (row F) = F * read (row 1) := by
    have hr (factor : ℂ) := packet8_finiteWindowPlacedScalar_periodicTest w g j
      A d.pick H 0 χ ψ Dir d.sourceSlots V factor φ Bφ hφ
    dsimp only [read, row]
    rw [hr F, hr 1, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by simp only [one_mul]; ring
  change F * (((w.L : ℂ)^2)⁻¹ * ((T : ℂ)^2 * read (row 1))) = (s : ℂ)^2 * read (row F)
  rw [hScaled]
  have hL : (w.L : ℂ) ≠ 0 := by exact_mod_cast w.pos.ne'
  have hArea : ((w.L : ℂ)^2)⁻¹ * (T : ℂ)^2 = (s : ℂ)^2 := by
    rw [show T = s*w.L from rfl, Complex.ofReal_mul, mul_pow]
    field_simp
  rw [← mul_assoc (((w.L : ℂ)^2)⁻¹), hArea]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
