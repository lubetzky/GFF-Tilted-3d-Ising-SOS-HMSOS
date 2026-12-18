-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedKineticSlope
public import TiltedIsing.Impl.Reference.C3QuarticSampledSeed
import Mathlib.Tactic

/-! # Momentum transport of the signed quadratic endpoint -/

public section

open MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG

/-- The quadratic displacement in the pinned UV coordinates with its
permuted leg sign. -/
@[expose] def packet7C3PinnedQuadraticDisplacement (w : Fin 2) (π : Equiv.Perm (Fin 2))
    (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) : ℝ × ℝ :=
  packet7C3QuadraticDisplacement w π (referenceTorus_dropSources 2 x)

/-- On the physical chart the signed quadratic germ tests the same
pinned measures at the inverse-chart momentum divided by the width. -/
theorem packet7C3ContinuumQuadratic_eq_pinnedDisplacement
    (G : AdaptedInfraredCutoffData)
    (V : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (w : Fin 2) (q : ℝ × ℝ) (hfin : ∀ β, IsFiniteMeasure (V 2 β).variation) :
    let P := packet7C3Parameters G
    let s := packet7InitialRadius G / 2
    let k := s⁻¹ • P.chartInv q
    let β (π : Equiv.Perm (Fin 2)) := packet7C3SeedLabelEquiv G 2
      (referenceTorus_jetToLabel ∘ jetQuadraticLabels w ∘ π)
    o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients G V) 1
      (jetQuadraticLabels w) (fun _ => q) =
      ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
        twoPointFourier ((V 2 (β π)).map (packet7C3PinnedQuadraticDisplacement w π)) k := by
  intro P s k β
  unfold o4ContinuumEndpointSymbol
  apply Finset.sum_congr rfl
  intro π _
  congr 1
  let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
  let μ := V 2 (β π)
  let a (i : Fin 2) := jetLabelSign (jetQuadraticLabels w (π i))
  let e := (nativeUVC3PositionEquiv P s (packet7C3PositionScale_pos G)).symm
  let φ (x : X) : X := e ∘ x
  let drop := referenceTorus_dropSources 2
  let F (x : Fin 2 → ℝ × ℝ) := ∏ i, o4WardSamplingPhase (a i • q) (x i)
  let D := packet7C3PinnedQuadraticDisplacement w π
  let H := twoPointFourierPhase k
  let finitePinned : IsFiniteMeasure μ.variation := hfin _
  let finiteMapped : IsFiniteMeasure (μ.map φ).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hφ : Measurable φ :=
    Measurable.of_eval fun j => e.continuous.measurable.comp (measurable_pi_apply j)
  have hdrop : Measurable drop := referenceTorus_dropSources_measurable _
  have hF : Measurable F := Finset.measurable_prod _ fun i _ =>
    (o4WardSamplingPhase_continuous _).measurable.comp (measurable_pi_apply i)
  have hFn (x : Fin 2 → ℝ × ℝ) : ‖F x‖ ≤ 1 := by
    simp only [F, norm_prod, o4WardSamplingPhase_norm, Finset.prod_const_one, le_refl]
  have hD : Measurable D := by
    change Measurable (packet7C3QuadraticDisplacement w π ∘ drop)
    apply Measurable.comp _ hdrop
    apply Continuous.measurable
    unfold packet7C3QuadraticDisplacement
    fun_prop
  have hH : Continuous H := by unfold H twoPointFourierPhase dot; fun_prop
  have hI₁ : (μ.map φ).Integrable (F ∘ drop) :=
    Integrable.of_bound (hF.comp hdrop).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => hFn (drop x))
  have hI₂ : μ.Integrable ((F ∘ drop) ∘ φ) :=
    Integrable.of_bound ((hF.comp hdrop).comp hφ).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => hFn (drop (φ x)))
  have hI₃ : μ.Integrable (H ∘ D) :=
    Integrable.of_bound (hH.measurable.comp hD).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        simp [H, Function.comp_apply, twoPointFourierPhase, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I])
  have hMarks : referencePlanar_endpointMarks (packet7C3OrdinaryPhysicalCoefficients G V) 1
      (jetQuadraticLabels w ∘ π) = (μ.map φ).map drop := by
    simp only [referencePlanar_endpointMarks, referenceTorus_uvLimitMarkMeasure,
      show Even (0+2 : ℕ) from by decide, ite_true]
    rfl
  rw [hMarks, VectorMeasure.integral_map hdrop hF.aestronglyMeasurable hI₁]
  change (∫ᵛ x, (F ∘ drop) x ∂[ContinuousLinearMap.mul ℝ ℂ; μ.map φ]) =
    ∫ᵛ x, H x ∂[ContinuousLinearMap.mul ℝ ℂ; μ.map D]
  rw [VectorMeasure.integral_map hφ (hF.comp hdrop).aestronglyMeasurable hI₂,
    VectorMeasure.integral_map hD hH.aestronglyMeasurable hI₃]
  apply VectorMeasure.integral_congr_ae
  filter_upwards [] with x
  change (∏ i, o4WardSamplingPhase (a i • q) (e (x (.inl i)))) =
    twoPointFourierPhase k (packet7C3QuadraticDisplacement w π (drop x))
  rw [← packet7C3QuadraticPhase_eq_displacement w π k (drop x)]
  apply Finset.prod_congr rfl
  intro i _
  rw [nativeUVC3PositionEquiv_symm_phase P s (packet7C3PositionScale_pos G)]
  congr 1
  have hChartInv : P.chartInv (a i • q) = a i • P.chartInv q := by
    ext <;> simp [chartInv, smul_eq_mul] <;> ring
  rw [hChartInv, smul_comm]

/-- The physical second canonical axis gives the signed sum of pinned
moments multiplied by the inverse width. The derivative is taken along
the physical chart before returning to the unit-cutoff coordinates. -/
theorem packet7C3ContinuumQuadratic_hasDerivAt_chartAxisTwo
    (G : AdaptedInfraredCutoffData)
    (V : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (w : Fin 2) (hfin : ∀ β, IsFiniteMeasure (V 2 β).variation) :
    let P := packet7C3Parameters G
    let s := packet7InitialRadius G / 2
    let β (π : Equiv.Perm (Fin 2)) := packet7C3SeedLabelEquiv G 2
      (referenceTorus_jetToLabel ∘ jetQuadraticLabels w ∘ π)
    let M (π : Equiv.Perm (Fin 2)) :=
      (V 2 (β π)).map (packet7C3PinnedQuadraticDisplacement w π)
    (∀ π, Integrable (fun x : ℝ × ℝ => ‖x‖^2) (M π).variation) →
    HasDerivAt (fun t : ℝ => o4ContinuumEndpointSymbol
      (packet7C3OrdinaryPhysicalCoefficients G V) 1 (jetQuadraticLabels w)
      (fun _ => P.chart (0, t)))
      (∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
        (s⁻¹ • twoPointFourierFirstMomentTwo (M π))) 0 := by
  intro P s β M hMoment
  have hEq (t : ℝ) : o4ContinuumEndpointSymbol
      (packet7C3OrdinaryPhysicalCoefficients G V) 1 (jetQuadraticLabels w)
      (fun _ => P.chart (0, t)) =
      ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
        twoPointFourier (M π) (0, s⁻¹ * t) := by
    rw [packet7C3ContinuumQuadratic_eq_pinnedDisplacement G V w _ hfin]
    rw [show (packet7C3Parameters G).chartInv (P.chart (0, t)) = (0, t) from P.chartInv_chart _]
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, M, β, s]
  simp_rw [hEq]
  apply HasDerivAt.fun_sum
  intro π _
  let finitePinned : IsFiniteMeasure (V 2 (β π)).variation := hfin _
  let finiteDisplacement : IsFiniteMeasure (M π).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hFourier := twoPointFourier_hasDerivAt_axisTwo (M π) (hMoment π)
  have hLinear : HasDerivAt (fun t : ℝ => s⁻¹ * t) s⁻¹ 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul s⁻¹
  have hComp := hFourier.scomp_of_eq (x := 0) hLinear (mul_zero _).symm
  simpa only [mul_zero, Function.comp_apply] using hComp.const_mul (π.sign : ℂ)

/-- The plateau identifies the actual untrimmed quadratic germ
with the pinned moment on the second canonical axis in physical units. -/
theorem packet7C3Pretrim_hasDerivAt_chartAxisTwo
    (G : AdaptedInfraredCutoffData)
    (V : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (w : Fin 2) (hfin : ∀ β, IsFiniteMeasure (V 2 β).variation) :
    let P := packet7C3Parameters G
    let s := packet7InitialRadius G / 2
    let N := packet7C3OrdinaryPhysicalCoefficients G V
    let β (π : Equiv.Perm (Fin 2)) := packet7C3SeedLabelEquiv G 2
      (referenceTorus_jetToLabel ∘ jetQuadraticLabels w ∘ π)
    let M (π : Equiv.Perm (Fin 2)) :=
      (V 2 (β π)).map (packet7C3PinnedQuadraticDisplacement w π)
    (∀ b, IsFiniteMeasure (referencePlanar_endpointMarks N 1 b).variation) →
    (∀ b, ∀ᵐ x ∂(referencePlanar_endpointMarks N 1 b).variation, x 0 = 0) →
    (∀ π, Integrable (fun x : ℝ × ℝ => ‖x‖^2) (M π).variation) →
    HasDerivAt (fun t : ℝ => (o4PretrimEndpoint G N).symbol 1 (jetQuadraticLabels w)
      (fun _ => P.chart (0, t)))
      (∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
        (s⁻¹ • twoPointFourierFirstMomentTwo (M π))) 0 := by
  intro P s N β M hN hPin hMoment
  apply (packet7C3ContinuumQuadratic_hasDerivAt_chartAxisTwo G V w hfin hMoment).congr_of_eventuallyEq
  have hCont : Continuous (fun t : ℝ => P.chart (0, t)) := by unfold GMT20Parameters.chart; fun_prop
  have hZero : P.chart (0, 0) = 0 := by ext <;> simp [GMT20Parameters.chart]
  have hRad := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff G 0).1
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, ‖P.chart (0, t)‖ < jetEnlargedSamplingRadius G 0 :=
    ((hZero ▸ hCont.norm.continuousAt.tendsto : Filter.Tendsto
      (fun t : ℝ => ‖P.chart (0, t)‖) (𝓝 0) (𝓝 ‖(0 : ℝ × ℝ)‖))).eventually
      (gt_mem_nhds (by simpa using hRad))
  filter_upwards [hNear] with t ht
  exact o4PretrimEndpoint_quadratic_of_finitePinned G N w _ ht.le hN hPin

end TiltedIsing.Impl.Reference
