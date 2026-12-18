-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceEndpointJets
public import TiltedIsing.Impl.Reference.GMT20UVFourierMesh
import Mathlib.Tactic

/-! # Signed displacement readout of the sampled quadratic germ -/

public section

open MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG

/-- The signed relative displacement in the order of the two permuted legs. -/
@[expose] def packet7C3QuadraticDisplacement (w : Fin 2) (π : Equiv.Perm (Fin 2))
    (x : Fin 2 → ℝ × ℝ) : ℝ × ℝ :=
  jetLabelSign (jetQuadraticLabels w (π 1)) • (x 1 - x 0)

/-- The two-leg phase tests the signed relative displacement. This retains
the white-leg sign for each permutation of the exterior word. -/
theorem packet7C3QuadraticPhase_eq_displacement (w : Fin 2) (π : Equiv.Perm (Fin 2))
    (q : ℝ × ℝ) (x : Fin 2 → ℝ × ℝ) :
    (∏ i, o4WardSamplingPhase (jetLabelSign (jetQuadraticLabels w (π i)) • q) (x i)) =
      twoPointFourierPhase q (packet7C3QuadraticDisplacement w π x) := by
  have hSign : jetLabelSign (jetQuadraticLabels w (π 0)) =
      -jetLabelSign (jetQuadraticLabels w (π 1)) := by
    have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
    fin_cases w <;> generalize h0 : π 0 = i at hne ⊢ <;>
      generalize h1 : π 1 = j at hne ⊢ <;> fin_cases i <;> fin_cases j <;>
      simp_all [jetQuadraticLabels, jetLabelSign, jetBlackLabel, jetWhiteLabel]
  rw [Fin.prod_univ_two, o4WardSamplingPhase, o4WardSamplingPhase, ← Complex.exp_add]
  unfold twoPointFourierPhase packet7C3QuadraticDisplacement momentumPairing dot
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub,
    hSign, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg]
  congr 1
  ring

/-- On the plateau the physical second-axis slope is the sum of the
signed first moments of the actual endpoint measures. The square moment
is required only after pushing forward to the relative displacement. -/
theorem packet7C3Pretrim_slope_two_eq_displacement (G : AdaptedInfraredCutoffData)
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (s : ℝ) (w : Fin 2)
    (hfin : ∀ b, IsFiniteMeasure (referencePlanar_endpointMarks ν 1 b).variation)
    (hpin : ∀ b, ∀ᵐ x ∂(referencePlanar_endpointMarks ν 1 b).variation, x 0 = 0)
    (hmoment : ∀ π : Equiv.Perm (Fin 2),
      Integrable (fun x : ℝ × ℝ => ‖x‖ ^ 2)
        ((referencePlanar_endpointMarks ν 1 (jetQuadraticLabels w ∘ π)).map
          (packet7C3QuadraticDisplacement w π)).variation) :
    ((o4PretrimEndpoint G ν).localReadout s).slope w 1 =
      ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
        twoPointFourierFirstMomentTwo ((referencePlanar_endpointMarks ν 1
          (jetQuadraticLabels w ∘ π)).map (packet7C3QuadraticDisplacement w π)) := by
  rw [o4PretrimEndpoint_slope_of_finitePinned G ν s w 1 hfin hpin]
  let μ (π : Equiv.Perm (Fin 2)) := referencePlanar_endpointMarks ν 1 (jetQuadraticLabels w ∘ π)
  let D (π : Equiv.Perm (Fin 2)) := packet7C3QuadraticDisplacement w π
  have hphase (t : ℝ) :
      o4ContinuumEndpointSymbol ν 1 (jetQuadraticLabels w) (fun _ => t • jetMomentumBasis 1) =
        ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) * twoPointFourier (μ π |>.map (D π)) (0, t) := by
    unfold o4ContinuumEndpointSymbol
    apply Finset.sum_congr rfl
    intro π _
    congr 1
    have haxis : t • jetMomentumBasis 1 = (0, t) := by simp [jetMomentumBasis]
    rw [twoPointFourier]
    have hD : Continuous (D π) := by unfold D packet7C3QuadraticDisplacement; fun_prop
    have hF : Continuous (twoPointFourierPhase (0, t)) := by unfold twoPointFourierPhase dot; fun_prop
    let finiteEndpoint : IsFiniteMeasure (μ π).variation := hfin _
    have hi : (μ π).Integrable (twoPointFourierPhase (0,t) ∘ D π) :=
      Integrable.of_bound (hF.comp hD).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
        simp [Function.comp_apply, twoPointFourierPhase, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I])
    rw [VectorMeasure.integral_map hD.measurable hF.aestronglyMeasurable hi]
    rw [haxis]
    have hEq (x : Fin 2 → ℝ × ℝ) :
        (∏ i : Fin 2, o4WardSamplingPhase (jetLabelSign (jetQuadraticLabels w (π i)) • (0, t)) (x i)) =
          twoPointFourierPhase (0, t) (D π x) :=
      packet7C3QuadraticPhase_eq_displacement w π (0, t) x
    exact VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall hEq)
  simp_rw [hphase]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro π _
  let finiteEndpoint : IsFiniteMeasure (μ π).variation := hfin _
  let finiteDisplacement : IsFiniteMeasure ((μ π).map (D π)).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  exact (twoPointFourier_hasDerivAt_axisTwo _ (hmoment π)).const_mul _

end TiltedIsing.Impl.Reference
