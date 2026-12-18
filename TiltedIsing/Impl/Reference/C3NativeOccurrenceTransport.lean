-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SampledCoefficientMeasure
public import TiltedIsing.Impl.Reference.C3SeedFourierTransport
import all TiltedIsing.Impl.Reference.C3SeedFourierTransport
import Mathlib.Tactic

/-! # Transport of a labelled native coefficient to physical positions -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

/-- Transport one pinned native coefficient from the dilated C.3 position
chart to the physical positions of the sampled occurrence carrier.
Its field and derivative address is retained outside the measure. -/
@[expose] noncomputable def packet7C3PhysicalOccurrenceMeasure
    (G : AdaptedInfraredCutoffData) {f m : ℕ}
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ :=
  U.map (fun x => (nativeUVC3PositionEquiv (packet7C3Parameters G)
    (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)).symm ∘ x)

/-- Put sampled lattice occurrences in the square C.3 position chart.
The norm can then use the native period `(packet7InitialRadius G / 2) * L`
on both types of coefficient. The position change leaves occurrence
addresses and their derivatives intact. -/
@[expose] noncomputable def packet7C3SquareOccurrenceMeasure
    (G : AdaptedInfraredCutoffData) {f m : ℕ}
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ :=
  U.map (fun x => nativeUVC3PositionEquiv (packet7C3Parameters G)
    (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G) ∘ x)

/-- Transport to the square chart and back preserves the physical
coefficient, including signs and collision mass. -/
theorem packet7C3PhysicalOccurrenceMeasure_square (G : AdaptedInfraredCutoffData) {f m : ℕ}
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    packet7C3PhysicalOccurrenceMeasure G (packet7C3SquareOccurrenceMeasure G U) = U := by
  let e := nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)
  let toSquare (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := e ∘ x
  let toPhysical (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := e.symm ∘ x
  have hs : Measurable toSquare :=
    Measurable.of_eval fun i => e.continuous.measurable.comp (measurable_pi_apply i)
  have hp : Measurable toPhysical :=
    Measurable.of_eval fun i => e.symm.continuous.measurable.comp (measurable_pi_apply i)
  have hleft : toPhysical ∘ toSquare = id := by
    funext x i
    exact e.symm_apply_apply (x i)
  apply VectorMeasure.ext
  intro S hS
  change (U.map toSquare).map toPhysical S = U S
  rw [VectorMeasure.map_apply _ hp hS, VectorMeasure.map_apply _ hs (hp hS),
    ← Set.preimage_comp, hleft, Set.preimage_id]

/-- The signed Fourier phase for a transported ordered coefficient is
exactly the native antiperiodic phase. The external derivative multiplier
can therefore be applied to the same Fourier integral on either side. -/
theorem packet7C3PhysicalOccurrenceMeasure_pair
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (n : ℕ)
    (α : Fin (n + 1) → Fin 4) (k : Fin (n + 1) → ℤ × ℤ)
    (U : VectorMeasure ((Fin (n + 1) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] :
    let P := packet7C3Parameters G
    let s := packet7InitialRadius G / 2
    let q i := P.modeMomentum L (k i)
    (∫ᵛ x, packet7C3SampledCoefficientPhase α q x
      ∂[ContinuousLinearMap.mul ℝ ℂ; packet7C3PhysicalOccurrenceMeasure G U]) =
      ∫ᵛ x, packet7C3RetainedFourierPhase (s * L) k (fun i => (referenceTorus_jetToLabel (α i)).2) x
        ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  intro P s q
  let φ (x : (Fin (n + 1) ⊕ Fin 0) → ℝ × ℝ) :=
    (nativeUVC3PositionEquiv P s (packet7C3PositionScale_pos G)).symm ∘ x
  let F := packet7C3SampledCoefficientPhase α q
  have hφ : Measurable φ :=
    Measurable.of_eval fun i => (nativeUVC3PositionEquiv P s
      (packet7C3PositionScale_pos G)).symm.continuous.measurable.comp (measurable_pi_apply i)
  have hF : Measurable F := by
    unfold F packet7C3SampledCoefficientPhase momentumPairing
    fun_prop
  have hNorm (x) : ‖F x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hInt : U.Integrable (F ∘ φ) :=
    Integrable.of_bound (hF.comp hφ).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (hNorm (φ x)).le)
  change (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; U.map φ]) = _
  rw [VectorMeasure.integral_map hφ hF.aestronglyMeasurable hInt]
  have hPhase : F ∘ φ =
      packet7C3RetainedFourierPhase (s * L) k (fun i => (referenceTorus_jetToLabel (α i)).2) := by
    funext x
    unfold F packet7C3SampledCoefficientPhase packet7C3RetainedFourierPhase
    simp only [Function.comp_apply, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [← retainedPhase_eq_transported P s L (packet7C3PositionScale_pos G) hL
      (k i) (x (.inl i)) (referenceTorus_jetToLabel (α i)).2,
      ← jetLabelSign_eq_colour]
    unfold q φ o4WardSamplingPhase momentumPairing
    simp only [Function.comp_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    congr 2
    ring
  exact congrArg (fun J => ∫ᵛ x, J x ∂[ContinuousLinearMap.mul ℝ ℂ; U]) hPhase

/-- The antiperiodic readout of the sampled coefficient in square
positions agrees with its original physical Fourier readout. -/
theorem packet7C3SquareOccurrenceMeasure_pair
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (n : ℕ)
    (α : Fin (n + 1) → Fin 4) (k : Fin (n + 1) → ℤ × ℤ)
    (U : VectorMeasure ((Fin (n + 1) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] :
    let P := packet7C3Parameters G
    let s := packet7InitialRadius G / 2
    let q i := P.modeMomentum L (k i)
    (∫ᵛ x, packet7C3RetainedFourierPhase (s * L) k (fun i => (referenceTorus_jetToLabel (α i)).2) x
      ∂[ContinuousLinearMap.mul ℝ ℂ; packet7C3SquareOccurrenceMeasure G U]) =
      ∫ᵛ x, packet7C3SampledCoefficientPhase α q x
        ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  have finiteSquare : IsFiniteMeasure (packet7C3SquareOccurrenceMeasure G U).variation := by
    unfold packet7C3SquareOccurrenceMeasure
    infer_instance
  have h := packet7C3PhysicalOccurrenceMeasure_pair G L hL n α k
    (packet7C3SquareOccurrenceMeasure G U)
  rw [packet7C3PhysicalOccurrenceMeasure_square] at h
  exact h.symm

end TiltedIsing.Impl.Reference
