-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSymbol
public import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-! # Pinned signed measure readout of the sampled C.3 coefficients -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Embed the pinned lattice word in the ordinary occurrence chart.
The pushforward retains the value of the ordered coefficient, including its sign. -/
@[expose] def packet7C3SampledOccurrence {n : ℕ} (x : RGAnchoredPositionTuple n) :
    (Fin (n + 1) ⊕ Fin 0) → ℝ × ℝ :=
  Sum.elim (fun i => rgIntegerDisplacement (x.val i)) Fin.elim0

/-- The pinned atomic coefficient in one colour and derivative sector of the
sampled input. Each multi-index remains on its own occurrence. -/
@[expose] noncomputable def packet7C3SampledCoefficientMeasure {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (n : ℕ) (a : Fin (n + 1) → JetLeg) :
    VectorMeasure ((Fin (n + 1) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  (Measure.count.withDensityᵥ
    (fun x : RGAnchoredPositionTuple n => K.value (n + 1) a x.val)).map
      packet7C3SampledOccurrence

/-- The signed phase of an ordered sampled mode tuple, before differentiating
the external fields. -/
@[expose] noncomputable def packet7C3SampledCoefficientPhase {n : ℕ}
    (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ)
    (x : (Fin (n + 1) ⊕ Fin 0) → ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I *
    ((∑ i, jetLabelSign (α i) * momentumPairing (q i) (x (.inl i)) : ℝ) : ℂ))

/-- Fourier evaluation of the signed sampled coefficient preserves the full
pinned symbol, with the derivative multiplier applied once to each leg.
In particular it applies to the symbol in the C.3 finite-mode antiperiodization. -/
theorem packet7C3SampledCoefficientMeasure_symbol {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (n : ℕ) (α : Fin (n + 1) → Fin 4)
    (q : Fin (n + 1) → ℝ × ℝ)
    (hK : ∀ m : Fin (n + 1) → JetMultiIndex,
      Summable (fun x : RGAnchoredPositionTuple n =>
        ‖K.value (n + 1) (fun i => (α i, m i)) x.val‖)) :
    K.symbol n α q =
      ∑ m : Fin (n + 1) → JetMultiIndex,
        (∫ᵛ x, packet7C3SampledCoefficientPhase α q x
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            packet7C3SampledCoefficientMeasure K n (fun i => (α i, m i))]) *
          jetWordMultiplier α m q := by
  classical
  unfold JetKernel.symbol
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  let D (x : RGAnchoredPositionTuple n) := K.value (n + 1) (fun i => (α i, m i)) x.val
  have hD : Integrable D Measure.count := integrable_count_iff.mpr (hK m)
  have hkeep : Measurable (packet7C3SampledOccurrence (n := n)) :=
    measurable_of_countable _
  have hphase : Measurable (packet7C3SampledCoefficientPhase α q) := by
    unfold packet7C3SampledCoefficientPhase momentumPairing
    fun_prop
  have hnorm (x) : ‖packet7C3SampledCoefficientPhase α q x‖ = 1 :=
    Complex.norm_exp_I_mul_ofReal _
  rw [packet7C3SampledCoefficientMeasure,
    referenceUV_pair_projectedDensity Measure.count D hD _ hkeep _ hphase 1
      (fun x => (hnorm x).le)]
  have hprod : Integrable (fun x => packet7C3SampledCoefficientPhase α q
      (packet7C3SampledOccurrence x) * D x) Measure.count :=
    hD.bdd_mul (c := 1) (hphase.comp hkeep).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (hnorm _).le)
  rw [integral_countable hprod]
  apply tsum_congr
  intro x
  simp [measureReal_def, packet7C3SampledCoefficientPhase,
    packet7C3SampledOccurrence, D, mul_comm]

end TiltedIsing.Impl.Reference
