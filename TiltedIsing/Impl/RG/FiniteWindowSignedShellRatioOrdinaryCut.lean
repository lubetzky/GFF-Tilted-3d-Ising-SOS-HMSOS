-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseBridge
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryWickDensity
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferFieldDivision
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioCostLimit
import TiltedIsing.Impl.Reference.PositionSubsetReadout

/-! # Finite signed ordinary cuts at a prescribed complex ratio -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun

/-- The anchored ordinary cut measure has finite total variation for a
prescribed ratio. This gives an ordinary presentation even before the
uniform spatial bound is applied. -/
theorem stagedOrdinaryRetainedCut_finite_atPrescribedRatio
    (w : Window) (z : ℂ) (j : ℕ) {r : ℕ}
    (tt : Fin (r+1) → StagedTerm w)
    (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
    (factor : ℂ) :
    let T := packet7InitialRadius w.D / 2 * w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    IsFiniteMeasure (K.coefficient (selectedTorusGeometryAtRatio w.D z j w.L) 0
      (fun i => (tt i).dirs) (Fin.elim0 : Fin 0 → Σ i : Fin (r+1), Fin 0)
      (fun i => (tt i).coeff • (tt i).kernel) (fun _ => 1) factor).variation := by
  classical
  let : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
    ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let dirs (i : Fin (r+1)) := (tt i).dirs
  let U (i : Fin (r+1)) := (tt i).coeff • (tt i).kernel
  let (i : Fin (r+1)) : IsFiniteMeasure (U i).variation := by
    let : IsFiniteMeasure (tt i).kernel.variation := (tt i).finite_variation
    dsimp only [U]
    rw [VectorMeasure.variation_smul]
    infer_instance
  let keep : Fin 0 → Σ i : Fin (r+1), Fin 0 := Fin.elim0
  let G := selectedTorusGeometryAtRatio w.D z j w.L
  let χ (l : Fin K.pairs) := ((tt (K.pick (.inl l)).1).β (K.pick (.inl l)).2).1
  let ψ (l : Fin K.pairs) := ((tt (K.pick (.inr (.inl l))).1).β (K.pick (.inr (.inl l))).2).1
  let anchor : Fin K.degree ⊕ Fin 0 := .inl ⟨0, K.degree_pos⟩
  let Hist := JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex
  let V (h : Hist) := nativePositionPlacedHistoryRow G K.occurrences K.pick h 0
    χ ψ dirs keep anchor U 1
  let (h : Hist) : IsFiniteMeasure (V h).variation :=
    (auxiliaryPlacedHistory_integral_atRatio w.D w.L w.pos z j K.occurrences K.pick h 0
      χ ψ dirs keep anchor U 1 (fun _ => 0) measurable_const 0 (fun _ => by simp)).1
  change IsFiniteMeasure (K.coefficient G 0 dirs keep U (fun _ => 1) factor).variation
  rw [nativePositionSubsetCoefficient_eq_scaledHistorySum]
  exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _)

/-- The cost of a finite sum of ordinary words is bounded by the sum
of their individual presentation costs. -/
theorem stagedOrdinaryNuExt_sum_ordinaryValue_le (w : Window)
    (H κ : ℝ) (j : ℕ) {ι : Type*} (S : Finset ι) (t : ι → StagedTerm w) :
    stagedOrdinaryNuExt w H κ j (∑ i ∈ S, (t i).ordinaryValue) ≤
      ∑ i ∈ S, ‖(t i).coeff‖ₑ * stagedOrdinaryMass w H κ j (t i).dirs (t i).kernel := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact stagedOrdinaryNuExt_le w H κ j [] (by simp [stagedOrdinaryListValue])
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hSingle := stagedOrdinaryNuExt_le w H κ j (a := (t i).ordinaryValue)
      [t i] (by simp [stagedOrdinaryListValue])
    exact (stagedOrdinaryNuExt_add_le w H κ j _ _).trans
      (add_le_add (by simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        using hSingle) ih)

/-- Writing the divided cut as a single ordinary term preserves its
transfer coordinate after multiplying by the outgoing field divisor. -/
theorem stagedRetainedTerm_ordinaryValue_fieldDivision
    {w : Window} {r : ℕ} (tt : Fin (r+1) → StagedTerm w)
    (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
    (ν : VM K.degree 0) (hν : IsFiniteMeasure ν.variation) (d : ℂ)
    (hν' : IsFiniteMeasure ((d^(K.degree/2)) • ν).variation)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    (stagedRetainedTerm tt K ((d^(K.degree/2)) • ν) hν').ordinaryValue u =
      d^(u.card/2) * (basis _).coord u (finiteWindowTransferWord w K.colors
        (K.directions (fun i => (tt i).dirs)) Fin.elim0 ν) := by
  let : IsFiniteMeasure ν.variation := hν
  rw [StagedTerm.ordinaryValue]
  change 1 * (basis _).coord u (finiteWindowTransferWord w K.colors
    (K.directions (fun i => (tt i).dirs)) Fin.elim0 ((d^(K.degree/2)) • ν)) = _
  simpa only [one_mul, inv_inv] using
    finiteWindowTransferWord_coord_fieldDivision w K.colors
      (K.directions (fun i => (tt i).dirs)) Fin.elim0 d⁻¹ ν u

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
