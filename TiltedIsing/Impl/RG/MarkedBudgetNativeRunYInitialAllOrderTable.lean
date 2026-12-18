-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPositiveRadiusSeed
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYRunningMajorant
public import TiltedIsing.Impl.RG.NativeFieldReadout
public import TiltedIsing.Impl.RG.SignedLatticeReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectedBulkTail
public import TiltedIsing.Impl.Height.TestFourier
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningEvolution
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningVacuumAllocations
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningVacuumSeries
import Mathlib.Tactic

/-! # All-order source table at the initial endpoint -/

@[expose] public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

local instance p8YInitialAllOrderFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Family} {β x y d : ℝ}
variable {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
variable {w : LiquidHoneycombWeights}
variable (T : Packet8NativeTrajectoryAt hb hx w d)

local notation "Z" => ℤ × ℤ

/-- At depth zero, every positive source order of the prescribed Y input is
the native signed lattice readout. The equality retains all source labels and
all field coordinates; it is the all-order base table for the calibration. -/
theorem packet8NativeRunY_initial_readout_eq_native_of_P188
    {a c K : P188.Pos} {r : ℝ≥0}
    (hP188 : P188.Corrected T a c K r) (hr : 0 < r)
    {m : ℕ} (hm : 0 < m) (e : Fin m → CoefficientRgEdge)
    {n : ℕ} (hn : 0 < n) (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
    (packet8NativeRunY T).toPrimitive.sourcePrepared 0 (List.ofFn e) n α z =
      T.signedLatticeReadout 0 n α z e := by
  rw [p8YPrepared_zero (T := T) (List.ofFn e)]
  rw [T.signedLatticeReadout_eq_fieldDifference 0 n α z hm e]
  symm
  simpa only [sourceRGSourceFieldDifference] using
    T.sourceField_tupleReadout_eq_correctedSource hP188 hr hm e hn α z

/-- The same all-order endpoint identity for the physically normalized view
of Y, whose shell-zero prepared input is the corrected endpoint. -/
theorem packet8NativeRunYPhysical_initial_readout_eq_native_of_P188
    (hT : T.IsMatched) {a c K : P188.Pos} {r : ℝ≥0}
    (hP188 : P188.Corrected T a c K r) (hr : 0 < r)
    {m : ℕ} (hm : 0 < m) (e : Fin m → CoefficientRgEdge)
    {n : ℕ} (hn : 0 < n) (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
    (packet8NativeRunYPhysical T).toPrimitive.sourcePrepared 0 (List.ofFn e) n α z =
      T.signedLatticeReadout 0 n α z e := by
  have hne : List.ofFn e ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp at hlen
    omega
  rw [packet8NativeRunYPhysical_prepared_zero_of_ne_nil T hT _ hne]
  rw [T.signedLatticeReadout_eq_fieldDifference 0 n α z hm e]
  symm
  simpa only [sourceRGSourceFieldDifference] using
    T.sourceField_tupleReadout_eq_correctedSource hP188 hr hm e hn α z

/-- The running all-order Taylor rows are analytic and sum to the selected
native signed readout at each shell, under the ordinary running-disc budget. -/
theorem p8NativeRows_of_runningDisc
    {κ ρ R B Ci Cg Cp : ℝ} {r : Finset CoefficientRgEdge → ℝ≥0}
    (h : P8RunningDisc T κ ρ R B r)
    (hk : 0 < κ) (hρ : 0 < ρ) (hp : 0 ≤ Cp)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Ci Cg)
    (hpoint : ∀ j l b,
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cp * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hDeg : 20 * Real.sqrt Cg ≤ ρ)
    (hCap : 2 * (Cp / Cg) * (T.native.shell.dStar.val * B) ≤ 1 / 4)
    (hU : ∀ j, let s := infraredScale T.native.shell j
      let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
      U.FiniteAt κ ρ s ∧ (Ci / Cg) * (U.normAt κ ρ s).toReal ≤ 1 / 4) :
    ∀ j, (∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0) ∧
      (∀ E : Finset CoefficientRgEdge, AnalyticAt ℂ (T.shellSource (E := E) j) 0) ∧
      ∀ {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge),
        HasSum (fun u => coefficientRgSourceTupleReadout (p180NativeTerm T j u) e)
          (T.signedScalarReadout j e) := by
  obtain ⟨hR,hB,⟨σ,_,hσ,hm⟩,hr,hAll⟩ := h
  have hmark := hm.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨_, _, _, hS, hread, _⟩ :=
    T.shellSource_series_and_pointwise_of_runningWordBudget σ hσ hmark hk hρ hp G hpoint
      (by linarith [Real.sqrt_nonneg Cg]) hR hB.le (by norm_num : (0 : ℝ) ≤ 7 / 6)
      Packet8NativeTrajectoryAt.nativeFixedMarkGrowth_le r hr hU
      (fun j => (hAll j).1) (fun j => (hAll j).2)
  intro j
  obtain ⟨ha, hw⟩ := hAll j
  have hA := T.runningSourceInput_analyticAt_of_series j r ha
  refine ⟨hA, fun E => (hS j E).choose_spec.analyticAt, ?_⟩
  intro m e
  let E := coefficientRgSourceTupleSupport e
  let v (i : Fin (m+1)) : E := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hg := (G j).gram_pos
  have hs := (G j).scale_pos
  obtain ⟨hbnn,hFix,hFixCap,hDegree⟩ :=
    T.nativeVacuumDegreeCaps_of_wordBudget j hρ hg.le hR (by positivity) hDeg hw
  have hsmall := (Packet8NativeTrajectoryAt.nativeVacuumMark_damped_sevenSixths
    T.native.shell j hB.le (div_nonneg hp hg.le) hCap).2
  have hOrd : (4 * (5 / 4 : ℝ)) * Real.sqrt Cg ≤ ρ := by
    linarith [Real.sqrt_nonneg Cg]
  have hbd := T.runningVacuumTaylorRows_weighted_le_of_fixedMarkBudgets j σ hσ hmark hρ hp
    (G j) (hpoint j) (hU j).1 _ (fun f l => hbnn f l) _ (by norm_num) hOrd
    (show 0 ≤ infraredScale T.native.shell j * ((7 / 6 : ℝ)^j * B) by positivity)
    (inv_nonneg.mpr hR.le) (hU j).2 hsmall 0 v hDegree
    (fun f l i hf => hFixCap f l _ hf) hA hFix
  have hsum : Summable (fun u => ‖coefficientRgSourceTupleReadout
      (p180NativeTerm T j u) e‖) := by
    refine hbd.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun u => ?_
    dsimp only
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
      (Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (by norm_num))
      (Real.one_le_exp (mul_nonneg hk.le (Real.sqrt_nonneg _))))
  exact hsum.of_norm.hasSum_iff.mpr (hread j E (m+1) v).symm

/-- Matching the connected output at a fixed all-order coefficient reduces
to the arity-indexed signed comparison `hArity`. -/
theorem p8Connected_eq_of_arity {D : KernelChart}
    (Y : Item5PrescribedExpansion D) (j : ℕ)
    {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (hrow : HasSum (fun u => coefficientRgSourceTupleReadout (p180NativeTerm T j u) e)
      (T.signedScalarReadout j e))
    (hArity : ∀ k : ℕ, HasSum
      (fun c : SourceRGVacuumColorDatum (k+1) =>
        connectedScalarRoot (Y.toPrimitive.paired j) (Y.toPrimitive.sourcePrepared j)
          (List.ofFn e) ⟨k,c⟩)
      (∑' u, coefficientRgSourceTupleReadout (p180NativeTerm T j ⟨k,u⟩) e)) :
    Y.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 = T.signedScalarReadout j e := by
  rw [← hrow.tsum_eq, hrow.summable.tsum_sigma]
  change connectedScalar (Y.toPrimitive.paired j) (Y.toPrimitive.sourcePrepared j)
    (List.ofFn e) = _
  unfold connectedScalar
  exact tsum_congr (fun k => (hArity k).tsum_eq)

/-- The pair specialization of the signed all-order table is exactly the
Route B readout consumed. It needs only the two signed `HasSum`s and
the source-pair translation identity, not a full connected-output mass bound. -/
theorem p8YRead_of_pairRows {D : KernelChart} (Y : Item5PrescribedExpansion D)
    (hshift : ∀ j (i t : Fin 3) (z : Z), T.shellPair j ![(0,i),(-z,t)] =
      T.shellPair j ![(z,i),(0,t)])
    (hpair : ∀ j (e : Fin 2 → CoefficientRgEdge),
      Y.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 = T.signedScalarReadout j e)
    (j : ℕ) (i t : Fin 3) (p : ReferenceSamplingPlane) (u : ℂ)
    (hu : HasSum (fun z : Z => heightTestPhase p (-z) * T.shellPair j ![(z,i),(0,t)]) u) :
    p180Item5Read 1 Y j i t p u := by
  unfold p180Item5Read
  refine hu.congr_fun fun z => ?_
  have hh : p180Item5Pair (Y.connectedOutput j) ![i,t] z =
      T.signedScalarReadout j ![(0,i),(-z,t)] := hpair j ![(0,i),(-z,t)]
  rw [one_mul, hh, ← T.shellPair_eq_two_mul, hshift]

/-- Route B uses uniqueness of the native and prescribed Fourier sums. This
adapter needs the two signed `HasSum`s and does not require full connected
output mass. -/
theorem p8YRead_of_prefixStep {r : ℝ}
    (h0 : P8YPrefix T 0)
    (step : ∀ j, P8YPrefix T j → P8YPrefix T (j+1) ∧
      ∀ i t p, p ∈ Metric.ball 0 r →
        let P := (packet8NativeRunYPhysical T).toPrimitive
        let Y (z : Z) := connectedScalar (P.paired j) (P.sourcePrepared j)
          (List.ofFn (![(0,i),(-z,t)] : Fin 2 → CoefficientRgEdge))
        let X (z : Z) := T.signedScalarReadout j ![(z,i),(0,t)]
        ∃ v, HasSum (fun z => heightTestPhase p (-z) * (2 * X z)) v ∧
          HasSum (fun z => heightTestPhase p (-z) * (2 * Y z)) v) :
    ∀ j i t p, p ∈ Metric.ball 0 r → ∀ u,
      HasSum (fun z : Z => heightTestPhase p (-z) * T.shellPair j ![(z,i),(0,t)]) u →
      p180Item5Read 1 (packet8NativeRunYPhysical T) j i t p u := by
  have h (j : ℕ) : P8YPrefix T j := Nat.rec h0 (fun k ih => (step k ih).1) j
  intro j i t p hp u hu
  obtain ⟨v, hX, hY⟩ := (step j (h j)).2 i t p hp
  have hv : v = u := hX.unique hu
  subst u
  unfold p180Item5Read
  simp only [one_mul]
  exact hY

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

end
