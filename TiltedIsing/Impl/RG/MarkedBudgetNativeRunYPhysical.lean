-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYConstruction
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartCausalEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedLocals

/-! # Physical state for the prescribed native Y expansion -/

@[expose] public section

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ}
variable {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
variable {w : LiquidHoneycombWeights}
variable (T : Packet8NativeTrajectoryAt hb hx w d)

/-- The prescribed expansion viewed with the matched physical history. -/
@[expose] noncomputable def packet8NativeRunYPhysical :
    Item5PrescribedExpansion (physicalKernelChart (movingNativeChart T.outer) false) :=
  let Y := packet8NativeRunY T
  let u := PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated
  let B := { Y.toItem5Expansion with history := fun j => (u j).1 (Fin.last j) }
  Item5PrescribedExpansion.ofExpansion B (fun j _ _ => Y.outgoing j)

/-- The physical view retains the corrected endpoint as its initial source. -/
theorem packet8NativeRunYPhysical_initial (p : PosWord) :
    (packet8NativeRunYPhysical T).initial p = T.correctedSource (p.1 :: p.2) := by
  change (packet8NativeRunY T).initial p = _
  exact packet8NativeRunY_initial T p

/-- The physical generated history starts with the zero incoming divisor. -/
theorem packet8NativeRunYPhysical_initialRatio :
    ((packet8NativeRunYPhysical T).history 0).2 = 0 := by
  change (((physicalKernelChart (movingNativeChart T.outer) false).referenceGenerated
    (physicalT2ReferenceScalar (movingNativeChart T.outer)) T.compensated
    (jetFlowLocalEncode (T.compensated.localReadout
      (infraredScale (physicalKernelChart (movingNativeChart T.outer) false).shell 0)))
    0).1 (Fin.last 0)).2 = 0
  rfl

/-- Matching keeps every incoming divisor of the physical expansion nonzero. -/
theorem packet8NativeRunYPhysical_nonzeroIncomingDivisors_of_isMatched
    (hT : T.IsMatched) :
    ∀ j, 1 + ((packet8NativeRunYPhysical T).history j).2 ≠ 0 := by
  intro j
  change 1 + KernelChart.z
    (PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated j).1 ≠ 0
  rw [T.nativeState_ratio_eq hT j]
  obtain ⟨_, _, h⟩ := hT.ratios
  rw [← (h j).1]
  exact (h j).2.2.2

/-- At depth zero, the physical source preparation is exactly its endpoint. -/
theorem packet8NativeRunYPhysical_prepared_zero (hT : T.IsMatched) (l : SourceWord) :
    (packet8NativeRunYPhysical T).toPrimitive.sourcePrepared 0 l =
      match l with
      | [] => T.compensated.value
      | e :: es => T.correctedSource (e :: es) := by
  let A := movingNativeChart T.outer
  let D := physicalKernelChart A false
  let V := T.compensated
  let v := jetFlowLocalEncode (V.localReadout (infraredScale D.shell 0))
  let f := physicalT2ReferenceScalar A
  let Y := packet8NativeRunY T
  let B := (packet8NativeRunYPhysical T).toItem5Expansion
  let ref : ReferenceScalar := fun k _ _ => Y.outgoing k
  have hrepr : packet8NativeRunYPhysical T = Item5PrescribedExpansion.ofExpansion B ref := rfl
  rw [hrepr, Item5PrescribedExpansion.ofExpansion_toPrimitive B ref
    (packet8NativeRunYPhysical_nonzeroIncomingDivisors_of_isMatched T hT)]
  have hzero : (B.history 0).2 = 0 := by
    change (((D.referenceGenerated f V v 0).1 (Fin.last 0)).2 = 0)
    rfl
  rw [Item5PrimitivePrefix.sourcePrepared_zero_eq_endpoint _ hzero]
  cases l with
  | nil =>
      change (packet8NativeRunY T).ordinary.value = T.compensated.value
      exact congrArg JetKernel.value (packet8NativeRunY_ordinary T)
  | cons e es =>
      change (packet8NativeRunY T).initial (e, es) = T.correctedSource (e :: es)
      rw [packet8NativeRunY_initial]

/-- Every nonempty shell-zero physical word reads its literal corrected
endpoint, with no residual convention at the empty word. -/
theorem packet8NativeRunYPhysical_prepared_zero_of_ne_nil
    (hT : T.IsMatched) (l : SourceWord) (hne : l ≠ []) :
    (packet8NativeRunYPhysical T).toPrimitive.sourcePrepared 0 l =
      T.correctedSource l := by
  rw [packet8NativeRunYPhysical_prepared_zero T hT l]
  cases l with
  | nil => exact False.elim (hne rfl)
  | cons e es => rfl

/-- Under matching, the state and pairing of the physical view are the native
state and the selected native pairing at every depth. -/
theorem p8YPhysical_state_of_isMatched (hT : T.IsMatched) (j : ℕ) :
    let P := (packet8NativeRunYPhysical T).toPrimitive
    P.state j = PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated j ∧
    P.paired j = sourceRGPairing T.native T.shells j := by
  intro P
  let A := movingNativeChart T.outer
  let D := physicalKernelChart A false
  let V := T.compensated
  let v := jetFlowLocalEncode (V.localReadout (infraredScale D.shell 0))
  let f := physicalT2ReferenceScalar A
  let B := (packet8NativeRunYPhysical T).toItem5Expansion
  let ref : ReferenceScalar := fun k _ _ => (packet8NativeRunY T).outgoing k
  have hz (k) : 1 + (B.history k).2 ≠ 0 := by
    change 1 + KernelChart.z (PhysicalT2BulkHistory.state A V k).1 ≠ 0
    rw [T.nativeState_ratio_eq hT k]
    obtain ⟨_, _, h⟩ := hT.ratios
    rw [← (h k).1]
    exact (h k).2.2.2
  have hhist (k : ℕ) : B.history k = D.referenceHistory f V v k :=
    D.referenceGenerated_prefix_eq f V v k (Fin.last k)
  have hp := D.referenceGenerated_eq_prescribed f V v j
  rw [← funext hhist] at hp
  have hstate : B.state j = PhysicalT2BulkHistory.state A V j :=
    Prod.ext (funext fun i : Fin (j + 1) => (hhist i.val).trans
      (D.referenceGenerated_prefix_eq f V v j i).symm) hp.symm
  constructor
  · change ((Item5PrescribedExpansion.ofExpansion B ref).toPrimitive.state j) = _
    rw [Item5PrescribedExpansion.ofExpansion_toPrimitive B ref hz,
      Item5PrimitivePrefix.state, Item5PrimitivePrefix.ofExpansion_ordinaryPrefix]
    exact hstate
  · change (Item5PrescribedExpansion.ofExpansion B ref).toPrimitive.paired j = _
    rw [Item5PrescribedExpansion.ofExpansion_paired B ref j (hz j), hstate]
    exact congrArg (sourceRGShellPairing T.native) (T.nativeShells_eq_shells hT j)

/-- The physical history stores the undivided quadratic coefficients. This
identity lets the kernel chart apply its prescribed divisor exactly once. -/
theorem p8YPhysical_quadratics_of_isMatched (hT : T.IsMatched) (j : ℕ) :
    let H := (packet8NativeRunYPhysical T).history j
    (∀ v, H.1.1 v = (1 + H.2) * (T.history.q j).1 v / 2) ∧
      ∀ v a, H.1.2.1 v a = (1 + H.2) * (T.history.q j).2 (v,a) := by
  intro H
  have hl := T.nativeState_localCoefficients_eq_prescription hT j
  have hz : 1 + H.2 ≠ 0 := by
    change 1 + KernelChart.z
      (PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated j).1 ≠ 0
    rw [T.nativeState_ratio_eq hT j]
    obtain ⟨_, _, h⟩ := hT.ratios
    rw [← (h j).1]
    exact (h j).2.2.2
  have he : (∀ v, H.1.1 v / (1 + H.2) = (T.history.q j).1 v / 2) ∧
      ∀ v a, H.1.2.1 v a / (1 + H.2) = (T.history.q j).2 (v,a) := by
    have h₁ := congrArg JetLocalCoefficients.nu hl
    have h₂ := congrArg JetLocalCoefficients.slope hl
    cases j with
    | zero =>
      have h0 : H.2 = 0 := rfl
      rw [h0, add_zero]
      simp only [div_one]
      exact ⟨congrFun h₁, fun v => congrFun (congrFun h₂ v)⟩
    | succ k => exact ⟨congrFun h₁, fun v => congrFun (congrFun h₂ v)⟩
  constructor
  · intro v
    rw [(div_eq_iff hz).mp (he.1 v)]
    ring
  · intro v a
    rw [(div_eq_iff hz).mp (he.2 v a), mul_comm]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

end
