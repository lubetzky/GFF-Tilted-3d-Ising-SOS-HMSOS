-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudget
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYEndpointMass
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYAdmissible
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysical
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory

/-! # Prefix data for the positive-radius native Y run -/

@[expose] public section

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

noncomputable section

local notation "Z" => ℤ × ℤ

variable {F : Family} {β x y d : ℝ}
variable {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
variable {w : LiquidHoneycombWeights}
variable (T : Packet8NativeTrajectoryAt hb hx w d)

/-- The prefix comparison required by the all-depth calibration: the prescribed
input agrees with the native source-free action, its paired kernel agrees with
the native pairing, and its analytic and low-band readouts agree through two
source legs. -/
def P8YPrefix (j : ℕ) : Prop :=
  let D := physicalKernelChart (movingNativeChart T.outer) false
  let P := (packet8NativeRunYPhysical T).toPrimitive
  let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
  (sourceRGActionSetoid T.native j).r (D.input (P.state j).1 (P.state j).2) U ∧
  (∀ l b, (P.paired j).value l b = (sourceRGPairing T.native T.shells j).value l b) ∧
  (∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0) ∧
  (∀ E : Finset CoefficientRgEdge, AnalyticAt ℂ (T.shellSource (E := E) j) 0) ∧
  ∀ m : ℕ, 0 < m → m ≤ 2 → ∀ (e : Fin m → CoefficientRgEdge) (n : ℕ), 2 ≤ n →
    ∀ (a : Fin n → Fin 4) (q : Fin n → ℝ × ℝ),
    (∀ i, momentumNorm (T.native.A (q i)) ≤ 2 * infraredScale T.native.shell j) →
    let L (b : Fin n → JetMultiIndex) (x : Fin n → Pt) :=
      P.sourcePrepared j (List.ofFn e) n (fun i => (a i,b i)) x * jetSymbolPhase a q x
    let R (b : Fin n → JetMultiIndex) (x : Fin n → Pt) :=
      T.signedLatticeReadout j n (fun i => (a i,b i)) x e * jetSymbolPhase a q x
    (∀ b, Summable (L b) ∧ Summable (R b)) ∧
    (∑ b, (∑' x, L b x) * jetWordMultiplier a b q) =
      ∑ b, (∑' x, R b x) * jetWordMultiplier a b q

/-- At depth zero, the prepared source is the corrected endpoint, including
the pinned first mark. -/
theorem p8YPrepared_zero (l : SourceWord) :
    (packet8NativeRunY T).toPrimitive.sourcePrepared 0 l = T.correctedSource l := by
  rw [Item5PrimitivePrefix.sourcePrepared_zero_eq_endpoint _
    (packet8NativeRunY_initialRatio T)]
  cases l with
  | nil => exact T.correctedSource_nil.symm
  | cons e es => exact packet8NativeRunY_initial T (e, es)

/-- A singleton successor retains the complete signed source difference and
adds the local contact once. The two `sourceR` terms encode the regenerated
trim correction, while the first normalized term keeps the untrimmed recursion. -/
theorem p8YPrepared_singleton (j : ℕ) (e : CoefficientRgEdge) :
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let P := (packet8NativeRunY T).toPrimitive
    let W := orderedField (P.paired j) (P.sourcePrepared j) [e]
    let N := sourceRGRawNormalize (T.prescription.normalization j)
    P.sourcePrepared (j+1) [e] =
      sourceRGRawAdd (sourceRGRawAdd (N W) (N (sourceRGRawSub (D.sourceR (j+1) e W) W)))
        (sourceLocal e (packet8NativeRunYContact T (j+1) e)) := by
  intro D P W N
  have hz : 1 + KernelChart.z (P.state (j+1)).1 = T.prescription.normalization j := by
    change 1 + ((packet8NativeRunY T).history (j+1)).2 = _
    rw [packet8NativeRunY_history_snd_succ]
    ring
  have hl : P.source (j+1) e = packet8NativeRunYContact T (j+1) e :=
    funext fun v => funext fun w => packet8NativeRunY_source_succ T j e v w
  change sourceRGRawAdd (sourceRGRawNormalize (1 + KernelChart.z (P.state (j+1)).1)
    (D.sourceR (j+1) e W)) (if j+1 ≠ 0 ∧ ([] : SourceWord) = [] then
    sourceLocal e (P.source (j+1) e) else fun _ _ _ => 0) = _
  rw [hz, ite_eq_left ⟨Nat.succ_ne_zero _, rfl⟩, hl]
  funext n a x
  simp only [N, sourceRGRawNormalize, sourceRGRawAdd, sourceRGRawSub]
  ring

/-- If every prefix comparison advances with the two signed tested sums equal,
then the induction supplies the exact band calibration consumed. -/
theorem p8YCalibration_of_prefixStep {r : ℝ} (_hr : 0 < r)
    (h0 : P8YPrefix T 0)
    (step : ∀ j, P8YPrefix T j → P8YPrefix T (j+1) ∧
      ∀ i t p, p ∈ Metric.ball 0 r →
        let P := (packet8NativeRunYPhysical T).toPrimitive
        let Y (z : Z) := connectedScalar (P.paired j) (P.sourcePrepared j)
          (List.ofFn (![(0,i),(-z,t)] : Fin 2 → CoefficientRgEdge))
        let X (z : Z) := T.signedScalarReadout j ![(z,i),(0,t)]
        ∃ v, HasSum (fun z => heightTestPhase p (-z) * (2 * X z)) v ∧
          HasSum (fun z => heightTestPhase p (-z) * (2 * Y z)) v) :
    (∀ j, P8YPrefix T j) ∧ Packet8NativeYBandCalibration T (packet8NativeRunYPhysical T) 1 r := by
  have h (j : ℕ) : P8YPrefix T j := Nat.rec h0 (fun k ih => (step k ih).1) j
  refine ⟨h, ?_⟩
  intro j i t p hp
  obtain ⟨v, hx, hy⟩ := (step j (h j)).2 i t p hp
  simp only [one_mul]
  exact hx.tsum_eq.trans hy.tsum_eq.symm

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

end
