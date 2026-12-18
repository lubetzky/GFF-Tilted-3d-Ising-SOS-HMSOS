-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysicalRestore
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYAllDepthChildren

/-! # Colour masks for the physical Y receiving induction -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Classical Packet3 Weak51 Weak51.FiniteWindow.TwoRun
open scoped NNReal

variable {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- Physical Y and its native child have equal adapted test pairings after
a colour mask, with every derivative label included in the sum. -/
@[expose] def P8YColorAdaptedPairingAt (j : ℕ) : Prop :=
  let P := (packet8NativeRunYPhysical T).toPrimitive
  ∀ {m : ℕ} (_hm : 0 < m) (e : Fin m → CoefficientRgEdge)
    {n : ℕ} (_hn : 2 ≤ n) (_he : Even n)
    (ok : (Fin n → Fin 4) → Prop) (φ : JetLowFamily Real.pi n),
    (∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion T.native j) →
    (∑ α : Fin n → JetLeg, ∑' x,
      (if ok (fun l => (α l).1) then P.sourcePrepared j (List.ofFn e) n α x else 0) *
        ∏ l, φ.jetValue l (α l) (x l)) =
    ∑ α : Fin n → JetLeg, ∑' x,
      T.runningVacuumChild j (fun α => ok (fun l => (α l).1)) α x e *
        ∏ l, φ.jetValue l (α l) (x l)

/-- The marked receiving invariant uses the same prefix and two disc masses
as physical Y, with the colour test at positive source orders. -/
@[expose] def P8YColorInductionInvariantAt (j : ℕ) (κ ρ : ℝ) : Prop :=
  P8YPrefix T j ∧
  (∀ {m : ℕ} (_hm : 0 < m) (e : Fin m → CoefficientRgEdge),
    let P := (packet8NativeRunYPhysical T).toPrimitive
    let U : Raw := P.sourcePrepared j (List.ofFn e)
    let V : Raw := fun n α x => T.signedLatticeReadout j n α x e
    let s := infraredScale T.native.shell j
    Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) ∧
    Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖V z.1 z.2.1 z.2.2‖)) ∧
  P8YColorAdaptedPairingAt T j

/-- A receiving step advances the colour pairing and records the complete
signed vacuum slot replacement at the outgoing depth. -/
@[expose] def P8YColorInductionSuccessorAt (j : ℕ) (κ ρ : ℝ) : Prop :=
  P8YColorInductionInvariantAt T j κ ρ →
    P8YColorInductionInvariantAt T (j+1) κ ρ ∧ P8YSlotReplacementAt (T := T) (j+1)

/-- The pointwise physical Y endpoint identification gives the colour pairing
at shell zero for every supported adapted test. -/
theorem p8YColorAdaptedPairing_zero_of_P188
    (hT : T.IsMatched) {a c K : P188.Pos} {r : ℝ≥0}
    (hP188 : P188.Corrected T a c K r) (hr : 0 < r) (hPrefix : P8YPrefix T 0) :
    P8YColorAdaptedPairingAt T 0 := by
  intro m hm e n hn he ok φ hSupport
  have h := p8YPhysical_allocatedChildTable_zero_of_P188 T hT hP188 hr hPrefix
  apply Finset.sum_congr rfl
  intro α _
  apply tsum_congr
  intro x
  exact congrArg (fun u : ℂ => u * ∏ l, φ.jetValue l (α l) (x l))
    (h.2 hm e (by omega : 0 < n) α x (fun β => ok (fun l => (β l).1)))

/-- The colour pairing can be used with a slot mask whose truth value only
depends on the word's colours. -/
theorem P8YColorAdaptedPairingAt.masked_eq_native
    {j : ℕ} (h : P8YColorAdaptedPairingAt T j)
    {m : ℕ} (hm : 0 < m) (e : Fin m → CoefficientRgEdge)
    {n : ℕ} (hn : 2 ≤ n) (he : Even n)
    (mask : (Fin n → JetLeg) → Prop) (ok : (Fin n → Fin 4) → Prop)
    (hMask : ∀ α, mask α ↔ ok (fun l => (α l).1)) (φ : JetLowFamily Real.pi n)
    (hφ : ∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion T.native j) :
    let P := (packet8NativeRunYPhysical T).toPrimitive
    (∑ α : Fin n → JetLeg, ∑' x,
      (if mask α then P.sourcePrepared j (List.ofFn e) n α x else 0) *
        ∏ l, φ.jetValue l (α l) (x l)) =
    ∑ α : Fin n → JetLeg, ∑' x,
      (if mask α then T.signedLatticeReadout j n α x e else 0) *
        ∏ l, φ.jetValue l (α l) (x l) := by
  have heq : mask = fun α => ok (fun l => (α l).1) := funext fun α => propext (hMask α)
  subst mask
  have hRead (α : Fin n → JetLeg) x :
      T.runningVacuumChild j (fun α => ok (fun l => (α l).1)) α x e =
        if ok (fun l => (α l).1) then T.signedLatticeReadout j n α x e else 0 := by
    rw [T.signedLatticeReadout_eq_fieldDifference j n α x hm e]
    simp only [Packet8NativeTrajectoryAt.runningVacuumChild, hm.ne', ite_false]
  simpa only [hRead] using h hm e hn he ok φ hφ

end TiltedIsing.Impl.RG
