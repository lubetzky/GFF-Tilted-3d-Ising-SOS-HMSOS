-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedScalarBalance
public import TiltedIsing.Impl.RG.FiniteWindowMarkedScalarOrderFibre
import all TiltedIsing.Impl.RG.FiniteWindowMarkedScalarShapeEquiv

/-! # The signed occurrence sum of the balanced transfer tuples -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open Packet7R1 GMT20Parameters TwoBlock

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The allocated scalar derivative at one conserving Fourier block and connected
order expands into the placed histories on the original ordered occurrences. -/
theorem packet9MarkedScalarOccurrenceOrder_hasSum_of_allocated
    (w : Window) (g : ℝ) (j r : ℕ) {m : ℕ}
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (anchor : Fin m) (U : (Fin m → Bool) → SelectedPlaneWords)
    (χ : Fin m → Bool) (q : Fin m → ℤ × ℤ) (hq : ∑ i, q i = 0) (value : ℂ) :
    let c := packet7InitialRadius w.D
    let T := c / 2 * w.L
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let col := packet9MarkedChiralityColour ∘ χ
    let row (o : Packet9MarkedOccurrence m) :=
      packet9MarkedPeriodOccurrence w.D anchor j (fun _ => zAt w g j) w.L (U o.1) o
    let read (o : {o : Packet9MarkedOccurrence m // o.2.2.1.r = r}) :=
      if o.val.1 = χ ∧ o.val.2.1 = packet9MarkedChiralityColour ∘ o.val.1 then
        (T : ℂ)^2 * ∫ᵛ x, (∏ i, referenceUV_densityPhase T (-q i)
          (referenceUV_relativeTorusPositions T (.inr anchor) x (.inr i)))
          ∂[ContinuousLinearMap.mul ℝ ℂ; row o.val]
      else 0
    (∀ (f n : ℕ) (legs : Fin f → SelectedPlaneLeg) (col' : Fin n → Fin 3),
      Even f → 0 < f → n ≤ m → IsFiniteMeasure (U χ f n legs col').variation) →
    Summable read →
    HasSum (fun p : Σ _ : Fin m → Fin (r + 1), Fin (r + 1) → SelectedScalarInputWord =>
      ((r + 1).factorial : ℂ)⁻¹ * scalarPart (phiEmbed
        (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => splitAlg (substitute
          (finiteWindowAllocatedTransferWord w (U χ) col q p.1 i (p.2 i))))))) value →
    HasSum read value := by
  classical
  intro c T C col row read hFin hRead hAlloc
  have hShapeFin (d : {d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) //
      d.r = r}) i : IsFiniteMeasure (selectedPlaneVertexInput d.val (U χ) col i).variation := by
    exact hFin _ _ _ _ (d.val.fields_even i) (d.val.fields_positive i) (by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective _ (d.val.sourceSlots_ordered i).injective)
  refine packet9MarkedScalarOccurrenceOrder_hasSum_of_shapes w g j r anchor U χ q hq value
    hShapeFin hRead ?_
  have hBal := packet9MarkedScalarOrder_hasSum_balanced_of_allocated w g j r (U χ) col q value
    (fun p i => hFin _ _ _ _ (p.2 i).1.property.1 (p.2 i).1.property.2 (by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _
        (finiteWindowAllocationSlots_strictMono p.1 i).injective)) hAlloc
  apply (packet9BalancedScalarTupleEquiv r m).hasSum_iff.mp
  apply hBal.congr_fun
  intro p
  simp only [packet9BalancedScalarTupleEquiv, Equiv.coe_fn_mk, selectedPlaneOccurrenceFactor,
    Nat.factorial_zero, Nat.cast_one, mul_one]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
