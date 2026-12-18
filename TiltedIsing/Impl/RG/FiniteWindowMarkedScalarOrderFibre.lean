-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedModeShape
public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceRows

/-! # Ordering the signed scalar occurrences by their shapes -/

public section

open MeasureTheory Set TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open Packet7R1 GMT20Parameters TwoBlock

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- At a fixed connected order and conserving transfer list, the scalar shape read
expands into the original placed Wick histories. Restricting the chirality and
colour fixes those coordinates without changing the occurrence multiplicity. -/
theorem packet9MarkedScalarOccurrenceOrder_hasSum_of_shapes
    (w : Window) (g : ℝ) (j r : ℕ) {m : ℕ}
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (anchor : Fin m) (U : (Fin m → Bool) → SelectedPlaneWords)
    (χ : Fin m → Bool) (q : Fin m → ℤ × ℤ) (hq : ∑ i, q i = 0) (value : ℂ) :
    let c := packet7InitialRadius w.D
    let T := c / 2 * w.L
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let col := packet9MarkedChiralityColour ∘ χ
    let Shape := {d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) // d.r = r}
    let row (o : Packet9MarkedOccurrence m) :=
      packet9MarkedPeriodOccurrence w.D anchor j (fun _ => zAt w g j) w.L (U o.1) o
    let phase (x : Pos 0 m) := ∏ i, referenceUV_densityPhase T (-q i)
      (referenceUV_relativeTorusPositions T (.inr anchor) x (.inr i))
    let read (o : {o : Packet9MarkedOccurrence m // o.2.2.1.r = r}) :=
      if o.val.1 = χ ∧ o.val.2.1 = packet9MarkedChiralityColour ∘ o.val.1 then
        (T : ℂ)^2 * ∫ᵛ x, phase x ∂[ContinuousLinearMap.mul ℝ ℂ; row o.val]
      else 0
    (∀ (d : Shape) i, IsFiniteMeasure (selectedPlaneVertexInput d.val (U χ) col i).variation) →
    Summable read →
    HasSum (fun d : Shape => selectedPlaneOccurrenceFactor d.val * scalarPart (phiEmbed
      (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => splitAlg (substitute
        (finiteWindowTransferWord w (Prod.fst ∘ d.val.legs i)
          (selectedPlaneDirections ∘ d.val.legs i)
          (fun a => q (d.val.sourceSlots.symm ⟨i,a⟩))
          (selectedPlaneVertexInput d.val (U χ) col i))))))) value →
    HasSum read value := by
  classical
  intro c T C col Shape row phase read hFin hSummable hRead
  let O := {o : Packet9MarkedOccurrence m // o.2.2.1.r = r}
  let good (o : O) : Prop := o.val.1 = χ ∧ o.val.2.1 = packet9MarkedChiralityColour ∘ o.val.1
  let Wick (d : Shape) :=
    JetKernelOneStepWickHistories (selectedPlaneOccurrenceFamily d.val).blackVertex
      (selectedPlaneOccurrenceFamily d.val).whiteVertex
  let e : (Σ d : Shape, Wick d) ≃ {o : O // good o} :=
    { toFun := fun p => ⟨⟨⟨χ, col, p.1.val, p.2⟩, p.1.property⟩, rfl, rfl⟩
      invFun := fun o => ⟨⟨o.val.val.2.2.1, o.val.property⟩, o.val.val.2.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := by
        rintro ⟨⟨⟨χ', col', d, H⟩, hr⟩, hχ, hcol⟩
        change χ' = χ at hχ
        subst χ'
        change col' = col at hcol
        subst col'
        rfl }
  have hSupport : Function.support read ⊆ {o | good o} := by
    intro o ho
    by_contra h
    exact ho (ite_eq_right (show ¬ good o from h))
  have hAbs : Summable (fun p => read (e p).val) :=
    hSummable.comp_injective (Subtype.coe_injective.comp e.injective)
  have hFibre (d : Shape) := packet9MarkedScalarModeShape_read_eq_placed
    w g j anchor d.val (U χ) col q hq (hFin d)
  have hSum : HasSum (fun d : Shape => ∑ H : Wick d, read (e ⟨d,H⟩).val) value := by
    apply hRead.congr_fun
    intro d
    rw [hFibre d]
    apply Finset.sum_congr rfl
    intro H _
    simp only [read, e, Equiv.coe_fn_mk, col, and_self, ite_eq_left, row,
      packet9MarkedPeriodOccurrence, dite_eq_left w.pos, phase, T, c, Function.comp_def]
  have hSigma : HasSum (fun p : Σ d : Shape, Wick d => read (e p).val) value :=
    hSum.sigma_of_hasSum (fun d => hasSum_fintype (fun H : Wick d => read (e ⟨d,H⟩).val)) hAbs
  have hGood : HasSum (fun o : {o : O // good o} => read o.val) value := e.hasSum_iff.mp hSigma
  exact (hasSum_subtype_iff_of_support_subset hSupport).mp hGood

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
