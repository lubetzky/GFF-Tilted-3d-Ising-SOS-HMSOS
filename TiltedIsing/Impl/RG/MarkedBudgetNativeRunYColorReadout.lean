-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYInitialColorDisc
public import TiltedIsing.Impl.Height.TestFourier
import all TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysicalRestore
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOrderedTranslation

/-! # The signed physical Y readout from colour-mask induction -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Height

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}

/-- The fixed-arity scalar comparison only uses the analytic part of the
physical prefix and the actual vacuum slot replacement. The argument
applies at the corrected endpoint as well as at a positive shell. -/
theorem p8YArityAt_of_prefix_and_slots
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched) (j : ℕ)
    (hPrefix : P8YPrefix T j) (hMass : P8YAllocationRowsSummableAt (T := T) j)
    (hSlot : P8YSlotReplacementAt (T := T) j)
    (hRows : ∀ {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge),
      HasSum (fun u => coefficientRgSourceTupleReadout (p180NativeTerm T j u) e)
        (T.signedScalarReadout j e)) :
    P8YArityAt T j := by
  unfold P8YArityAt
  dsimp only
  intro m e r
  let B := (packet8NativeRunYPhysical T).toPrimitive
  let g := sourceRGPairing T.native T.shells j
  let N : SourceWord → Raw := fun v n a x => T.signedLatticeReadout j n a x v.get
  let l := List.ofFn e
  have hl : l.length = m+1 := List.length_ofFn
  have hne : l ≠ [] := fun h => by simp [h] at hl
  have he : l.get = e ∘ Fin.cast hl := funext (List.get_ofFn e)
  have hg : B.paired j = g := (p8YPhysical_state_of_isMatched T hT j).2
  have hA (E : Finset CoefficientRgEdge) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
      AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
          T.sourceField j A n α x) 0 := by
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    convert (hPrefix.2.2.1 E n α x).sub (analyticAt_const (v := U.value n α x)) using 1
    funext A
    simp [Packet8NativeTrajectoryAt.runningSourceInput, U, sourceRGRawAdd]
  change HasSum (fun c : SourceRGVacuumColorDatum (r+1) =>
    connectedScalarRoot (B.paired j) (B.sourcePrepared j) l ⟨r,c⟩) _
  rw [hg]
  have hR := (hRows e).summable.sigma_factor r
  refine (hR.hasSum.sigma (fun c => (hR.sigma_factor c).hasSum)).congr_fun ?_
  intro c
  refine q8Root_of_allocations g (B.sourcePrepared j) N l hne c _ (hR.sigma_factor c)
    (hMass e r c) (hSlot e r c) ?_
  intro M z
  have hTaylor := q8Taylor_of_analytic T j l hA c M z
  rw [he, sourceTupleReadout_cast _ hl.symm] at hTaylor
  exact hTaylor

/-- Induct over the colour-mask successors and read the physical lattice
pair with the same axis and translation convention as the atomic budget. -/
theorem p8YPhysical_item5Read_of_colorSuccessors
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {κ ρ : ℝ} (hZero : P8YColorInductionInvariantAt T 0 κ ρ)
    (hZeroSlot : P8YSlotReplacementAt (T := T) 0)
    (hStep : ∀ j, P8YColorInductionSuccessorAt T j κ ρ)
    (hMass : ∀ j, P8YAllocationRowsSummableAt (T := T) j)
    (hRows : ∀ j {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge),
      HasSum (fun u => coefficientRgSourceTupleReadout (p180NativeTerm T j u) e)
        (T.signedScalarReadout j e))
    (hShift : ∀ j (i t : Fin 3) (z : ℤ × ℤ), T.shellPair j ![(0,i),(-z,t)] =
      T.shellPair j ![(z,i),(0,t)]) :
    ∀ j i t p u, HasSum (fun z : ℤ × ℤ => heightTestPhase p (-z) * T.shellPair j ![(z,i),(0,t)]) u →
      p180Item5Read 1 (packet8NativeRunYPhysical T) j i t p u := by
  have hAll (j : ℕ) : P8YColorInductionInvariantAt T j κ ρ ∧ P8YSlotReplacementAt (T := T) j := by
    induction j with
    | zero => exact ⟨hZero, hZeroSlot⟩
    | succ j ih => exact hStep j ih.1
  apply p8YRead_of_pairRows T (packet8NativeRunYPhysical T) hShift
  intro j e
  exact p8Connected_eq_of_arity T (packet8NativeRunYPhysical T) j e (hRows j e)
    (p8YArityAt_of_prefix_and_slots T hT j (hAll j).1.1 (hMass j) (hAll j).2 (hRows j) e)

end TiltedIsing.Impl.RG
