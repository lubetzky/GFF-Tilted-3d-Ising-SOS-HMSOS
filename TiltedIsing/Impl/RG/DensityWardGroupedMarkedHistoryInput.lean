-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackRead
public import TiltedIsing.Impl.RG.SelectedScalarAllocatedTuple
public import TiltedIsing.Impl.RG.SelectedPlaneTaylorLocalizedActivity
import TiltedIsing.Impl.RG.DensityTransferWordRescale
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import all TiltedIsing.Impl.Reference.ReceivingContractions
import all TiltedIsing.Impl.Reference.PositionMaskedReads

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- A grouped singleton word with its incoming field divisor absorbed
in the signed coefficient. -/
@[expose] noncomputable def wardGroupedMarkedHistoryWord (d : ℂ)
    (v : ∀ q : SectorWord 1, VM q.1 1) (q : SelectedScalarInputWord) : NativeEarlierJoinWord 1 :=
  ⟨q.1.val, Prod.fst ∘ q.2, selectedPlaneDirections ∘ q.2, q.1.property.1,
    q.1.property.2, fun k => selectedPlaneDirections_length_le_two (q.2 k),
    d^(q.1.val/2) • v ⟨q.1.val,q.2,fun _ => 0⟩⟩

/-- Absorbing the divisor preserves the grouped price in the degree
weight reserved for the divided marked words. -/
theorem wardGroupedMarkedHistoryWord_mass_le
    (T κ ρ R b : ℝ) [Fact (0 < R*T)] (hR : 0 ≤ R) (hρ : 0 ≤ ρ)
    (hb : 1 ≤ b) (d : ℂ) (hd : ‖d‖ ≤ b)
    (v : ∀ q : SectorWord 1, VM q.1 1) (q : SelectedScalarInputWord) :
    let a := wardGroupedMarkedHistoryWord d v q
    nativeJetMass T κ (ρ/Real.sqrt b) R R a.dirs a.measure ≤
      nativeJetMass T κ ρ R R a.dirs (v ⟨q.1.val,q.2,fun _ => 0⟩) := by
  exact nativeSquareSource_inputDegreeReserve T κ ρ R R b hR hρ hb d hd _ _

/-- The same divided words read the actual rescaled marked polynomial on
the receiving mask. The proof works for either singleton transfer. -/
theorem wardGroupedMarkedHistoryWord_masked_hasSum_of_taggedRows
    (w : Window) (j : ℕ) (n : ℤ × ℤ) (d : ℂ) (v : ∀ q : SectorWord 1, VM q.1 1)
    [∀ q : SelectedScalarInputWord, IsFiniteMeasure (v ⟨q.1.val,q.2,fun _ => 0⟩).variation] :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    ∀ (X : Alg (irDim c w.L)) (u : Finset (Fin (4*irDim c w.L))),
    HasSum (fun q : SelectedScalarInputWord => (basis _).coord u (Q (finiteWindowTransferWord w
      (Prod.fst ∘ q.2) (selectedPlaneDirections ∘ q.2) (fun _ => n) (v ⟨q.1.val,q.2,fun _ => 0⟩))))
      ((basis _).coord u (Q X)) →
    HasSum (fun q => (basis _).coord u (Q (earlierJoinEval w (fun _ => n)
      (wardGroupedMarkedHistoryWord d v q)))) ((basis _).coord u (Q (rescaleEven d X))) := by
  intro c Q X u h
  obtain ⟨z, _, hQ⟩ := coord_receivingProjection c w.L j u
  have hScale (Y : Alg (irDim c w.L)) :
      (basis _).coord u (Q (rescaleEven d Y)) = d^(u.card/2) * (basis _).coord u (Q Y) := by
    simp only [Q, hQ, coord_rescaleEven, mul_left_comm]
  rw [hScale]
  refine (h.mul_left (d^(u.card/2))).congr_fun fun q => ?_
  rw [earlierJoinEval, wardGroupedMarkedHistoryWord, finiteWindowTransferWord_rescale, hScale]

/-- Finite variation on the full sector table supplies the divided masked read. -/
theorem wardGroupedMarkedHistoryWord_masked_hasSum
    (w : Window) (j : ℕ) (n : ℤ × ℤ) (d : ℂ) (v : ∀ q : SectorWord 1, VM q.1 1)
    [hFinite : ∀ q, IsFiniteMeasure (v q).variation] :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    ∀ (X : Alg (irDim c w.L)) (u : Finset (Fin (4*irDim c w.L))),
    HasSum (fun q : SelectedScalarInputWord => (basis _).coord u (Q (finiteWindowTransferWord w
      (Prod.fst ∘ q.2) (selectedPlaneDirections ∘ q.2) (fun _ => n) (v ⟨q.1.val,q.2,fun _ => 0⟩))))
      ((basis _).coord u (Q X)) →
    HasSum (fun q => (basis _).coord u (Q (earlierJoinEval w (fun _ => n)
      (wardGroupedMarkedHistoryWord d v q)))) ((basis _).coord u (Q (rescaleEven d X))) := by
  intro c Q X u h
  let (q : SelectedScalarInputWord) : IsFiniteMeasure (v ⟨q.1.val,q.2,fun _ => 0⟩).variation := hFinite _
  exact wardGroupedMarkedHistoryWord_masked_hasSum_of_taggedRows w j n d v X u h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
