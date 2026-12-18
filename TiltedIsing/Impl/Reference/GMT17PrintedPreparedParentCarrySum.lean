-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCarryJets
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFoldedSum
public import TiltedIsing.Impl.Reference.GMT17PrintedFunctionalTrajectory
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondFoldedSum
import TiltedIsing.Impl.Reference.GMT17PrintedSecondRecursiveFolded
import all TiltedIsing.Impl.Reference.GMT17PrintedCarryJets
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCarryTransport
import TiltedIsing.Impl.RG.JetKernelLocalSymbols
import Mathlib.Tactic

/-! # The complete signed printed sum and the top carry correction -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 MeasureTheory

/-- In the folded expansion a nontrivial tree is first summed over its
complete relative placements. The singleton is kept on its own address. -/
@[expose] noncomputable def preparedParentFoldedValue (a : ℝ) (j : ℕ)
    (s : ShellHistory (j + 1)) (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    GN (j + 1) d → ℂ
  | .inl hd => Functional.treeValue a (j + 1) s d (.inl hd) q
  | .inr τ =>
    torusPairing q fun k => ∑' p : τ.Positions (j + 1),
      τ.foldedParentSymbol a (j + 1) s p d q.color k

/-- The outer printed sum retains all its signs after folding. The inner
interchange uses `ShellTree.symbolMass_placement_bound` in
`ShellTree.hasSum_foldedParentSymbol`. -/
theorem preparedParentFoldedValue_hasSum_of_step (a : ℝ) (j : ℕ)
    (s : ShellHistory (j + 1)) (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (U : Action (j + 2)) (hU : Functional.Step a (j + 1) s U)
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    HasSum (preparedParentFoldedValue a j s d q) (U d q) := by
  refine (hU.2 d q).congr_fun ?_
  intro τ
  rcases τ with hd | τ
  · rfl
  · exact (τ.hasSum_foldedParentSymbol a (j + 1) s hZ hU.1 hz d q).tsum_eq.symm

/-- In the ordered conserving test, splitting the actual two-start vertex
into the canonical carry and the phase defect needs only the integrability
of the two continuous symbols against a compactly supported probe. -/
theorem preparedParentCanonicalCarry_test_split (D : InfraredShellData) (j : ℕ)
    (V : JetKernel chartCellFermi) (h : ℕ → JetFlowLocalVector × ℂ) :
    let w := 2 * (h (j + 1)).1.2.2
    let out := (chartTwoStartUnitCandidate D).rootOut V h (j + 1)
    ∃ i : out.Ix, ∀ (q : Probe (j + 2) 4) (r : ℝ), 0 < r →
      (∀ α, tsupport (q.packet α).density ⊆ Metric.ball 0 r) →
      conservingPairing q (fun p =>
        preparedParentPrintedCarryStart w 0 (preparedParentCarryCellMomenta p) +
          preparedParentPrintedCarryStart w e₁ (preparedParentCarryCellMomenta p)) =
        conservingPairing q (fun p => (out.term i).symbol 3 id (preparedParentCarryCellMomenta p)) +
        conservingPairing q (fun p => preparedParentCarryTransport w (preparedParentCarryPhase
          (preparedParentCarryCellMomenta p))) := by
  intro w out
  obtain ⟨i, hi⟩ := preparedParentCanonicalCarry_address (chartTwoStartUnitCandidate D) V h j
  have hK : out.term i = jetLocalQuartic chartCellFermi (h (j + 1)).1.2.2 := hi
  have hs (p : FreeMomenta 3) :
      (out.term i).symbol 3 id (preparedParentCarryCellMomenta p) = (h (j + 1)).1.2.2 :=
    (congrArg (fun K : JetKernel chartCellFermi =>
      K.symbol 3 id (preparedParentCarryCellMomenta p)) hK).trans
      (jetLocalQuartic_symbol _ _ _)
  refine ⟨i, fun q r hr hq => ?_⟩
  let F := fun p : FreeMomenta 3 => preparedParentCarryTransport w (preparedParentCarryPhase
    (preparedParentCarryCellMomenta p))
  have hF : Continuous F := by
    have hp (i : Fin 4) : Continuous (fun p : FreeMomenta 3 => preparedParentCarryCellMomenta p i) := by
      have hi := continuous_conservingMomenta (n := 3) i
      unfold preparedParentCarryCellMomenta
      fun_prop
    unfold F preparedParentCarryTransport preparedParentCarryPhase chartCellMomentum
    fun_prop
  have he (p : FreeMomenta 3) :
      preparedParentPrintedCarryStart w 0 (preparedParentCarryCellMomenta p) +
          preparedParentPrintedCarryStart w e₁ (preparedParentCarryCellMomenta p) =
        (h (j + 1)).1.2.2 + F p := by
    have hc : ∑ i, chartSignedPhysicalMomentum (preparedParentCarryCellMomenta p) i = 0 := by
      simp only [carryCellMomenta_physical, conservingMomenta, Fin.sum_cons, neg_add_cancel]
    rw [preparedParentPrintedCarryStart_eq _ _ _ hc, preparedParentPrintedCarryStart_eq _ _ _ hc]
    dsimp only [F, w, preparedParentCarryTransport]
    ring
  simp_rw [he, hs]
  unfold conservingPairing
  simp only [add_mul]
  rw [integral_add (integrable_conservingTest_of_continuousOn q hr continuousOn_const hq)
    (integrable_conservingTest_of_continuousOn q hr hF.continuousOn hq), mul_add]

/-- Updating only the singleton in the folded outer series splits that
address into the canonical chart test and the carry mark. The nontrivial
placement fibres in this identity still use their printed preparation. -/
theorem preparedParentFoldedValue_hasSum_withCarry_of_step (D : InfraredShellData)
    (j : ℕ) (V : JetKernel chartCellFermi) (h : ℕ → JetFlowLocalVector × ℂ)
    (a : ℝ) (s : ShellHistory (j + 1)) (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (hw : ((s (Fin.last (j + 1))).1 : ℂ) = 2 * (h (j + 1)).1.2.2)
    (U : Action (j + 2)) (hU : Functional.Step a (j + 1) s U)
    (q : Probe (j + 2) 4) (r : ℝ) (hr : 0 < r)
    (hq : ∀ α, tsupport (q.packet α).density ⊆ Metric.ball 0 r) :
    let w : ℂ := (s (Fin.last (j + 1))).1
    let out := (chartTwoStartUnitCandidate D).rootOut V h (j + 1)
    let τ₀ := GN.trivial j
    let C := fun p => preparedParentCarryCellMomenta p
    ∃ i : out.Ix,
      HasSum (fun τ : GN (j + 1) 1 =>
        if τ = τ₀ then conservingPairing q (fun p =>
          preparedParentPrintedCarryStart w 0 (C p) + preparedParentPrintedCarryStart w e₁ (C p))
        else preparedParentFoldedValue a j s 1 q τ)
        (U 1 q - localQuartic (j + 2) (s (Fin.last (j + 1))).1 1 q +
          conservingPairing q (fun p => (out.term i).symbol 3 id (C p)) +
          conservingPairing q (fun p =>
            preparedParentCarryTransport w (preparedParentCarryPhase (C p)))) := by
  classical
  intro w out τ₀ C
  obtain ⟨i, hi⟩ := preparedParentCanonicalCarry_test_split D j V h
  have H := preparedParentFoldedValue_hasSum_of_step a j s hZ hz U hU 1 q
  have hw' : w = 2 * (h (j + 1)).1.2.2 := hw
  let f := preparedParentFoldedValue a j s 1 q
  let inserted := conservingPairing q (fun p => preparedParentPrintedCarryStart w 0 (C p) +
    preparedParentPrintedCarryStart w e₁ (C p))
  have hs : inserted =
      conservingPairing q (fun p => (out.term i).symbol 3 id (C p)) +
      conservingPairing q (fun p => preparedParentCarryTransport w (preparedParentCarryPhase (C p))) := by
    unfold inserted
    rw [hw']
    exact hi q r hr hq
  have hf : f τ₀ = localQuartic (j + 2) (s (Fin.last (j + 1))).1 1 q := rfl
  refine ⟨i, ?_⟩
  have hu := H.add (hasSum_ite_eq τ₀ (inserted - f τ₀))
  have he :
      U 1 q + (inserted - f τ₀) =
        U 1 q - localQuartic (j + 2) (s (Fin.last (j + 1))).1 1 q +
          conservingPairing q (fun p => (out.term i).symbol 3 id (C p)) +
          conservingPairing q (fun p =>
            preparedParentCarryTransport w (preparedParentCarryPhase (C p))) := by
    rw [hf, hs]
    abel
  refine (he ▸ hu).congr_fun fun τ => ?_
  change (if τ = τ₀ then inserted else f τ) =
    f τ + (if τ = τ₀ then inserted - f τ₀ else 0)
  by_cases ht : τ = τ₀
  · subst τ
    simp
  · simp [ht, f]

/-- The nontrivial folded fibres specialize to the independently
compiled second-shell checkerboard fibres before comparing with chart
roots. D4 supplies summability on each of the two placement indices. -/
theorem preparedParentFoldedValue_second_fibre (a w z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hZ : ∀ i : Fin 2, 1 + (![(bareCoordinate a, 0), (w, z)] i).2 ≠ 0)
    (hD : ∀ i : Fin 2, dressingDefined i.val (![(bareCoordinate a, 0), (w, z)] i).2)
    (d : ℕ) (τ : ShellTree 1) (q : Probe 2 (2 * (d + 1))) :
    preparedParentFoldedValue a 0 ![(bareCoordinate a, 0), (w, z)] d q (.inr τ) =
      ∑' p, secondFoldedTerm a w z d τ q p := by
  let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
  have hfold := τ.hasSum_foldedParentSymbol a 1 s hZ hD hz d q
  have hraw := Functional.hasSum_placedTreeTest_recursiveTreeValue
    a 1 s hZ hD d (.inr τ) q
  have hsecond := secondFoldedTerm_hasSum_recursiveTreeValue a w z hz hZ hD d τ q
  exact (hfold.unique hraw).trans hsecond.tsum_eq.symm

end TiltedIsing.Impl.Reference.GMT17Printed
