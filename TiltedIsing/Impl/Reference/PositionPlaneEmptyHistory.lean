-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellPlacement
import all TiltedIsing.Impl.Reference.ContinuumOrientedPlacement
import Mathlib.Tactic

/-! # The empty contraction history of a single ordinary vertex -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- On one vertex the spanning tree has no displacement coordinates. -/
theorem nativePositionOneVertex_history_length
    {q : ℕ} {b w : Fin q → Fin 1} (H : JetKernelOneStepWickHistories b w) :
    H.1.val.toList.length = 0 := by
  have h := wickSpanningTrees_card H.1.property
  simp only [Fintype.card_fin] at h
  simpa using Nat.add_right_cancel (show H.1.val.card + 1 = 0 + 1 from h)

private theorem empty_mem_wickSpanningTrees :
    (∅ : Finset (ForestPair (Fin 1))) ∈ wickSpanningTrees := by
  classical
  rw [wickSpanningTrees, Finset.mem_filter, mem_forestEdgeSets]
  have hGraph : forestEdgeSetGraph (fun e : ForestPair (Fin 1) => e.1.1)
      (fun e => e.1.2) ∅ = ⊥ := by simp [forestEdgeSetGraph, forestHistoryGraph]
  rw [hGraph]
  refine ⟨SimpleGraph.isAcyclic_bot, ?_⟩
  ext i j
  simp [Fin.eq_zero i, Fin.eq_zero j]

/-- The uncontracted single vertex occurs once in the Wick sum. -/
theorem nativePositionOneVertex_emptyHistory_card (b w : Fin 0 → Fin 1) :
    Fintype.card (JetKernelOneStepWickHistories b w) = 1 := by
  classical
  have hEmpty : (∅ : Finset (ForestPair (Fin 1))) ∈ wickSpanningTrees :=
    empty_mem_wickSpanningTrees
  let H₀ : JetKernelOneStepWickHistories b w := by
    refine ⟨⟨∅, hEmpty⟩, ?_⟩
    change {h : ContractionHistory 0 (∅ : Finset (ForestPair (Fin 1))).toList.length //
      h ∈ compatibleContractionHistories (∅ : Finset (ForestPair (Fin 1))).toList b w}
    rw [Finset.toList_empty]
    refine ⟨(), ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩
  have hUnique (H : JetKernelOneStepWickHistories b w) : H = H₀ := by
    have hlen := nativePositionOneVertex_history_length H
    obtain ⟨⟨S, hS⟩, h⟩ := H
    change S.toList.length = 0 at hlen
    have hSeq : S = ∅ := Finset.card_eq_zero.mp (by simpa using hlen)
    subst S
    refine Sigma.ext (show (⟨∅, hS⟩ : {S // S ∈ wickSpanningTrees}) = H₀.1 from
      Subtype.ext rfl) ?_
    apply heq_of_eq
    apply Subtype.ext
    have hSub (r : ℕ) (hr : r = 0) : Subsingleton (ContractionHistory 0 r) := by
      subst r
      exact inferInstanceAs (Subsingleton Unit)
    exact (hSub _ hlen).elim _ _
  let : Unique (JetKernelOneStepWickHistories b w) := ⟨⟨H₀⟩, hUnique⟩
  exact Fintype.card_unique

/-- The empty determinant and empty covariance product leave precisely the
permutation sign of the surviving exterior occurrences. -/
theorem nativePositionOneVertex_emptyHistory_density {t : ℕ}
    (A : GaussianOccurrenceFamily (Fin 1) (0+0+t)) (C : Matrix (Fin 0) (Fin 0) ℂ)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :
    nativePositionHistoryDensity A C H.1.val H.2.val = A.wickSign := by
  have hlen := nativePositionOneVertex_history_length H
  obtain ⟨⟨S, hS⟩, h⟩ := H
  change S.toList.length = 0 at hlen
  have hSeq : S = ∅ := Finset.card_eq_zero.mp (by simpa using hlen)
  subst S
  let : IsEmpty (↑(∅ : Finset (ForestPair (Fin 1)))) :=
    ⟨fun i => Finset.notMem_empty i.val i.property⟩
  have hCube : Set.Icc (fun _ : (∅ : Finset (ForestPair (Fin 1))) => (0 : ℝ)) (fun _ => 1)
      = Set.univ := by
    ext x
    simp only [Set.mem_Icc, Set.mem_univ, iff_true]
    constructor <;> intro i <;> exact isEmptyElim i
  have hBase {r : ℕ} (hr : r = 0) (a : ContractionHistory 0 r) :
      contractionHistorySign a = 1 ∧ contractionCovarianceProduct C a = 1 := by
    subst r
    exact ⟨rfl, rfl⟩
  unfold nativePositionHistoryDensity
  rw [hCube, (hBase hlen h.val).1, (hBase hlen h.val).2]
  simp [Matrix.det_isEmpty, volume_pi, Measure.real_def, Measure.pi_empty_univ]

/-- A one-vertex placement leaves the sole incoming block at its supplied
positions, before selecting and pinning the exterior slots. -/
theorem nativePositionOneVertex_historyPlacement
    {q t : ℕ} {f src : Fin 1 → ℕ}
    (A : GaussianOccurrenceFamily (Fin 1) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin 1) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
    (x : Fin H.1.val.toList.length → ℝ × ℝ) :
    nativePositionHistoryPlacement A pick H root y x = y := by
  funext i l
  have hir : i = root := (Fin.eq_zero i).trans (Fin.eq_zero root).symm
  subst i
  unfold nativePositionHistoryPlacement
  simp [continuumTreeTranslation]

end TiltedIsing.Impl.Reference.Packet7R1
