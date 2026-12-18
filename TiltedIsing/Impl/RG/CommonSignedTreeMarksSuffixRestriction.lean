-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineSuffix

import Mathlib.Logic.Embedding.Basic
import Mathlib.Tactic

/-! # Restricting a marked recursion to a specified insertion kind -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Reindex only the marked child's address. The ordinary siblings,
canonical datum and distinguished slot are kept in place. -/
@[expose] def SingleMarkStepIx.mapMarked {I M N : Type} (e : M ↪ N) :
    SingleMarkStepIx I M ↪ SingleMarkStepIx I N :=
  e.sumMap ((Function.Embedding.refl _).prodMap e |>.sumMap
    ((Function.Embedding.refl ℕ).sigmaMap fun _ => (Function.Embedding.refl _).prodMap
      ((Function.Embedding.refl _).prodMap (e.prodMap (Function.Embedding.refl _)))))

private theorem markedBranch_prepared_value_of_embedding
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    {I J : Type} (e : I ↪ J) (K : J → JetKernel D.p) {r : ℕ}
    (slot : Fin (r + 2)) (mark : I) (siblings : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) :
    let Q := D.rootInput H ((R.withMarked (fun a => K (e a))).insert (D.oldLocal H))
    let P := D.rootInput H ((R.withMarked K).insert (D.oldLocal H))
    ∀ i : Fin (r + 2),
      Q.term (singleMarkChildren markPreparedOrdinary markPreparedDistinguished slot mark siblings i) =
      P.term (singleMarkChildren markPreparedOrdinary markPreparedDistinguished slot (e mark) siblings i) := by
  intro Q P i
  let q : Fin (r + 2) → Q.Ix := singleMarkChildren markPreparedOrdinary markPreparedDistinguished slot mark siblings
  let p : Fin (r + 2) → P.Ix := singleMarkChildren markPreparedOrdinary markPreparedDistinguished slot (e mark) siblings
  change Q.term (q i) = P.term (p i)
  refine Fin.succAboveCases slot ?_ (fun k => ?_) i
  · have hq : q slot = markPreparedDistinguished mark :=
      Fin.insertNth_apply_same (α := fun _ => Q.Ix) slot _ _
    have hp : p slot = markPreparedDistinguished (e mark) :=
      Fin.insertNth_apply_same (α := fun _ => P.Ix) slot _ _
    change Q.term (q slot) = P.term (p slot)
    rw [hq, hp]
    rfl
  · have hq : q (slot.succAbove k) = markPreparedOrdinary (siblings k) :=
      Fin.insertNth_apply_succAbove (α := fun _ => Q.Ix) slot _ _ k
    have hp : p (slot.succAbove k) = markPreparedOrdinary (siblings k) :=
      Fin.insertNth_apply_succAbove (α := fun _ => P.Ix) slot _ _ k
    change Q.term (q (slot.succAbove k)) = P.term (p (slot.succAbove k))
    rw [hq, hp]
    rcases siblings k with u | u | u | a <;> rfl

/-- The marked address map changes only which seed is called. It commutes
with the actual chart step, including its pairing and sibling factorial. -/
theorem KernelChart.markedStep_term_mapMarked
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    {I J : Type} (e : I ↪ J) (K : J → JetKernel D.p) (a : SingleMarkStepIx R.Ix I) :
    D.sineMarkedStep H R (fun i => K (e i)) a = D.sineMarkedStep H R K (SingleMarkStepIx.mapMarked e a) := by
  rcases a with i | (⟨d, i⟩ | ⟨r, d, slot, mark, siblings⟩)
  · rfl
  · rfl
  · have he := funext (markedBranch_prepared_value_of_embedding D H R e K slot mark siblings)
    exact congrArg (fun inputs => (JetKernel.oneStepColorContraction (D.pair H) (r + 2) d inputs).smul
      ((r + 2).factorial : ℂ)⁻¹) he

/-- An injective selection at the insertion shell extends to all later
marked addresses. The signed kernels and the fixed trims are preserved
pointwise under that extension. -/
theorem KernelChart.markedSuffix_address_of_embedding
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (k : ℕ)
    {I J : Type} (e : I ↪ J) (K : J → JetKernel D.p) (n : ℕ) :
    let A := D.sineMarkedSuffix V h k (fun i => K (e i)) n
    let B := D.sineMarkedSuffix V h k K n
    ∃ f : A.1 ↪ B.1, ∀ a, A.2 a = B.2 (f a) := by
  induction n with
  | zero => exact ⟨e, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    let A := D.sineMarkedSuffix V h k (fun i => K (e i)) n
    let B := D.sineMarkedSuffix V h k K n
    let R := (D.rootOut V h (k + n)).map (D.rem (k + n + 1))
    let H : Hist (k + n + 1) := fun i => h i.val
    refine ⟨SingleMarkStepIx.mapMarked f, fun a => ?_⟩
    have h := congrArg (fun L : JetKernel D.p => D.rem (k + n + 2) L)
      (D.markedStep_term_mapMarked H R f B.2 a)
    have he : (fun i : A.1 => B.2 (f i)) = A.2 := (funext hf).symm
    rw [he] at h
    exact h

/-- In particular, the absolute mass of either tree-line or residual-entry
marks is bounded by the combined mass. This restriction retains the
multiplicity of every selected occurrence throughout the suffix. -/
theorem KernelChart.markedSuffix_mass_le_of_embedding
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (k : ℕ)
    {I J : Type} (e : I ↪ J) (K : J → JetKernel D.p) (n : ℕ) (weight : JetKernel D.p → ENNReal) :
    let A := D.sineMarkedSuffix V h k (fun i => K (e i)) n
    let B := D.sineMarkedSuffix V h k K n
    (∑' i, weight (A.2 i)) ≤ ∑' i, weight (B.2 i) := by
  intro A B
  obtain ⟨f, hf⟩ := D.markedSuffix_address_of_embedding V h k e K n
  exact (tsum_congr (fun i => congrArg weight (hf i))).le.trans
    (ENNReal.tsum_comp_le_tsum_of_injective f.injective (fun i => weight (B.2 i)))

end TiltedIsing.Impl.RG.Packet3
