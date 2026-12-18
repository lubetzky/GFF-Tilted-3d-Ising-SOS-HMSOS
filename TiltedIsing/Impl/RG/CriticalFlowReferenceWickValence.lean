-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceLocalizedVertices
public import TiltedIsing.Impl.RG.FirstTreesOccurrencePartition
public import TiltedIsing.Impl.RG.TruncatedExpectationNode
import Mathlib.Tactic

/-! # Counting the incident lines of a reinserted local vertex -/

public section
namespace TiltedIsing.Impl.RG

/-- Every non-tadpole line incident to a vertex uses a distinct
occurrence of its input word. This holds for every complete Wick
matching, including matchings arising from a residual determinant. -/
theorem GaussianOccurrenceFamily.wickIncident_card_le_wordLength
    {V : Type*} [Fintype V] [LinearOrder V] {q t : ℕ}
    (A : GaussianOccurrenceFamily V (q + q + t)) (σ : Equiv.Perm (Fin q)) (v : V) :
    ((Finset.univ : Finset (Fin q)).filter (fun e =>
      (A.blackVertex e = v ∧ A.whiteVertex (σ e) ≠ v) ∨
      (A.whiteVertex (σ e) = v ∧ A.blackVertex e ≠ v))).card ≤ (A.words v).length := by
  classical
  let S := (Finset.univ : Finset (Fin q)).filter (fun e =>
    (A.blackVertex e = v ∧ A.whiteVertex (σ e) ≠ v) ∨
    (A.whiteVertex (σ e) = v ∧ A.blackVertex e ≠ v))
  let slot (e : Fin q) : Fin (q + q + t) :=
    if A.blackVertex e = v then Fin.castAdd t (Fin.castAdd q e)
    else Fin.castAdd t (Fin.natAdd q (σ e))
  have hinj : Function.Injective slot := by
    intro e f h
    have hv := congrArg Fin.val h
    dsimp only [slot] at hv
    split_ifs at hv <;> simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    · exact Fin.ext hv
    · omega
    · omega
    · exact σ.injective (Fin.ext (by omega))
  have hmap : Set.MapsTo slot (↑S : Set (Fin q)) (↑(A.words v).toFinset : Set (Fin (q + q + t))) := by
    intro e he
    change e ∈ S at he
    change slot e ∈ (A.words v).toFinset
    rw [List.mem_toFinset, firstTreeOccurrence_mem_word_iff]
    rcases (Finset.mem_filter.mp he).2 with h | h
    · rw [show slot e = Fin.castAdd t (Fin.castAdd q e) by simp only [slot, ite_eq_left h.1]]
      exact h.1
    · rw [show slot e = Fin.castAdd t (Fin.natAdd q (σ e)) by simp only [slot, h.2, ite_false]]
      exact h.1
  exact (Finset.card_le_card_of_injOn slot hmap hinj.injOn).trans_eq
    (List.toFinset_card_of_nodup (firstTreeOccurrenceWord_nodup A v))

/-- The four-line bound applies to an actual reinserted quadratic or
quartic Taylor jet, regardless of the size of its originating subgraph.
The same nonzero local word has total jet order at most one. -/
theorem criticalReference_localizedWickVertex_valence [JetSamplingKernel]
    {V : Type*} [Fintype V] [LinearOrder V] {q t : ℕ}
    (A : GaussianOccurrenceFamily V (q + q + t)) (σ : Equiv.Perm (Fin q)) (v : V)
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (l : JetLocalCoefficients)
    (a : Fin (A.words v).length → JetLeg) (x : Fin (A.words v).length → ℤ × ℤ)
    (h : (JetKernel.localize p s l).value (A.words v).length a x ≠ 0) :
    ((Finset.univ : Finset (Fin q)).filter (fun e =>
      (A.blackVertex e = v ∧ A.whiteVertex (σ e) ≠ v) ∨
      (A.whiteVertex (σ e) = v ∧ A.blackVertex e ≠ v))).card ≤ 4 ∧
      jetWordOrder a ≤ 1 := by
  have hinc := A.wickIncident_card_le_wordLength σ v
  rcases (JetKernel.localize_vertexSupport p s l _ a x h).2 with hq | hquartic
  · exact ⟨hinc.trans (by omega), hq.2⟩
  · exact ⟨hinc.trans (by omega), by omega⟩

end TiltedIsing.Impl.RG
