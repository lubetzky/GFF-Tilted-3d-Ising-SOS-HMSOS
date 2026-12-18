-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPlanarTraversal
public import TiltedIsing.Impl.RG.FirstSourcesFreeEdges
public import Mathlib.Data.Finsupp.Order

/-! # Source-location carriers for the bulk marked norm

Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. A source multi-index counts the
original edge sources, with multiplicity; its spatial support includes
both endpoints of every edge with positive multiplicity. These are
carriers and algebraic helpers, not the source-marked estimate.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal NNReal
namespace TiltedIsing.Impl.RG
open Lozenge

/-- The source edge multi-index in Theorem 5.13 [`thm:bulk-first-step`]. -/
abbrev FirstBulkSourceMultiIndex := FirstSourceEdge →₀ ℕ

/-- Total source degree; the coefficient convention includes the
multi-index factorial in the Taylor coefficient, Theorem 5.13 [`thm:bulk-first-step`]. -/
def firstBulkSourceDegree (m : FirstBulkSourceMultiIndex) : ℕ :=
  m.sum (fun _ n => n)

@[simp] theorem firstBulkSourceDegree_zero : firstBulkSourceDegree 0 = 0 := by
  simp [firstBulkSourceDegree]

/-- Every nonzero multi-index has positive degree. -/
theorem firstBulkSourceDegree_pos {m : FirstBulkSourceMultiIndex} (hm : m ≠ 0) :
    0 < firstBulkSourceDegree m :=
  Finsupp.sum_pos (fun e he => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)) hm

/-- Both physical field occurrences of the original source edge, in
the same reflected coordinates as the effective kernel. -/
def firstBulkSourceEdgeOccurrences (e : FirstSourceEdge) : Finset FieldOccurrence :=
  {firstTreePlanarOccurrence (blackVertex e.1),
    firstTreePlanarOccurrence (whiteVertex (honeycombNeighborCoord e.1 e.2))}

/-- The source's scrS(S,m), Theorem 5.13 [`thm:bulk-first-step`]; multiplicities affect the
Taylor degree and weight, while locations occur once in the support. -/
noncomputable def firstBulkSourceMarkedSupport (S : Finset FieldOccurrence)
    (m : FirstBulkSourceMultiIndex) : Finset FieldOccurrence :=
  S ∪ m.support.biUnion firstBulkSourceEdgeOccurrences

@[simp] theorem firstBulkSourceMarkedSupport_zero (S : Finset FieldOccurrence) :
    firstBulkSourceMarkedSupport S 0 = S := by
  simp [firstBulkSourceMarkedSupport]

/-- The two possible kinds of root in the proof of Theorem 5.13 [`thm:bulk-first-step`] are exactly
membership in the remaining fields or in a positively marked input edge. -/
theorem mem_firstBulkSourceMarkedSupport (x : FieldOccurrence)
    (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) :
    x ∈ firstBulkSourceMarkedSupport S m ↔
      x ∈ S ∨ ∃ e, m e ≠ 0 ∧ x ∈ firstBulkSourceEdgeOccurrences e := by
  simp [firstBulkSourceMarkedSupport,Finsupp.mem_support_iff]

/-- Source supports combine by union under multiplication of Taylor
monomials. Nonnegative multiplicities cannot cancel a source location. -/
theorem firstBulkSourceMarkedSupport_add (S T : Finset FieldOccurrence)
    (m n : FirstBulkSourceMultiIndex) :
    firstBulkSourceMarkedSupport (S ∪ T) (m+n) =
      firstBulkSourceMarkedSupport S m ∪ firstBulkSourceMarkedSupport T n := by
  ext x
  simp only [mem_firstBulkSourceMarkedSupport,Finset.mem_union]
  constructor
  · rintro (hx | ⟨e,he,hx⟩)
    · rcases hx with hS | hT
      · exact Or.inl (Or.inl hS)
      · exact Or.inr (Or.inl hT)
    · have hmn : m e ≠ 0 ∨ n e ≠ 0 := by
        rw [Finsupp.add_apply] at he
        omega
      rcases hmn with hm | hn
      · exact Or.inl (Or.inr ⟨e,hm,hx⟩)
      · exact Or.inr (Or.inr ⟨e,hn,hx⟩)
  · rintro ((hS | ⟨e,he,hx⟩) | (hT | ⟨e,he,hx⟩))
    · exact Or.inl (Or.inl hS)
    · exact Or.inr ⟨e,by rw [Finsupp.add_apply]; omega,hx⟩
    · exact Or.inl (Or.inr hT)
    · exact Or.inr ⟨e,by rw [Finsupp.add_apply]; omega,hx⟩

/-- The full source-location anchored norm of the actual Taylor
coefficient family, exactly the sum in eq. (5.10) [`eq:source-marked-norm`]. -/
noncomputable def firstBulkSourceMarkedNorm
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) : ℝ≥0∞ :=
  ⨆ x : FieldOccurrence, ∑' S : Finset FieldOccurrence, ∑' m : FirstBulkSourceMultiIndex,
    if x ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
      (‖w S m‖ * c.val^S.card * (ρ : ℝ)^firstBulkSourceDegree m *
        Real.exp (a.val*anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0

/-- At zero source radius this is precisely the original anchored
kernel norm. In particular the extensive unmarked constant is excluded. -/
theorem firstBulkSourceMarkedNorm_zero
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) :
    firstBulkSourceMarkedNorm w a c 0 = anchoredKernelNorm (fun S => w S 0) a c := by
  unfold firstBulkSourceMarkedNorm anchoredKernelNorm
  congr 1
  funext x
  apply tsum_congr
  intro S
  rw [tsum_eq_single (0 : FirstBulkSourceMultiIndex)]
  · simp
  · intro m hm
    have hd : firstBulkSourceDegree m ≠ 0 := Nat.ne_of_gt (firstBulkSourceDegree_pos hm)
    simp [hd]

end TiltedIsing.Impl.RG
