-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosEnlargedCoefficients

/-! # Enlarged components in SOS reconstruction
The convention of §6 [`sec:transfer`]. Regrouping uses
actual connected components of the overlap graph, retaining the original defects.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open Set SimpleGraph TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
noncomputable section

local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
  (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
  {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : TiltedIsing.Impl.Tetris.IsMonotoneSurface φ.1}
  (h : twoStepHistory n Θ₁ Θ₂ φ hφ)

/-- Every defect belongs to the enlarged component containing its base component
(§6 [`sec:transfer`]). No defect is replaced by its footprint. -/
def sosReconstructionComponent (d : HistoryDefect h) :
    (sosEnlargedOverlapGraph S h).ConnectedComponent :=
  (sosEnlargedOverlapGraph S h).connectedComponentMk
    ((historyOverlapGraph h).connectedComponentMk d)

/-- The actual defects retained in one regrouped component (§6 [`sec:transfer`]). -/
def sosReconstructionDefects
    (A : (sosEnlargedOverlapGraph S h).ConnectedComponent) : Set (HistoryDefect h) :=
  {d | sosReconstructionComponent S h d = A}

/-- A base component belongs to precisely one enlarged component. Its defects are
retained there, and patterns of distinct enlarged components are disjoint
(`sec:sos-physical-limit#enlarged-history-component`, §6 [`sec:transfer`]). -/
theorem sosReconstruction_enlargedHistoryComponent :
    (∀ C : (historyOverlapGraph h).ConnectedComponent,
      ∃! A : (sosEnlargedOverlapGraph S h).ConnectedComponent, C ∈ A.supp) ∧
    (∀ A B : (sosEnlargedOverlapGraph S h).ConnectedComponent, A ≠ B →
      Disjoint (sosEnlargedComponentUnion S h A) (sosEnlargedComponentUnion S h B)) ∧
    (∀ A : (sosEnlargedOverlapGraph S h).ConnectedComponent,
      sosReconstructionDefects S h A =
        ⋃ C ∈ A.supp, C.supp) ∧
    (∀ d : HistoryDefect h,
      ∃! A : (sosEnlargedOverlapGraph S h).ConnectedComponent,
        d ∈ sosReconstructionDefects S h A) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C
    refine ⟨(sosEnlargedOverlapGraph S h).connectedComponentMk C, ?_, ?_⟩
    · exact (ConnectedComponent.mem_supp_iff _ _).mpr rfl
    · intro A hA
      exact ((ConnectedComponent.mem_supp_iff A C).mp hA).symm
  · intro A B hne
    apply Set.disjoint_left.mpr
    intro q hqA hqB
    obtain ⟨C, hC, hqC⟩ := Set.mem_iUnion₂.mp hqA
    obtain ⟨D, hD, hqD⟩ := Set.mem_iUnion₂.mp hqB
    have hCD : C ≠ D := by
      intro he
      subst D
      exact hne (((A.mem_supp_iff C).mp hC).symm.trans ((B.mem_supp_iff C).mp hD))
    have hadj : (sosEnlargedOverlapGraph S h).Adj C D :=
      ⟨hCD, q, Finset.mem_inter.mpr ⟨hqC, hqD⟩⟩
    have hDA := A.mem_supp_of_adj_mem_supp hC hadj
    exact hne (((A.mem_supp_iff D).mp hDA).symm.trans ((B.mem_supp_iff D).mp hD))
  · intro A
    ext d
    constructor
    · intro hd
      refine Set.mem_iUnion₂.mpr ⟨(historyOverlapGraph h).connectedComponentMk d, ?_, ?_⟩
      · exact (A.mem_supp_iff _).mpr hd
      · exact (ConnectedComponent.mem_supp_iff _ _).mpr rfl
    · intro hd
      obtain ⟨C, hC, hdC⟩ := Set.mem_iUnion₂.mp hd
      change (sosEnlargedOverlapGraph S h).connectedComponentMk
        ((historyOverlapGraph h).connectedComponentMk d) = A
      rw [(C.mem_supp_iff d).mp hdC]
      exact (A.mem_supp_iff C).mp hC
  · intro d
    exact ⟨sosReconstructionComponent S h d, rfl, fun A hA => hA.symm⟩

/-!
## `sec:sos-physical-limit#enlarged-history-component`
Lean statement, verbatim (the implicit variables are declared above):

```lean
theorem sosReconstruction_enlargedHistoryComponent :
    (∀ C : (historyOverlapGraph h).ConnectedComponent,
      ∃! A : (sosEnlargedOverlapGraph S h).ConnectedComponent, C ∈ A.supp) ∧
    (∀ A B : (sosEnlargedOverlapGraph S h).ConnectedComponent, A ≠ B →
      Disjoint (sosEnlargedComponentUnion S h A) (sosEnlargedComponentUnion S h B)) ∧
    (∀ A : (sosEnlargedOverlapGraph S h).ConnectedComponent,
      sosReconstructionDefects S h A =
        ⋃ C ∈ A.supp, C.supp) ∧
    (∀ d : HistoryDefect h,
      ∃! A : (sosEnlargedOverlapGraph S h).ConnectedComponent,
        d ∈ sosReconstructionDefects S h A)
```
* Source history and base components: `h`, `C : (historyOverlapGraph h).ConnectedComponent`.
* Source enlargement: `S` supplies the existing source scale regime; the graph is
  `sosEnlargedOverlapGraph S h`, joining precisely overlapping enlarged patterns.
* Regrouping: the first conjunct assigns every base component to exactly one graph component.
* Disjoint patterns: the second conjunct is disjointness of their actual pattern unions.
* All constituent defects retained: the third conjunct identifies retained defects with
  the union of base-component supports; the fourth gives their unique enlarged component.
* This is the structural convention, independent of the unfinished numerical mixed envelopes.
-/
end
end TiltedIsing.Impl.Sos
