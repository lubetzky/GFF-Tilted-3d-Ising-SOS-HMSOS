-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.PatternAlgebraWindow
import Mathlib.Tactic

/-!
# Source and pattern observables on a finite occupation record

These definitions use the full disjoint-pattern polynomial of Lemma 4.2 [`lem:pattern-algebra`].
Auxiliary vertices carry neither source nor interaction. Their only role is the
finite algebraic completion of the free kernel.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Grassmann

/-- The complete graph used for the finite auxiliary Berezin calculation. -/
def completeWindowGraph (N : ℕ) : FiniteBipartiteGraph N := ⟨Finset.univ⟩

/-- A physical-window pattern in the auxiliary graph. -/
def IsPhysicalWindowPattern {n : ℕ} (G : FiniteBipartiteGraph n)
    (P : BipartitePattern (completeWindowGraph (n + n))) : Prop :=
  ∀ e ∈ P.val, ∃ d : WindowEdge G, augmentedWindowEdge d.val = e

/-- The statement that interaction patterns lie in the physical finite window.
This is precisely the support restriction in Lemma 4.2 [`lem:pattern-algebra`]; the proof of Lemma 4.2 [`lem:pattern-algebra`]. -/
def WindowSupportedCoefficients {n : ℕ} (G : FiniteBipartiteGraph n)
    (c : BipartitePattern (completeWindowGraph (n + n)) → ℂ) : Prop :=
  ∀ P, ¬ IsPhysicalWindowPattern G P → c P = 0

/-- Extend the physical edge source by zero onto all auxiliary edges. -/
noncomputable def augmentedWindowSource {n : ℕ} (G : FiniteBipartiteGraph n)
    (a : WindowEdge G → ℂ) (e : Fin (n + n) × Fin (n + n)) : ℂ := by
  classical
  exact ∑ d : WindowEdge G, if augmentedWindowEdge d.val = e then a d else 0

/-- The total source on the occupied physical edges of a record. -/
noncomputable def windowRecordSource {n : ℕ} (G : FiniteBipartiteGraph n)
    (a : WindowEdge G → ℂ) (R : Finset (WindowEdge G)) : ℂ := by
  classical
  exact ∑ d : WindowEdge G, if d ∈ R then a d else 0

/-- Containment of an auxiliary pattern in the physical occupation record. -/
def WindowPatternContained {n : ℕ} (G : FiniteBipartiteGraph n)
    (R : Finset (WindowEdge G)) (P : BipartitePattern (completeWindowGraph (n + n))) : Prop :=
  ∀ e ∈ P.val, ∃ d ∈ R, augmentedWindowEdge d.val = e

/-- Allowed disjoint families in the occupation record, exactly as in the source's `F(M)`. -/
def WindowAllowedFamily {n : ℕ} (G : FiniteBipartiteGraph n)
    (R : Finset (WindowEdge G))
    (C : Finset (BipartitePattern (completeWindowGraph (n + n)))) : Prop :=
  ∀ P ∈ C, WindowPatternContained G R P ∧
    ∀ Q ∈ C, P ≠ Q → BipartitePatternsVertexDisjoint P Q

/-- The disjoint-pattern polynomial evaluated on a partial matching in the window.
The same definition makes sense for every record; no completion of the matching is chosen. -/
noncomputable def windowRecordPatternPolynomial {n : ℕ} (G : FiniteBipartiteGraph n)
    (c : BipartitePattern (completeWindowGraph (n + n)) → ℂ)
    (R : Finset (WindowEdge G)) : ℂ := by
  classical
  exact ∑ C : Finset (BipartitePattern (completeWindowGraph (n + n))),
    if WindowAllowedFamily G R C then ∏ P ∈ C, c P else 0

/-- The actual observable `F(M) exp(∑ A)` in Lemma 4.2 [`lem:pattern-algebra`]. -/
noncomputable def windowPatternSourceObservable {n : ℕ} (G : FiniteBipartiteGraph n)
    (c : BipartitePattern (completeWindowGraph (n + n)) → ℂ) (a : WindowEdge G → ℂ)
    (R : Finset (WindowEdge G)) : ℂ :=
  windowRecordPatternPolynomial G c R * Complex.exp (windowRecordSource G a R)

/-- Every permutation is a matching of the complete auxiliary graph. -/
def completeWindowMatching {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    BipartitePerfectMatching (completeWindowGraph N) := ⟨σ, by simp [completeWindowGraph]⟩

theorem windowPatternContained_permutation_iff {n : ℕ} (G : FiniteBipartiteGraph n)
    (P : BipartitePattern (completeWindowGraph (n + n)))
    (hP : IsPhysicalWindowPattern G P) (σ : Equiv.Perm (Fin (n + n))) :
    WindowPatternContained G (permutationWindowRecord G σ) P ↔
      PatternContainedInMatching P (completeWindowMatching σ) := by
  constructor
  · intro h e he
    obtain ⟨d, hd, hde⟩ := h e he
    have hh := (mem_permutationWindowRecord G σ d).mp hd
    rw [← hde]
    exact hh
  · intro h e he
    obtain ⟨d, hde⟩ := hP e he
    refine ⟨d, (mem_permutationWindowRecord G σ d).mpr ?_, hde⟩
    have hh := h e he
    rw [← hde] at hh
    exact hh

theorem windowRecordPatternPolynomial_permutation {n : ℕ} (G : FiniteBipartiteGraph n)
    (c : BipartitePattern (completeWindowGraph (n + n)) → ℂ)
    (hc : WindowSupportedCoefficients G c) (σ : Equiv.Perm (Fin (n + n))) :
    windowRecordPatternPolynomial G c (permutationWindowRecord G σ) =
      bipartitePatternPolynomial c (completeWindowMatching σ) := by
  classical
  unfold windowRecordPatternPolynomial bipartitePatternPolynomial
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hC : ∀ P ∈ C, IsPhysicalWindowPattern G P
  · have heq : WindowAllowedFamily G (permutationWindowRecord G σ) C ↔
        IsAllowedBipartitePatternFamily (completeWindowMatching σ) C := by
      unfold WindowAllowedFamily IsAllowedBipartitePatternFamily
      apply forall_congr'
      intro P
      apply forall_congr'
      intro hPC
      rw [windowPatternContained_permutation_iff G P (hC P hPC) σ]
    rw [heq]
  · push Not at hC
    obtain ⟨P, hPC, hP⟩ := hC
    have hz : (∏ Q ∈ C, c Q) = 0 := Finset.prod_eq_zero hPC (hc P hP)
    simp [hz]

theorem windowRecordSource_permutation {n : ℕ} (G : FiniteBipartiteGraph n)
    (a : WindowEdge G → ℂ) (σ : Equiv.Perm (Fin (n + n))) :
    windowRecordSource G a (permutationWindowRecord G σ) =
      bipartiteMatchingSourceSum (completeWindowMatching σ) (augmentedWindowSource G a) := by
  classical
  unfold windowRecordSource bipartiteMatchingSourceSum augmentedWindowSource
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp only [mem_permutationWindowRecord, augmentedWindowEdge, Prod.mk.injEq]
  rw [Finset.sum_eq_single (windowIndex n d.val.1)]
  · simp [eq_comm, completeWindowMatching]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

@[simp] theorem completeWindowGraph_sourceKernel_zero {N : ℕ}
    (K : Matrix (Fin N) (Fin N) ℂ) :
    bipartiteSourceKernel (completeWindowGraph N) (fun e => K e.1 e.2) 0 = K := by
  ext i j
  simp [bipartiteSourceKernel, bipartiteSourceWeight, completeWindowGraph]

end TiltedIsing.Impl.Dimers
