-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesOccurrencePartition
import Mathlib.Tactic

/-! # Exact occurrence blocks for the moment–cumulant expansion

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. A block is the subsequence of the
original occurrence list belonging to its input vertices. Its slots
are retained with their original order, and partition into arbitrary
blocks is a bijection of occurrence carriers.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}

/-- Original occurrence order after concatenating the complete inputs. -/
@[expose] noncomputable def firstTreeAllOccurrences (a : GaussianOccurrenceFamily V N) :
    List (Fin N) := ((Finset.univ.sort (· ≤ ·)).map a.words).flatten

theorem firstTreeAllOccurrences_nodup (a : GaussianOccurrenceFamily V N) :
    (firstTreeAllOccurrences a).Nodup := a.partition.nodup_iff.mpr (List.nodup_finRange N)

theorem firstTreeAllOccurrences_mem (a : GaussianOccurrenceFamily V N) (j : Fin N) :
    j ∈ firstTreeAllOccurrences a := a.partition.mem_iff.mpr (List.mem_finRange j)

/-- The occurrence subsequence in one block of an ordered input
partition. The empty block has the empty word. -/
@[expose] noncomputable def firstTreeBlockOccurrences (a : GaussianOccurrenceFamily V N)
    {r : ℕ} (f : V → Fin r) (j : Fin r) : List (Fin N) :=
  (firstTreeAllOccurrences a).filter (fun i => decide (f (a.owner i) = j))

theorem firstTreeBlockOccurrences_mem (a : GaussianOccurrenceFamily V N)
    {r : ℕ} (f : V → Fin r) (j : Fin r) (i : Fin N) :
    i ∈ firstTreeBlockOccurrences a f j ↔ f (a.owner i) = j := by
  simp [firstTreeBlockOccurrences, firstTreeAllOccurrences_mem]

theorem firstTreeBlockOccurrences_nodup (a : GaussianOccurrenceFamily V N)
    {r : ℕ} (f : V → Fin r) (j : Fin r) :
    (firstTreeBlockOccurrences a f j).Nodup :=
  (firstTreeAllOccurrences_nodup a).filter _

/-- Position in a block word is equivalent to an original occurrence
slot in that block. This includes every slot, even when physical
positions repeat or a block has odd integrated degree. -/
@[expose] noncomputable def firstTreeBlockSlotEquiv (a : GaussianOccurrenceFamily V N)
    {r : ℕ} (f : V → Fin r) (j : Fin r) :
    Fin (firstTreeBlockOccurrences a f j).length ≃ {i : Fin N // f (a.owner i) = j} :=
  Equiv.ofBijective
    (fun k => ⟨(firstTreeBlockOccurrences a f j).get k,
      (firstTreeBlockOccurrences_mem a f j _).mp (List.get_mem _ _)⟩)
    ⟨fun k l h => (firstTreeBlockOccurrences_nodup a f j).injective_get
      (congrArg Subtype.val h), fun i => by
        obtain ⟨k,hk⟩ := List.mem_iff_get.mp ((firstTreeBlockOccurrences_mem a f j i.val).mpr i.property)
        exact ⟨k,Subtype.ext hk⟩⟩

/-- All block positions biject with the original occurrence labels.
This is the exact global change of variables for independent fast/slow
choices in an ordered moment–cumulant term. -/
@[expose] noncomputable def firstTreeBlockPartitionEquiv (a : GaussianOccurrenceFamily V N)
    {r : ℕ} (f : V → Fin r) :
    (Σ j : Fin r, Fin (firstTreeBlockOccurrences a f j).length) ≃ Fin N :=
  (Equiv.sigmaCongrRight (firstTreeBlockSlotEquiv a f)).trans
    (Equiv.sigmaFiberEquiv (fun i => f (a.owner i)))

/-- Filtering sorted input vertices retains their original order. -/
theorem firstTreeSorted_filter (S : Finset V) (p : V → Bool) :
    (S.filter (fun i => p i = true)).sort (· ≤ ·) =
      (S.sort (· ≤ ·)).filter p := by
  apply (S.filter (fun i => p i = true)).sortedLT_sort.eq_of_mem_iff
    ((S.sortedLT_sort.pairwise.filter p).sortedLT)
  intro i
  simp

private theorem filter_family_words (a : GaussianOccurrenceFamily V N)
    (p : V → Bool) (l : List V) :
    ((l.map a.words).flatten).filter (fun j => p (a.owner j)) =
      (((l.filter p).map a.words).flatten) := by
  have hword (i : V) : (a.words i).filter (fun j => p (a.owner j)) =
      if p i then a.words i else [] := by
    by_cases hi : p i = true
    · rw [if_pos hi]
      apply List.filter_eq_self.mpr
      intro j hj
      simpa only [a.support i j hj] using hi
    · rw [if_neg hi]
      apply List.filter_eq_nil_iff.mpr
      intro j hj
      simpa only [a.support i j hj] using hi
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.flatten_cons, List.filter_append, hword, ih]
    by_cases hi : p i = true <;> simp [hi]

/-- The occurrence block is exactly the concatenation of its complete
input words, in the source vertex order. -/
theorem firstTreeBlockOccurrences_eq_words (a : GaussianOccurrenceFamily V N)
    {r : ℕ} (f : V → Fin r) (j : Fin r) :
    firstTreeBlockOccurrences a f j =
      (((Finset.univ.filter (fun i => f i = j)).sort (· ≤ ·)).map a.words).flatten := by
  unfold firstTreeBlockOccurrences firstTreeAllOccurrences
  rw [filter_family_words a (fun i => decide (f i = j)) (Finset.univ.sort (· ≤ ·))]
  have hs := firstTreeSorted_filter (Finset.univ : Finset V) (fun i => decide (f i = j))
  simp only [decide_eq_true_eq] at hs
  rw [← hs]

/-- Taking the product of the complete vertices of a block gives its
actual filtered occurrence word, retaining the original fermion order. -/
theorem firstTreeBlockOccurrence_product (a : GaussianOccurrenceFamily V N)
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : Fin N → M) {r : ℕ} (f : V → Fin r) (j : Fin r) :
    (((Finset.univ.filter (fun i => f i = j)).sort (· ≤ ·)).map (a.insertion v)).prod =
      ExteriorAlgebra.ιMulti ℂ (firstTreeBlockOccurrences a f j).length
        (v ∘ (firstTreeBlockOccurrences a f j).get) := by
  rw [ExteriorAlgebra.ιMulti_apply]
  change _ = (List.ofFn ((fun j => ExteriorAlgebra.ι ℂ (v j)) ∘
    (firstTreeBlockOccurrences a f j).get)).prod
  rw [← List.map_ofFn, List.ofFn_get]
  rw [firstTreeBlockOccurrences_eq_words]
  simp only [GaussianOccurrenceFamily.insertion, List.map_flatten, List.prod_flatten,
    List.map_map, Function.comp_def]
  rfl

end TiltedIsing.Impl.RG
