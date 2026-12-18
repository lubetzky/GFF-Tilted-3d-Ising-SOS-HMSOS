-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationOccurrence
import Mathlib.Tactic

/-! # Ordered occurrences of complete vertices

Theorem 5.10 [`thm:truncated_expectation_bound`]. Occurrences, rather than physical field labels, are
partitioned among vertices. The lists record the original order of each
monomial; their concatenation is a permutation of the full occurrence list.
-/

public section

open Classical

namespace TiltedIsing.Impl.RG

/-- The order of a complete list of distinct occurrences, relative to the
canonical order. It supplies the actual fermionic reordering sign. -/
@[expose] noncomputable def gaussianOccurrencePermutation {N : ℕ}
    (l : List (Fin N)) (hl : l.Perm (List.finRange N)) : Equiv.Perm (Fin N) := by
  have hlen : l.length = N := hl.length_eq.trans List.length_finRange
  let e : Fin l.length ≃ Fin N := Equiv.ofBijective l.get
    ⟨(hl.nodup_iff.mpr (List.nodup_finRange N)).injective_get, fun a => by
      have ha : a ∈ l := hl.mem_iff.mpr (List.mem_finRange a)
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
      exact ⟨i, hi⟩⟩
  exact (finCongr hlen.symm).trans e

theorem gaussianOccurrencePermutation_ofFn {N : ℕ}
    (l : List (Fin N)) (hl : l.Perm (List.finRange N)) :
    List.ofFn (gaussianOccurrencePermutation l hl) = l := by
  have hlen : l.length = N := hl.length_eq.trans List.length_finRange
  change List.ofFn (fun i : Fin N => l.get (Fin.cast hlen.symm i)) = l
  rw [← List.ofFn_congr hlen, List.ofFn_get]

/-- Reordering an actual exterior word contributes exactly the permutation
sign, without requiring distinct physical labels or linearly independent
external generators. -/
theorem gaussianOccurrenceWord_product {N : ℕ} {M : Type*}
    [AddCommGroup M] [Module ℂ M]
    (l : List (Fin N)) (hl : l.Perm (List.finRange N)) (v : Fin N → M) :
    (l.map (fun i => ExteriorAlgebra.ι ℂ (v i))).prod =
      ((gaussianOccurrencePermutation l hl).sign : ℂ) • ExteriorAlgebra.ιMulti ℂ N v := by
  have hp := (ExteriorAlgebra.ιMulti ℂ N).map_perm v (gaussianOccurrencePermutation l hl)
  rw [ExteriorAlgebra.ιMulti_apply] at hp
  change (List.ofFn ((fun i => ExteriorAlgebra.ι ℂ (v i)) ∘
    gaussianOccurrencePermutation l hl)).prod = _ at hp
  rw [← List.map_ofFn, gaussianOccurrencePermutation_ofFn] at hp
  simpa only [Function.comp_def, Units.smul_def, Int.cast_smul_eq_zsmul] using hp

/-- An ordered family of complete vertices on a finite occurrence carrier.
The support field assigns each occurrence to its vertex. The partition
field says every occurrence is used exactly once. Complete-vertex evenness
is stated separately in the theorem, as in Theorem 5.10 [`thm:truncated_expectation_bound`]. -/
structure GaussianOccurrenceFamily (V : Type*) [Fintype V] [LinearOrder V] (N : ℕ) where
  words : V → List (Fin N)
  owner : Fin N → V
  support : ∀ i a, a ∈ words i → owner a = i
  partition : (((Finset.univ.sort (· ≤ ·)).map words).flatten).Perm (List.finRange N)

/-- The complete vertex insertion, in its original generator order. -/
@[expose] noncomputable def GaussianOccurrenceFamily.insertion
    {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (a : GaussianOccurrenceFamily V N) {M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : Fin N → M) (i : V) : ExteriorAlgebra ℂ M :=
  ((a.words i).map (fun j => ExteriorAlgebra.ι ℂ (v j))).prod

theorem GaussianOccurrenceFamily.insertion_eq {V : Type*} [Fintype V] [LinearOrder V]
    {N : ℕ} (a : GaussianOccurrenceFamily V N)
    {M : Type*} [AddCommGroup M] [Module ℂ M] (v : Fin N → M) (i : V) :
    a.insertion v i = ExteriorAlgebra.ιMulti ℂ (a.words i).length (v ∘ (a.words i).get) := by
  rw [ExteriorAlgebra.ιMulti_apply]
  change a.insertion v i =
    (List.ofFn ((fun j => ExteriorAlgebra.ι ℂ (v j)) ∘ (a.words i).get)).prod
  rw [← List.map_ofFn, List.ofFn_get]
  rfl

/-- Reassemble all complete vertices before applying the Gaussian
functional. Its sign is the actual permutation of all field occurrences. -/
theorem GaussianOccurrenceFamily.product {V : Type*} [Fintype V] [LinearOrder V]
    {N : ℕ} (a : GaussianOccurrenceFamily V N)
    {M : Type*} [AddCommGroup M] [Module ℂ M] (v : Fin N → M) :
    (((Finset.univ.sort (· ≤ ·)).map (a.insertion v)).prod) =
      ((gaussianOccurrencePermutation _ a.partition).sign : ℂ) •
        ExteriorAlgebra.ιMulti ℂ N v := by
  rw [← gaussianOccurrenceWord_product _ a.partition]
  simp only [List.map_flatten, List.prod_flatten, List.map_map, Function.comp_def]
  rfl

end TiltedIsing.Impl.RG
