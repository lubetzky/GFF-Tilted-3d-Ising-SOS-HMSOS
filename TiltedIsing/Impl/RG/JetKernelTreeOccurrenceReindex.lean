-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeRetainedSigns
public import TiltedIsing.Impl.RG.FirstTreesOccurrenceRelabelling
import Mathlib.Tactic

/-!
# The fermionic sign of an occurrence relabeling

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The permutation here is a bijection of
occurrences, so repeated physical labels cause no exception. The complete
input word order is unchanged. This identifies the sign appearing inside
the actual selected cumulant, before any absolute values.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Relabeling the occurrence carrier composes its actual word permutation.
This includes the retained fields, rather than just integrated fields. -/
theorem jetKernelTree_occurrencePermutation_relabel {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N) (e : Equiv.Perm (Fin N)) :
    gaussianOccurrencePermutation _ (firstTreeOccurrenceRelabel a e).partition =
      e.symm * gaussianOccurrencePermutation _ a.partition := by
  apply Equiv.ext
  have he : List.ofFn (gaussianOccurrencePermutation _
      (firstTreeOccurrenceRelabel a e).partition) =
      List.ofFn (e.symm * gaussianOccurrencePermutation _ a.partition) := by
    rw [gaussianOccurrencePermutation_ofFn]
    calc
      _ = (((Finset.univ.sort (· ≤ ·)).map a.words).flatten).map e.symm := by
        simp only [firstTreeOccurrenceRelabel, List.map_flatten, List.map_map,
          Function.comp_def]
      _ = (List.ofFn (gaussianOccurrencePermutation _ a.partition)).map e.symm :=
        congrArg (List.map e.symm) (gaussianOccurrencePermutation_ofFn _ a.partition).symm
      _ = _ := by
        rw [List.map_ofFn]
        rfl
  intro x
  exact congrFun (List.ofFn_inj.mp he) x

/-- Exact transport of the signed Wick coefficient under occurrence
relabeling. Its pair-normalization factor is unchanged. -/
theorem jetKernelTree_wickSign_relabel {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (e : Equiv.Perm (Fin (q + q + n))) :
    (firstTreeOccurrenceRelabel a e).wickSign =
      (Equiv.Perm.sign e : ℂ) * a.wickSign := by
  unfold GaussianOccurrenceFamily.wickSign
  rw [jetKernelTree_occurrencePermutation_relabel]
  simp only [Equiv.Perm.sign_symm, map_mul, Int.cast_mul,
    Units.val_mul]
  ring

/-- A retained permutation extended by the identity on all integrated
occurrences. It preserves the black and white blocks individually. -/
@[expose] def jetKernelTreeRetainedPermutation (q : ℕ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (q + q + n)) :=
  (finSumFinEquiv.symm.trans ((Equiv.refl (Fin (q + q))).sumCongr σ)).trans
    finSumFinEquiv

/-- Extending by integrated identities contributes no extra sign. -/
theorem jetKernelTreeRetainedPermutation_sign (q : ℕ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (jetKernelTreeRetainedPermutation q σ) = Equiv.Perm.sign σ := by
  rw [jetKernelTreeRetainedPermutation, Equiv.Perm.sign_symm_trans_trans,
    Equiv.Perm.sign_sumCongr]
  simp

/-- The actual selected Wick sign contributes exactly the external
permutation sign, which the alternating reindexing cancels. -/
theorem jetKernelTree_wickSign_retained_relabel {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (σ : Equiv.Perm (Fin n)) :
    (firstTreeOccurrenceRelabel a (jetKernelTreeRetainedPermutation q σ)).wickSign =
      (Equiv.Perm.sign σ : ℂ) * a.wickSign := by
  rw [jetKernelTree_wickSign_relabel, jetKernelTreeRetainedPermutation_sign]

/-- Integrated occurrences are fixed pointwise by retained reindexing. -/
@[simp] theorem jetKernelTreeRetainedPermutation_integrated (q : ℕ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (i : Fin (q + q)) :
    jetKernelTreeRetainedPermutation q σ (Fin.castAdd n i) = Fin.castAdd n i := by
  simp [jetKernelTreeRetainedPermutation]

/-- Retained slots are transported by exactly the supplied permutation. -/
@[simp] theorem jetKernelTreeRetainedPermutation_external (q : ℕ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    jetKernelTreeRetainedPermutation q σ (Fin.natAdd (q + q) i) =
      Fin.natAdd (q + q) (σ i) := by
  simp [jetKernelTreeRetainedPermutation]

/-- Exact sign transport for the actual selected Berezin cumulant, not
just its absolute-value majorant. Its connected replica determinant is
unchanged because all integrated owners are fixed. -/
theorem jetKernelTree_cumulant_retained_relabel {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (σ : Equiv.Perm (Fin n)) (C : Matrix (Fin q) (Fin q) ℂ) :
    renormalizedVertexCumulant
      (firstTreeOccurrenceRelabel a (jetKernelTreeRetainedPermutation q σ)) C =
        (Equiv.Perm.sign σ : ℂ) * renormalizedVertexCumulant a C := by
  let b := firstTreeOccurrenceRelabel a (jetKernelTreeRetainedPermutation q σ)
  have hb : ∀ i, Even (b.words i).length :=
    firstTreeOccurrenceRelabel_even a _ heven
  have ho (i : Fin (q + q)) : b.owner (Fin.castAdd n i) =
      a.owner (Fin.castAdd n i) := by
    simp [b, firstTreeOccurrenceRelabel]
  unfold renormalizedVertexCumulant
  rw [b.physical_cumulant id id (renormalizedExternalVectors n) C hb,
    a.physical_cumulant id id (renormalizedExternalVectors n) C heven]
  simp only [Matrix.submatrix_id_id, ho]
  change (Grassmann.monomialBasis n).coord _
    ((b.wickSign * _) • _) = _
  rw [show b.wickSign = (Equiv.Perm.sign σ : ℂ) * a.wickSign from
    jetKernelTree_wickSign_retained_relabel a σ]
  simp only [map_smul, smul_eq_mul]
  ring

end TiltedIsing.Impl.RG

/-!
## Verbatim helper and diagnostic statements

### `jetKernelTree_occurrencePermutation_relabel`

```lean
theorem jetKernelTree_occurrencePermutation_relabel {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N) (e : Equiv.Perm (Fin N)) :
    gaussianOccurrencePermutation _ (firstTreeOccurrenceRelabel a e).partition =
      e.symm * gaussianOccurrencePermutation _ a.partition
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the complete proposition after the final binder colon, including any displayed let.
Scope and source mapping: the declaration docstring above; this is an internal helper or diagnostic, not a source-node completion.

### `jetKernelTree_wickSign_relabel`

```lean
theorem jetKernelTree_wickSign_relabel {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (e : Equiv.Perm (Fin (q + q + n))) :
    (firstTreeOccurrenceRelabel a e).wickSign =
      (Equiv.Perm.sign e : ℂ) * a.wickSign
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the complete proposition after the final binder colon, including any displayed let.
Scope and source mapping: the declaration docstring above; this is an internal helper or diagnostic, not a source-node completion.

### `jetKernelTreeRetainedPermutation_sign`

```lean
theorem jetKernelTreeRetainedPermutation_sign (q : ℕ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (jetKernelTreeRetainedPermutation q σ) = Equiv.Perm.sign σ
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the complete proposition after the final binder colon, including any displayed let.
Scope and source mapping: the declaration docstring above; this is an internal helper or diagnostic, not a source-node completion.

### `jetKernelTree_wickSign_retained_relabel`

```lean
theorem jetKernelTree_wickSign_retained_relabel {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (σ : Equiv.Perm (Fin n)) :
    (firstTreeOccurrenceRelabel a (jetKernelTreeRetainedPermutation q σ)).wickSign =
      (Equiv.Perm.sign σ : ℂ) * a.wickSign
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the complete proposition after the final binder colon, including any displayed let.
Scope and source mapping: the declaration docstring above; this is an internal helper or diagnostic, not a source-node completion.

### `jetKernelTreeRetainedPermutation_integrated`

```lean
@[simp] theorem jetKernelTreeRetainedPermutation_integrated (q : ℕ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (i : Fin (q + q)) :
    jetKernelTreeRetainedPermutation q σ (Fin.castAdd n i) = Fin.castAdd n i
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the complete proposition after the final binder colon, including any displayed let.
Scope and source mapping: the declaration docstring above; this is an internal helper or diagnostic, not a source-node completion.

### `jetKernelTreeRetainedPermutation_external`

```lean
@[simp] theorem jetKernelTreeRetainedPermutation_external (q : ℕ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    jetKernelTreeRetainedPermutation q σ (Fin.natAdd (q + q) i) =
      Fin.natAdd (q + q) (σ i)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the complete proposition after the final binder colon, including any displayed let.
Scope and source mapping: the declaration docstring above; this is an internal helper or diagnostic, not a source-node completion.

### `jetKernelTree_cumulant_retained_relabel`

```lean
theorem jetKernelTree_cumulant_retained_relabel {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (σ : Equiv.Perm (Fin n)) (C : Matrix (Fin q) (Fin q) ℂ) :
    renormalizedVertexCumulant
      (firstTreeOccurrenceRelabel a (jetKernelTreeRetainedPermutation q σ)) C =
        (Equiv.Perm.sign σ : ℂ) * renormalizedVertexCumulant a C
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the complete proposition after the final binder colon, including any displayed let.
Scope and source mapping: the declaration docstring above; this is an internal helper or diagnostic, not a source-node completion.
-/
