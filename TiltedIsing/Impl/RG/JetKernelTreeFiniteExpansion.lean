-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepFinite
public import TiltedIsing.Impl.RG.JetKernelOneStepAlternating
public import TiltedIsing.Impl.RG.JetKernelOneStepNormalizedContraction
import Mathlib.Tactic

/-!
# Signed multilinear expansion on finite child families

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Every formula
retains the normalized exterior projection, all input and output
factorials, the branching factorial and field normalization. No norms
are taken in the expansion identities.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The normalized exterior projection commutes with a coefficientwise
normal family, retaining every external permutation sign. -/
theorem jetKernelTreeAlternating_tsum {L X I : Type*} {n : ℕ}
    (F : I → (Fin n → L) → (Fin n → X) → ℂ)
    (hF : ∀ α x, Summable (fun i => F i α x)) (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepAlternating (fun α x => ∑' i, F i α x) α x =
      ∑' i, jetKernelOneStepAlternating (F i) α x := by
  unfold jetKernelOneStepAlternating
  rw [tsum_mul_left, Summable.tsum_finsetSum
    (fun (π : Equiv.Perm (Fin n)) _ => (hF (α ∘ π) (x ∘ π)).mul_left (Equiv.Perm.sign π : ℂ))]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  exact tsum_mul_left.symm

/-- The normalized exterior projection is an actual complex linear map. -/
@[expose] noncomputable def jetKernelTreeAlternatingLinear {L X : Type*} (n : ℕ) :
    ((Fin n → L) → (Fin n → X) → ℂ) →ₗ[ℂ]
      ((Fin n → L) → (Fin n → X) → ℂ) where
  toFun := jetKernelOneStepAlternating
  map_add' F G := by
    funext α x
    simp [jetKernelOneStepAlternating, mul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    funext α x
    simp [jetKernelOneStepAlternating, Finset.mul_sum, mul_assoc, mul_left_comm]

/-- The signed finite-internal-window vertex as a multilinear map on
complete child kernel functions, with every scalar normalization. -/
@[expose] noncomputable def jetKernelTreeFiniteVertex {L X : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : (L × X) → (L × X) → ℂ) (ζ : ℂ)
    (S : Finset (Fin (q + q) → L × X)) :
    MultilinearMap ℂ (fun i : Fin r =>
      (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
      ((Fin n → L) → (Fin n → X) → ℂ) :=
  (ζ⁻¹ ^ (n / 2) * (Nat.factorial r : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a) •
    (jetKernelTreeAlternatingLinear n).compMultilinearMap
      (jetKernelOneStepFiniteContraction a g S)

/-- Every ordered tuple of child choices appears exactly once in the
finite expansion. The internal window and every field-selection datum
are unchanged, and the exterior signs precede any norm. -/
theorem jetKernelTreeFiniteVertex_map_sum {L X : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : (L × X) → (L × X) → ℂ) (ζ : ℂ)
    (S : Finset (Fin (q + q) → L × X)) (I : Fin r → Type*)
    (T : (i : Fin r) → Finset (I i))
    (K : (i : Fin r) → I i →
      (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ) :
    jetKernelTreeFiniteVertex a g ζ S (fun i => ∑ t ∈ T i, K i t) =
      ∑ t ∈ Fintype.piFinset T,
        jetKernelTreeFiniteVertex a g ζ S (fun i => K i (t i)) :=
  (jetKernelTreeFiniteVertex a g ζ S).map_sum_finset K T

/-- The same exact child expansion holds for the infinite internal
contraction when its actual selected integrands are summable. The
summability condition is local to a datum and each chosen child tuple;
it does not assume a tree expansion or a bound on the resulting sum. -/
theorem jetKernelTreeContraction_map_sum_of_summable
    {L X : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : (L × X) → (L × X) → ℂ) (I : Fin r → Type*)
    (T : (i : Fin r) → Finset (I i))
    (K : (i : Fin r) → I i →
      (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X)
    (hK : ∀ t ∈ Fintype.piFinset T,
      Summable (fun z : Fin (q + q) → L × X =>
        jetKernelOneStepInputProduct a (fun i => K i (t i))
          (jetKernelOneStepOccurrences z α x) *
            renormalizedVertexCumulant a (jetKernelOneStepCovariance g z))) :
    jetKernelOneStepContraction a g (fun i => ∑ t ∈ T i, K i t) α x =
      ∑ t ∈ Fintype.piFinset T,
        jetKernelOneStepContraction a g (fun i => K i (t i)) α x := by
  have he (z : Fin (q + q) → L × X) :
      jetKernelOneStepInputProduct a (fun i => ∑ t ∈ T i, K i t)
        (jetKernelOneStepOccurrences z α x) *
          renormalizedVertexCumulant a (jetKernelOneStepCovariance g z) =
      ∑ t ∈ Fintype.piFinset T,
        jetKernelOneStepInputProduct a (fun i => K i (t i))
          (jetKernelOneStepOccurrences z α x) *
            renormalizedVertexCumulant a (jetKernelOneStepCovariance g z) := by
    let M := (MultilinearMap.mkPiAlgebra ℂ (Fin r) ℂ).compLinearMap
      (jetKernelOneStepEvaluation a (jetKernelOneStepOccurrences z α x))
    have hm := M.map_sum_finset K T
    change jetKernelOneStepInputProduct a (fun i => ∑ t ∈ T i, K i t)
      (jetKernelOneStepOccurrences z α x) =
      ∑ t ∈ Fintype.piFinset T,
        jetKernelOneStepInputProduct a (fun i => K i (t i))
          (jetKernelOneStepOccurrences z α x) at hm
    rw [hm, Finset.sum_mul]
  unfold jetKernelOneStepContraction
  simp_rw [he]
  exact Summable.tsum_finsetSum hK

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTreeAlternating_tsum`

```lean
theorem jetKernelTreeAlternating_tsum {L X I : Type*} {n : ℕ}
    (F : I → (Fin n → L) → (Fin n → X) → ℂ)
    (hF : ∀ α x, Summable (fun i => F i α x)) (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepAlternating (fun α x => ∑' i, F i α x) α x =
      ∑' i, jetKernelOneStepAlternating (F i) α x
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreeFiniteVertex_map_sum`

```lean
theorem jetKernelTreeFiniteVertex_map_sum {L X : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : (L × X) → (L × X) → ℂ) (ζ : ℂ)
    (S : Finset (Fin (q + q) → L × X)) (I : Fin r → Type*)
    (T : (i : Fin r) → Finset (I i))
    (K : (i : Fin r) → I i →
      (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ) :
    jetKernelTreeFiniteVertex a g ζ S (fun i => ∑ t ∈ T i, K i t) =
      ∑ t ∈ Fintype.piFinset T,
        jetKernelTreeFiniteVertex a g ζ S (fun i => K i (t i))
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreeContraction_map_sum_of_summable`

```lean
theorem jetKernelTreeContraction_map_sum_of_summable
    {L X : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : (L × X) → (L × X) → ℂ) (I : Fin r → Type*)
    (T : (i : Fin r) → Finset (I i))
    (K : (i : Fin r) → I i →
      (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X)
    (hK : ∀ t ∈ Fintype.piFinset T,
      Summable (fun z : Fin (q + q) → L × X =>
        jetKernelOneStepInputProduct a (fun i => K i (t i))
          (jetKernelOneStepOccurrences z α x) *
            renormalizedVertexCumulant a (jetKernelOneStepCovariance g z))) :
    jetKernelOneStepContraction a g (fun i => ∑ t ∈ T i, K i t) α x =
      ∑ t ∈ Fintype.piFinset T,
        jetKernelOneStepContraction a g (fun i => K i (t i)) α x
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
