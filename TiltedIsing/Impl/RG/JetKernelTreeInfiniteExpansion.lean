-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeFiniteExpansion
public import TiltedIsing.Impl.Tetris.CompatibleFamily
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-!
# Signed expansion over independently infinite child families
 The joint absolute-convergence
condition concerns the actual unsummed internal integrand. It is stronger
than a bound on the signed contracted output and is needed to justify
the Fubini step rather than assuming it as a formal manipulation.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Independent absolutely summable complex families have an absolutely
summable finite product, with exactly the product of their sums. -/
theorem jetKernelTree_finPi_product_hasSum :
    ∀ (r : ℕ) (I : Fin r → Type*) (F : (i : Fin r) → I i → ℂ),
      (∀ i, Summable (fun t => ‖F i t‖)) →
      Summable (fun t : (i : Fin r) → I i => ‖∏ i, F i (t i)‖) ∧
      HasSum (fun t : (i : Fin r) → I i => ∏ i, F i (t i))
        (∏ i, ∑' t, F i t) := by
  intro r
  induction r with
  | zero =>
    intro I F hF
    letI (i : Fin 0) : Fintype (I i) := Fin.elim0 i
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    convert hasSum_fintype (fun t : (i : Fin 0) → I i => ∏ i, F i (t i)) using 1 <;> simp
  | succ r ih =>
    intro I F hF
    obtain ⟨ht, hs⟩ := ih (fun i => I i.succ) (fun i => F i.succ) (fun i => hF i.succ)
    let e := TiltedIsing.Impl.Tetris.finPiSuccEquiv I
    have he (t : (i : Fin (r + 1)) → I i) :
        (∏ i, F i (t i)) = F 0 (e t).1 * ∏ i : Fin r, F i.succ ((e t).2 i) := by
      rw [Fin.prod_univ_succ]
      rfl
    have hp := (hF 0).mul_norm ht
    have hn : Summable (fun t : (i : Fin (r + 1)) → I i => ‖∏ i, F i (t i)‖) := by
      simp_rw [he]
      exact e.summable_iff.mpr hp
    refine ⟨hn, ?_⟩
    apply hn.of_norm.hasSum_iff.mpr
    calc
      _ = ∑' t : I 0 × ((i : Fin r) → I i.succ),
          F 0 t.1 * ∏ i : Fin r, F i.succ (t.2 i) := by
        simp_rw [he]
        exact e.tsum_eq (fun t => F 0 t.1 * ∏ i : Fin r, F i.succ (t.2 i))
      _ = (∑' t, F 0 t) * (∏ i : Fin r, ∑' t, F i.succ t) :=
        ((hF 0).of_norm.hasSum.mul hs hp.of_norm).tsum_eq
      _ = _ := (Fin.prod_univ_succ (fun i => ∑' t, F i t)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The infinite signed contraction expands over all ordered child
choices once. The final equality exchanges child choices with the
internal labelled-position sum only after joint absolute convergence.
Neither factorials nor signs are discarded in this argument. -/
theorem jetKernelTreeContraction_map_tsum_of_summable
    {L X : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : (L × X) → (L × X) → ℂ) (I : Fin r → Type*)
    (K : (i : Fin r) → I i →
      (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X)
    (hchild : ∀ (z : Fin (q + q) → L × X) (i : Fin r),
      Summable (fun t => ‖K i t
        (fun j => (jetKernelOneStepOccurrences z α x ((a.words i).get j)).1)
        (fun j => (jetKernelOneStepOccurrences z α x ((a.words i).get j)).2)‖))
    (hjoint : Summable (fun tz : ((i : Fin r) → I i) × (Fin (q + q) → L × X) =>
      ‖jetKernelOneStepInputProduct a (fun i => K i (tz.1 i))
        (jetKernelOneStepOccurrences tz.2 α x) *
          renormalizedVertexCumulant a (jetKernelOneStepCovariance g tz.2)‖)) :
    jetKernelOneStepContraction a g
      (fun i β y => ∑' t, K i t β y) α x =
      ∑' t : (i : Fin r) → I i,
        jetKernelOneStepContraction a g (fun i => K i (t i)) α x := by
  have he (z : Fin (q + q) → L × X) :
      jetKernelOneStepInputProduct a (fun i β y => ∑' t, K i t β y)
        (jetKernelOneStepOccurrences z α x) =
      ∑' t : (i : Fin r) → I i,
        jetKernelOneStepInputProduct a (fun i => K i (t i))
          (jetKernelOneStepOccurrences z α x) := by
    exact (jetKernelTree_finPi_product_hasSum r I
      (fun i t => K i t
        (fun j => (jetKernelOneStepOccurrences z α x ((a.words i).get j)).1)
        (fun j => (jetKernelOneStepOccurrences z α x ((a.words i).get j)).2))
      (hchild z)).2.tsum_eq.symm
  let F := fun (t : (i : Fin r) → I i) (z : Fin (q + q) → L × X) =>
    jetKernelOneStepInputProduct a (fun i => K i (t i))
      (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)
  have hF : Summable (Function.uncurry F) := hjoint.of_norm
  change (∑' z, jetKernelOneStepInputProduct a (fun i β y => ∑' t, K i t β y)
    (jetKernelOneStepOccurrences z α x) *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)) = ∑' t, ∑' z, F t z
  calc
    _ = ∑' z, ∑' t, F t z := by
      apply tsum_congr
      intro z
      rw [he]
      exact tsum_mul_right.symm
    _ = _ := hF.tsum_comm

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTree_finPi_product_hasSum`

```lean
theorem jetKernelTree_finPi_product_hasSum :
    ∀ (r : ℕ) (I : Fin r → Type*) (F : (i : Fin r) → I i → ℂ),
      (∀ i, Summable (fun t => ‖F i t‖)) →
      Summable (fun t : (i : Fin r) → I i => ‖∏ i, F i (t i)‖) ∧
      HasSum (fun t : (i : Fin r) → I i => ∏ i, F i (t i))
        (∏ i, ∑' t, F i t)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreeContraction_map_tsum_of_summable`

```lean
theorem jetKernelTreeContraction_map_tsum_of_summable
    {L X : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : (L × X) → (L × X) → ℂ) (I : Fin r → Type*)
    (K : (i : Fin r) → I i →
      (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X)
    (hchild : ∀ (z : Fin (q + q) → L × X) (i : Fin r),
      Summable (fun t => ‖K i t
        (fun j => (jetKernelOneStepOccurrences z α x ((a.words i).get j)).1)
        (fun j => (jetKernelOneStepOccurrences z α x ((a.words i).get j)).2)‖))
    (hjoint : Summable (fun tz : ((i : Fin r) → I i) × (Fin (q + q) → L × X) =>
      ‖jetKernelOneStepInputProduct a (fun i => K i (tz.1 i))
        (jetKernelOneStepOccurrences tz.2 α x) *
          renormalizedVertexCumulant a (jetKernelOneStepCovariance g tz.2)‖)) :
    jetKernelOneStepContraction a g
      (fun i β y => ∑' t, K i t β y) α x =
      ∑' t : (i : Fin r) → I i,
        jetKernelOneStepContraction a g (fun i => K i (t i)) α x
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
