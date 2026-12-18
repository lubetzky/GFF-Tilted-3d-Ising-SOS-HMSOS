-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeLocalFamily
import Mathlib.Tactic

/-!
# Regrouping normally summable kernel families

 These are signed kernel identities. Coefficientwise
summability is obtained from the full positive norm, including every
degree and all relative positions; it is not an extra flow hypothesis.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Evaluate the full kernel series without unfolding its proof fields. -/
theorem jetKernelTree_tsum_value {I : Type*} {p : Fin 2 → ℝ × ℝ}
    (K : I → JetKernel p) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (JetKernel.tsum K).value n a x = ∑' i, (K i).value n a x := rfl

/-- Finite total norm supplies coefficient summability in every degree,
including the two degrees excluded by the carrier support. -/
theorem jetKernelTree_coefficient_summable_all {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    Summable (fun i => (K i).value n a x) := by
  rcases n with _ | _ | n
  · have hz (i : I) : (K i).value 0 a x = 0 := (K i).support 0 a (by omega) x
    simp only [hz]; exact summable_zero
  · have hz (i : I) : (K i).value 1 a x = 0 := (K i).support 1 a (by omega) x
    simp only [hz]; exact summable_zero
  · exact JetKernel.coefficient_summable_of_sum_normAt_lt_top K κ ρ s hρ hs hK n a x

/-- The pre-trimming norm supplies the same joint coefficient
convergence in every degree at the next norm scale. -/
theorem jetKernelTree_sum_normAt_half_lt_top_of_pretrim {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hK : (∑' i, (K i).pretrimNorm κ ρ s) < ⊤) :
    (∑' i, (K i).normAt κ ρ (s / 2)) < ⊤ :=
  (ENNReal.tsum_le_tsum (fun i => (K i).normAt_half_le_pretrimNorm κ ρ s hκ hs)).trans_lt hK

/-- Dependent reindexing preserves a signed kernel sum once the joint
coefficient family is summable. -/
theorem jetKernelTree_tsum_sigma {I : Type*} {J : I → Type*}
    {p : Fin 2 → ℝ × ℝ} (K : (Σ i, J i) → JetKernel p)
    (hK : ∀ n a x, Summable (fun t => (K t).value n a x)) :
    JetKernel.tsum K = JetKernel.tsum (fun i => JetKernel.tsum (fun j => K ⟨i,j⟩)) := by
  apply JetKernel.ext_value
  funext n a x
  exact (hK n a x).tsum_sigma

/-- A product index can be grouped in either order under joint
coefficient summability. -/
theorem jetKernelTree_tsum_prod {I J : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I × J → JetKernel p)
    (hK : ∀ n a x, Summable (fun t => (K t).value n a x)) :
    JetKernel.tsum K = JetKernel.tsum (fun i => JetKernel.tsum (fun j => K (i,j))) := by
  apply JetKernel.ext_value
  funext n a x
  exact (hK n a x).tsum_prod

/-- Splitting the index keeps addition of the actual signed kernels. -/
theorem jetKernelTree_tsum_sum {I J : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (L : J → JetKernel p)
    (hK : ∀ n a x, Summable (fun i => (K i).value n a x))
    (hL : ∀ n a x, Summable (fun j => (L j).value n a x)) :
    JetKernel.tsum (Sum.elim K L) = (JetKernel.tsum K).add (JetKernel.tsum L) := by
  apply JetKernel.ext_value
  funext n a x
  exact (hK n a x).tsum_sum (hL n a x)

/-- The seven local leaves and the preceding irrelevant family sum to
the full input V. The local/irrelevant split keeps the SAME scale. -/
theorem jetKernelTreeInputFamily_tsum {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (s : ℝ) (l : JetLocalCoefficients) (K : I → JetKernel p)
    (hK : ∀ n a x, Summable (fun i => (K i).value n a x)) :
    JetKernel.tsum (jetKernelTreeInputFamily s l K) =
      (JetKernel.localize p s l).add (JetKernel.tsum K) := by
  rw [jetKernelTreeInputFamily, jetKernelTree_tsum_sum _ _
    (fun _ _ _ => (hasSum_fintype _).summable) hK, jetKernelTreeLocalLeaf_tsum]

/-- Scalar multiplication commutes with the full kernel series. -/
theorem jetKernelTree_smul_tsum {I : Type*} {p : Fin 2 → ℝ × ℝ}
    (K : I → JetKernel p) (c : ℂ) :
    (JetKernel.tsum K).smul c = JetKernel.tsum (fun i => (K i).smul c) := by
  apply JetKernel.ext_value
  funext n a x
  exact tsum_mul_left.symm

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTree_tsum_value`

```lean
theorem jetKernelTree_tsum_value {I : Type*} {p : Fin 2 → ℝ × ℝ}
    (K : I → JetKernel p) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (JetKernel.tsum K).value n a x = ∑' i, (K i).value n a x
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTree_coefficient_summable_all`

```lean
theorem jetKernelTree_coefficient_summable_all {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    Summable (fun i => (K i).value n a x)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTree_sum_normAt_half_lt_top_of_pretrim`

```lean
theorem jetKernelTree_sum_normAt_half_lt_top_of_pretrim {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hK : (∑' i, (K i).pretrimNorm κ ρ s) < ⊤) :
    (∑' i, (K i).normAt κ ρ (s / 2)) < ⊤
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTree_tsum_sigma`

```lean
theorem jetKernelTree_tsum_sigma {I : Type*} {J : I → Type*}
    {p : Fin 2 → ℝ × ℝ} (K : (Σ i, J i) → JetKernel p)
    (hK : ∀ n a x, Summable (fun t => (K t).value n a x)) :
    JetKernel.tsum K = JetKernel.tsum (fun i => JetKernel.tsum (fun j => K ⟨i,j⟩))
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTree_tsum_prod`

```lean
theorem jetKernelTree_tsum_prod {I J : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I × J → JetKernel p)
    (hK : ∀ n a x, Summable (fun t => (K t).value n a x)) :
    JetKernel.tsum K = JetKernel.tsum (fun i => JetKernel.tsum (fun j => K (i,j)))
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTree_tsum_sum`

```lean
theorem jetKernelTree_tsum_sum {I J : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (L : J → JetKernel p)
    (hK : ∀ n a x, Summable (fun i => (K i).value n a x))
    (hL : ∀ n a x, Summable (fun j => (L j).value n a x)) :
    JetKernel.tsum (Sum.elim K L) = (JetKernel.tsum K).add (JetKernel.tsum L)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreeInputFamily_tsum`

```lean
theorem jetKernelTreeInputFamily_tsum {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (s : ℝ) (l : JetLocalCoefficients) (K : I → JetKernel p)
    (hK : ∀ n a x, Summable (fun i => (K i).value n a x)) :
    JetKernel.tsum (jetKernelTreeInputFamily s l K) =
      (JetKernel.localize p s l).add (JetKernel.tsum K)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTree_smul_tsum`

```lean
theorem jetKernelTree_smul_tsum {I : Type*} {p : Fin 2 → ℝ × ℝ}
    (K : I → JetKernel p) (c : ℂ) :
    (JetKernel.tsum K).smul c = JetKernel.tsum (fun i => (K i).smul c)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
