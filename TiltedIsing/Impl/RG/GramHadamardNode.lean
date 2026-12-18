-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FatPatternResidualGramDeterminant

/-! # Internal mixed Gram–Hadamard inequality

This replaces `external-GentileMP-gram-hadamard` by an internal proof.
The index includes the empty family; completeness and linear independence
are not required.
-/

public section
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Mixed Gram–Hadamard inequality, used in the proof of Proposition 5.5 [`prop:fat_pattern`]; §5.3 [`sec:first-integration`]. The determinant is bounded by the product of the norms
of the two vector families. -/
theorem gramHadamardNode {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (m : ℕ) (u v : Fin m → E) :
    ‖(Matrix.of fun i j => ⟪u i, v j⟫_ℂ).det‖ ≤
      (∏ i, ‖u i‖) * ∏ j, ‖v j‖ :=
  fatPatternGramHadamard u v

end TiltedIsing.Impl.RG

/-!
## External-GentileMP-gram-hadamard (internal replacement)

Lean statement, verbatim:
```lean
theorem gramHadamardNode {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (m : ℕ) (u v : Fin m → E) :
    ‖(Matrix.of fun i j => ⟪u i, v j⟫_ℂ).det‖ ≤
      (∏ i, ‖u i‖) * ∏ j, ‖v j‖
```

* Hilbert-space vectors: `E` and the two families `u v`; the proof works
  in any complex inner-product space, so no completeness is needed.
* Every size: `(m : ℕ)`, including zero.
* Mixed Gram matrix: `Matrix.of fun i j => ⟪u i, v j⟫_ℂ`, with the
  first argument conjugate-linear, as in the proof of Proposition 5.5 [`prop:fat_pattern`].
* Absolute determinant bound: the norm of the complex determinant is
  bounded by the product of all row and column vector norms.
* Constants and extra premises: none.
* Proof: a singular mixed Gram matrix has zero determinant. Otherwise
  the second family is independent; project the first family onto its
  span, use orthonormal coordinates and determinant multiplicativity,
  then Hadamard and contraction of orthogonal projection. The imported
  `fatPatternGramHadamard` supplies this internal proof.
-/
