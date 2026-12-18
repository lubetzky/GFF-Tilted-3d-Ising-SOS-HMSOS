-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFatTransformationCarrier
public import TiltedIsing.Impl.RG.FirstIntegrationFatExterior

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # Exterior algebra for the finite torus patch matrix

This is the algebraic part of the torus fat transformation from
`sec:first-integration#fat-transformation`, §5.3 [`sec:first-integration`]. It applies
to the actual quotient-indexed patch support and to every complex local
kernel. `RGTorusPatchKernel` is an arbitrary matrix carrier; this module
does not identify it with the canonical-completion torus kernel or prove
the local gauge identity. Geometric patch selection and determinant gain
are separate inputs to this carrier.
-/

public section
open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG
open Grassmann

/-- Block factorization of the torus patch matrix.  Only determinant
factors of selected patches remain; the unused balanced complement has
determinant one, as in the proof of Proposition 5.5 [`prop:fat_pattern`]. -/
theorem rgTorusPatchMatrix_det_patches {T : RGTorusShape} {n t : ℕ}
    (S : RGTorusPatchSupport T n t) (K : RGTorusPatchKernel T) :
    (rgTorusPatchMatrix S K).det =
      ∏ p : Fin t,
        ((rgTorusPatchMatrix S K).toSquareBlock S.patch (some p)).det := by
  letI : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  letI : LT (Option (Fin t)) := (inferInstance : Preorder (Option (Fin t))).toLT
  have htri : (rgTorusPatchMatrix S K).BlockTriangular S.patch := by
    intro i j hij
    exact rgTorusPatchMatrix_off_block S K i j (ne_of_gt hij)
  rw [htri.det_fintype, Fintype.prod_option]
  have hcompl :
      ((rgTorusPatchMatrix S K).toSquareBlock S.patch none).det = 1 := by
    have he : (rgTorusPatchMatrix S K).toSquareBlock S.patch none = 1 := by
      ext i j
      simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.toBlock,
        rgTorusPatchMatrix, i.property, Matrix.one_apply, Subtype.ext_iff]
    rw [he, Matrix.det_one]
  rw [hcompl, one_mul]

/-- Patch determinant lower bounds add in the exponent on the quotient
torus, with the identity complement contributing no loss. -/
theorem rgTorusPatchMatrix_gain_of_patch_gains {T : RGTorusShape} {n t : ℕ}
    (S : RGTorusPatchSupport T n t) (K : RGTorusPatchKernel T)
    (a : Fin t → ℝ)
    (ha : ∀ p, Real.exp (a p) ≤
      ‖((rgTorusPatchMatrix S K).toSquareBlock S.patch (some p)).det‖) :
    Real.exp (∑ p, a p) ≤ ‖(rgTorusPatchMatrix S K).det‖ := by
  rw [rgTorusPatchMatrix_det_patches, norm_prod, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    (fun p _ => ha p)

/-- The per-monomial exterior transformation on an RG torus. The matrix
is indexed by the finite support of actual black and white quotient
vertices; no global gauge or planar lift of the entire support is needed.
The determinant nonvanishing is required only for the division in the
displayed identity. -/
theorem rgTorusFat_exteriorTransformation_of_det_ne_zero
    {T : RGTorusShape} {n t N : ℕ}
    (S : RGTorusPatchSupport T n t) (K : RGTorusPatchKernel T)
    (hK : (rgTorusPatchMatrix S K).det ≠ 0)
    (b v : Fin n → GeneratorSpace N) (weight : ℂ) :
    weight • (ExteriorAlgebra.ιMulti ℂ n b * ExteriorAlgebra.ιMulti ℂ n v) =
      (weight / (rgTorusPatchMatrix S K).det) •
        (ExteriorAlgebra.ιMulti ℂ n
          (fun i => ∑ j, rgTorusPatchMatrix S K j i • b j) *
          ExteriorAlgebra.ιMulti ℂ n v) := by
  exact firstIntegrationFat_exterior_identity _ hK b v weight

end TiltedIsing.Impl.RG

end

/-!
## Statement — `rgTorusPatchMatrix_det_patches`

Lean statement, verbatim:

```lean
theorem rgTorusPatchMatrix_det_patches {T : RGTorusShape} {n t : ℕ}
    (S : RGTorusPatchSupport T n t) (K : RGTorusPatchKernel T) :
    (rgTorusPatchMatrix S K).det =
      ∏ p : Fin t,
        ((rgTorusPatchMatrix S K).toSquareBlock S.patch (some p)).det
```

* Torus period lattice: `T : RGTorusShape`, whose vertex carrier is the quotient by `rgPeriodLattice T.basis`.
* Selected support: `S : RGTorusPatchSupport T n t`; its patch labels are shared by black and white vertex lists.
* Kernel, including any unitary twist phases: `K : RGTorusPatchKernel T`.
* Determinant factorization: the displayed product contains exactly the selected patch blocks; the complement block contributes one in the proof.
* This is an algebraic carrier lemma for `sec:first-integration#fat-transformation`, §5.3 [`sec:first-integration`]; it does not claim that fatness supplies the support labels or determinant gains.

## Statement — `rgTorusPatchMatrix_gain_of_patch_gains`

Lean statement, verbatim:

```lean
theorem rgTorusPatchMatrix_gain_of_patch_gains {T : RGTorusShape} {n t : ℕ}
    (S : RGTorusPatchSupport T n t) (K : RGTorusPatchKernel T)
    (a : Fin t → ℝ)
    (ha : ∀ p, Real.exp (a p) ≤
      ‖((rgTorusPatchMatrix S K).toSquareBlock S.patch (some p)).det‖) :
    Real.exp (∑ p, a p) ≤ ‖(rgTorusPatchMatrix S K).det‖
```

* Quotient torus carrier and patch support: `T` and `S`.
* Local kernel, with arbitrary phases allowed: `K`.
* Per-patch exponent and determinant lower bounds: `a` and `ha`.
* Conclusion: the gains add over the disjoint blocks of the torus patch matrix; the complement block is the identity.
* Source mapping: determinant assembly in `sec:first-integration#fat-transformation`, §5.3 [`sec:first-integration`].

## Statement — `rgTorusFat_exteriorTransformation_of_det_ne_zero`

Lean statement, verbatim:

```lean
theorem rgTorusFat_exteriorTransformation_of_det_ne_zero
    {T : RGTorusShape} {n t N : ℕ}
    (S : RGTorusPatchSupport T n t) (K : RGTorusPatchKernel T)
    (hK : (rgTorusPatchMatrix S K).det ≠ 0)
    (b v : Fin n → GeneratorSpace N) (weight : ℂ) :
    weight • (ExteriorAlgebra.ιMulti ℂ n b * ExteriorAlgebra.ιMulti ℂ n v) =
      (weight / (rgTorusPatchMatrix S K).det) •
        (ExteriorAlgebra.ιMulti ℂ n
          (fun i => ∑ j, rgTorusPatchMatrix S K j i • b j) *
          ExteriorAlgebra.ιMulti ℂ n v)
```

* Torus carrier: `T` and `S` put the finite transformation on quotient vertices of the actual `rgPeriodLattice` torus.
* Arbitrary torus unitary phases: they are part of `K`; the exterior identity does not restrict them.
* Grassmann insertion: `b`, `v`, and `weight` occur universally in the identity.
* Division well-definedness: `hK` is used only by the quotient in the conclusion.
* Transformed black forms: the right side uses the transpose-column convention `∑ j, K j i • b j` of §5.3 [`sec:first-integration`].
* Source citation: `sec:first-integration#fat-transformation`, §5.3 [`sec:first-integration`]; this is the algebraic transformation clause, not the full torus entropy-patch conclusion.
-/
