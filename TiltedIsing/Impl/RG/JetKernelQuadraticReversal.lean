-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticReadoutAssembly
public import TiltedIsing.Impl.RG.JetKernelFormNull
public import TiltedIsing.Impl.RG.JetKernelLowSummationByPartsGeneral
import Mathlib.Tactic

/-! # Exact reversal of quadratic input coefficients

Antisymmetry and trivial same-flavor character
relate both ordered quadratic sectors before any absolute value.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Reversing the two occurrences reverses the relative displacement
and contributes the exterior sign, including all derivative words. -/
theorem JetKernel.quadratic_reverse_relative
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (w : Fin 2)
    (m m' : JetMultiIndex) (z : ℤ × ℤ) :
    K.value 2 ![(jetWhiteLabel w, m), (jetBlackLabel w, m')] ![0,z] =
      -K.value 2 ![(jetBlackLabel w, m'), (jetWhiteLabel w, m)] ![0,-z] := by
  let a : Fin 2 → JetLeg := ![(jetBlackLabel w, m'), (jetWhiteLabel w, m)]
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have ht := K.translate 2 a ![0,-z] z
  have hx : (fun i => (![0,-z] : Fin 2 → ℤ × ℤ) i + z) = ![z,0] := by
    funext i
    fin_cases i <;> simp
  rw [hx, jetWordMomentum_quadratic, sub_self] at ht
  simp only [renormalizedLatticeCharacter, sourceMomentumDot, Prod.fst_zero,
    Prod.snd_zero, zero_mul, zero_add, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul] at ht
  have hp := K.antisymmetric 2 a ![z,0] π
  have ha : a ∘ π = ![(jetWhiteLabel w, m), (jetBlackLabel w, m')] := by
    funext i
    fin_cases i <;> simp [a, π]
  have hy : (![z,0] : Fin 2 → ℤ × ℤ) ∘ π = ![0,z] := by
    funext i
    fin_cases i <;> simp [π]
  rw [ha, hy] at hp
  simp only [π, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
    Int.cast_neg, Int.cast_one, neg_one_mul] at hp
  rw [hp, ht]
  norm_num [a]

/-- Relative quadratic summation is exactly ordinary lattice summation,
with no discarded anchored positions. -/
theorem jetQuadratic_tsum_to_lattice (F : (Fin 2 → ℤ × ℤ) → ℂ) :
    (∑' z : RGAnchoredPositionTuple 1, F z.val) =
      ∑' z : ℤ × ℤ, F ![0,z] := by
  exact (jetQuadraticRelativeEquiv.symm.tsum_eq (fun z => F z.val)).symm

/-- The reverse ordered coefficient sum has the exterior sign and
exchanges the two input derivative labels. -/
theorem JetKernel.quadratic_reverse_tsum
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (w : Fin 2) (m m' : JetMultiIndex) :
    (∑' z : ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,m),(jetBlackLabel w,m')] ![0,z]) =
      -(∑' z : ℤ × ℤ, K.value 2 ![(jetBlackLabel w,m'),(jetWhiteLabel w,m)] ![0,z]) := by
  simp_rw [K.quadratic_reverse_relative, tsum_neg]
  exact congrArg (fun c : ℂ => -c) ((Equiv.neg (ℤ × ℤ)).tsum_eq
    (fun z : ℤ × ℤ => K.value 2 ![(jetBlackLabel w,m'),(jetWhiteLabel w,m)] ![0,z]))

/-- Reversal preserves the zero-jet spatial moment: both the exterior
sign and the displacement reverse. -/
theorem JetKernel.quadratic_reverse_moment
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (w e : Fin 2) :
    (∑' z : ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,JetMultiIndex.zero),
        (jetBlackLabel w,JetMultiIndex.zero)] ![0,z] *
          (jetMomentumCoordinate (rgIntegerDisplacement z) e : ℂ)) =
    ∑' z : ℤ × ℤ, K.value 2 (jetQuadraticWord w JetMultiIndex.zero) ![0,z] *
      (jetMomentumCoordinate (rgIntegerDisplacement z) e : ℂ) := by
  rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
  apply tsum_congr
  intro z
  rw [K.quadratic_reverse_relative]
  change -K.value 2 ![(jetBlackLabel w,JetMultiIndex.zero),
    (jetWhiteLabel w,JetMultiIndex.zero)] ![0,-(-z)] *
      (jetMomentumCoordinate (rgIntegerDisplacement (-z)) e : ℂ) = _
  simp only [neg_neg]
  fin_cases e <;> simp [jetMomentumCoordinate, rgIntegerDisplacement, jetQuadraticWord]

/-- The source slope written in the reverse ordering. Both original
input jets are retained, with exactly the signs needed by summation by parts. -/
theorem JetKernel.FiniteAt.localReadout_slope_reverse_three_terms
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (w e : Fin 2) :
    (K.localReadout s).slope w e =
      -Complex.I * (∑' z : ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,JetMultiIndex.zero),
        (jetBlackLabel w,JetMultiIndex.zero)] ![0,z] *
          (jetMomentumCoordinate (rgIntegerDisplacement z) e : ℂ)) +
      Complex.I * (∑' z : ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,JetMultiIndex.unit e),
        (jetBlackLabel w,JetMultiIndex.zero)] ![0,z]) -
      Complex.I * (∑' z : ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,JetMultiIndex.zero),
        (jetBlackLabel w,JetMultiIndex.unit e)] ![0,z]) := by
  rw [hK.localReadout_slope_eq_three_terms hκ hρ hs w e]
  rw [jetQuadratic_tsum_to_lattice (fun x =>
    K.value 2 (jetQuadraticWord w JetMultiIndex.zero) x *
      (jetMomentumCoordinate (rgIntegerDisplacement (x 1)) e : ℂ))]
  simp_rw [jetQuadratic_tsum_to_lattice]
  rw [K.quadratic_reverse_moment, K.quadratic_reverse_tsum, K.quadratic_reverse_tsum]
  simp only [jetQuadraticWord, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.quadratic_reverse_relative`

```lean
theorem JetKernel.quadratic_reverse_relative
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (w: Fin 2)
 (m m' : JetMultiIndex) (z: ℤ × ℤ):
 K.value 2 ![(jetWhiteLabel w, m), (jetBlackLabel w, m')] ![0,z] =
 -K.value 2 ![(jetBlackLabel w, m'), (jetWhiteLabel w, m)] ![0,-z]
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetQuadratic_tsum_to_lattice`

```lean
theorem jetQuadratic_tsum_to_lattice (F: (Fin 2 → ℤ × ℤ) → ℂ):
 (∑' z: RGAnchoredPositionTuple 1, F z.val) =
 ∑' z: ℤ × ℤ, F ![0,z]
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.quadratic_reverse_tsum`

```lean
theorem JetKernel.quadratic_reverse_tsum
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (w: Fin 2) (m m' : JetMultiIndex):
 (∑' z: ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,m),(jetBlackLabel w,m')] ![0,z]) =
 -(∑' z: ℤ × ℤ, K.value 2 ![(jetBlackLabel w,m'),(jetWhiteLabel w,m)] ![0,z])
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.quadratic_reverse_moment`

```lean
theorem JetKernel.quadratic_reverse_moment
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (w e: Fin 2):
 (∑' z: ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,JetMultiIndex.zero),
 (jetBlackLabel w,JetMultiIndex.zero)] ![0,z] *
 (jetMomentumCoordinate (rgIntegerDisplacement z) e: ℂ)) =
 ∑' z: ℤ × ℤ, K.value 2 (jetQuadraticWord w JetMultiIndex.zero) ![0,z] *
 (jetMomentumCoordinate (rgIntegerDisplacement z) e: ℂ)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.FiniteAt.localReadout_slope_reverse_three_terms`

```lean
theorem JetKernel.FiniteAt.localReadout_slope_reverse_three_terms
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (w e: Fin 2):
 (K.localReadout s).slope w e =
 -Complex.I * (∑' z: ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,JetMultiIndex.zero),
 (jetBlackLabel w,JetMultiIndex.zero)] ![0,z] *
 (jetMomentumCoordinate (rgIntegerDisplacement z) e: ℂ)) +
 Complex.I * (∑' z: ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,JetMultiIndex.unit e),
 (jetBlackLabel w,JetMultiIndex.zero)] ![0,z]) -
 Complex.I * (∑' z: ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,JetMultiIndex.zero),
 (jetBlackLabel w,JetMultiIndex.unit e)] ![0,z])
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
