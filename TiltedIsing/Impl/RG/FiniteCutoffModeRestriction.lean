-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SignedReferenceShells
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge
import Mathlib.Tactic

/-! # Finite-period adapter: scalar channel of mode restriction

The UV integration is followed by `gmt20NativeRestrictModes`. This module records that this
projection does not change the scalar partition coefficient, both for the zero-source and marked
UV weights (§5.7.1 [`sec:sharp-source-flow`]). The equality is only the vacuum-channel adapter; it does not
identify the surviving-mode polynomial with the finite-period shell recursion.
-/

@[expose] public section

open Filter

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock

private theorem packet9_exteriorAugmentation_map {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : M →ₗ[ℂ] N) (X : ExteriorAlgebra ℂ M) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.map f X) =
      ExteriorAlgebra.algebraMapInv X := by
  have h : (ExteriorAlgebra.algebraMapInv : ExteriorAlgebra ℂ N →ₐ[ℂ] ℂ).comp
      (ExteriorAlgebra.map f) = ExteriorAlgebra.algebraMapInv := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro x
    simp [ExteriorAlgebra.algebraMapInv]
  exact AlgHom.congr_fun h X

/-- Every exterior-algebra map preserves the scalar coefficient. In particular, the native mode
restriction cannot change the vacuum coefficient of a finite UV weight. -/
theorem gmt20NativeRestrictModes_scalarPart (b c L : ℝ)
    (X : Alg (irDim b L)) :
    scalarPart (gmt20NativeRestrictModes b c L X) = scalarPart X := by
  rw [TwoBlock.scalarPart_apply, TwoBlock.scalarPart_apply]
  unfold gmt20NativeRestrictModes
  exact packet9_exteriorAugmentation_map _ X

/-- The zero-source UV weight and its pre-restriction Wick integral have the same scalar part.
This is the vacuum component of the mode-restriction adapter. -/
theorem gmt20NativeUVWeight_scalarPart_eq_partialWick
    (P : GMT20Parameters) (χUV : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (u : ℂ) (L : ℝ) (N : ℤ) :
    scalarPart (gmt20NativeUVWeight P χUV c v u L N) =
      scalarPart (partialWick (gmt20NativeUVCovariance P χUV c L N)
        (expTrunc (substitute (gmt20NativeUVVertex P χUV v u L N)))) := by
  unfold gmt20NativeUVWeight
  exact gmt20NativeRestrictModes_scalarPart _ _ _ _

/-- The marked UV weight has the same scalar partition coefficient before and after the
scale-zero mode restriction, for every finite source vector. -/
theorem gmt20SignedUVWeight_scalarPart_eq_partialWick
    (P : GMT20Parameters) (χUV : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (u : ℂ) {m : ℕ}
    (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ) (L : ℝ) (N : ℤ) (t : Fin m → ℂ) :
    scalarPart (gmt20SignedUVWeight P χUV c v u Jhat L N t) =
      scalarPart (partialWick (gmt20NativeUVCovariance P χUV c L N)
        (expTrunc (substitute (gmt20NativeUVVertex P χUV v u L N +
          gmt20SignedUVSourceTerm P χUV L N Jhat t)))) := by
  unfold gmt20SignedUVWeight
  exact gmt20NativeRestrictModes_scalarPart _ _ _ _

/-- The signed UV scalar can be computed from the pre-restriction Wick integral: mode restriction
does not affect either scalar partition value in its normalized logarithm. -/
theorem gmt20SignedUVScalar_eq_preRestriction
    (P : GMT20Parameters) (χUV : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (u : ℂ) {m : ℕ}
    (Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ) (L : ℝ) (t : Fin m → ℂ) :
    gmt20SignedUVScalar P χUV c v u Jhat L t =
      limUnder atTop fun N : ℤ =>
        Complex.log
          (scalarPart (partialWick (gmt20NativeUVCovariance P χUV c L N)
            (expTrunc (substitute (gmt20NativeUVVertex P χUV v u L N +
              gmt20SignedUVSourceTerm P χUV L N Jhat t)))) /
          scalarPart (partialWick (gmt20NativeUVCovariance P χUV c L N)
            (expTrunc (substitute (gmt20NativeUVVertex P χUV v u L N +
              gmt20SignedUVSourceTerm P χUV L N Jhat 0))))) := by
  unfold gmt20SignedUVScalar
  congr 1
  funext N
  rw [gmt20SignedUVWeight_scalarPart_eq_partialWick,
    gmt20SignedUVWeight_scalarPart_eq_partialWick]

end TiltedIsing.Impl.Reference
