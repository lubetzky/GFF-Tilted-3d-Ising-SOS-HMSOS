-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3CompactStatement
import TiltedIsing.Impl.Reference.NativeUVInputC3BareVertex
import TiltedIsing.Impl.RG.ReferenceUVTorusBareSourceEndpoint

/-! # Common free one-source coefficient at both transported cutoffs -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The bare quadratic density is shared by both upper cutoffs.
This is the zero initial value of the signed marked-source
cutoff recurrence, including the coincident positions. -/
theorem nativeUVC3TopCoefficient_freeOneSource_eq
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ)
    (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) (j : Fin 2 ⊕ Fin 1) :
    nativeUVC3TopCoefficient L width hL hw top h M 0 χ α j =
      nativeUVC3TopCoefficient L width hL hw top' h M' 0 χ α j := by
  rw [nativeUVC3TopCoefficient_singleVertex_eq_empty (r := 0) (q := 1) rfl L width hL hw top h M,
    nativeUVC3TopCoefficient_singleVertex_eq_empty (r := 0) (q := 1) rfl L width hL hw top' h M',
    nativeUVC3TopCoefficient_unit_emptyBand, nativeUVC3TopCoefficient_unit_emptyBand]
  exact referenceUV_torusCoefficient_bareSource_geometryIndependent L L hL hL _ _ χ α M M' M M' 0 0 j

end TiltedIsing.Impl.Reference
