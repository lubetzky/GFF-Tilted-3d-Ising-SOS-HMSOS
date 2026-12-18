-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopPinnedReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import TiltedIsing.Impl.RG.ReferenceUVTorusProductReanchor
import TiltedIsing.Impl.RG.ReferenceUVTorusWrappedMeasure
import Mathlib.Tactic

/-! # Invariance of the transported cutoff mass under changing the pin -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The same even coefficient on the transported C.3 band can be
pinned at either slot. The signed wrapping keeps its coincidence mass. -/
theorem nativeUVC3TopCoefficient_wrapReanchor
    {r f q : ℕ} [Nonempty (Fin (r+q))]
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (h M : ℕ)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hf : Even f) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j k : Fin f ⊕ Fin q) :
    nativeUVC3TopCoefficient L width hL hw top h M r χ α k =
      referenceUV_wrappedCoefficientReanchor L k
        (nativeUVC3TopCoefficient L width hL hw top h M r χ α j) := by
  let v := nativeUVTorusPotential L width hL hw
  let W := nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j
  let K a := nativeUVC3TopCoefficient L width hL hw top h M r χ α a
  let c : ℂ := (L : ℂ)^2
  have hj : referenceUV_wrappedCoefficientReanchor L j W = c • K j :=
    nativeUVC3TopFullCoefficient_wrapped_eq_pinned L hL v hv χ α top h M j j
  have hk : referenceUV_wrappedCoefficientReanchor L k W = c • K k :=
    nativeUVC3TopFullCoefficient_wrapped_eq_pinned L hL v hv χ α top h M j k
  have he := referenceUV_wrappedCoefficientReanchor_comp_of_even L hf j k W
  rw [hj, referenceUV_wrappedCoefficientReanchor_smul, hk] at he
  have hc : c ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')
  have H := congrArg (c⁻¹ • ·) he.symm
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using H

/-- The weighted difference is measured after signed subtraction.
Changing its common anchor leaves the weighted variation unchanged. -/
theorem nativeUVC3TopCoefficient_difference_steinerMass_reanchor
    {r f q : ℕ} [Nonempty (Fin (r+q))]
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (κ : ℝ) (hf : Even f) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (a b : Fin f ⊕ Fin q) :
    let K j := nativeUVC3TopCoefficient L width hL hw top h M r χ α j -
      nativeUVC3TopCoefficient L width hL hw top' h M' r χ α j
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(K a).variation) =
      ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(K b).variation := by
  intro K
  letI anchorNonempty : Nonempty (Fin f ⊕ Fin q) := ⟨a⟩
  let w := referenceUV_torusSteinerWeight (I := Fin f ⊕ Fin q) L κ
  have hle (j k : Fin f ⊕ Fin q) : (∫⁻ x, w x ∂(K k).variation) ≤ ∫⁻ x, w x ∂(K j).variation := by
    have he : K k = referenceUV_wrappedCoefficientReanchor L k (K j) := by
      unfold K
      rw [map_sub, ← nativeUVC3TopCoefficient_wrapReanchor L width hL hw top h M hv hf χ α j k,
        ← nativeUVC3TopCoefficient_wrapReanchor L width hL hw top' h M' hv hf χ α j k]
    rw [he]
    refine (lintegral_mono' (referenceUV_wrappedCoefficientReanchor_variation_le L k (K j)) le_rfl).trans_eq ?_
    rw [lintegral_map (referenceUV_torusSteinerWeight_measurable L κ) (referenceUV_wrapReanchor_measurable L k)]
    exact lintegral_congr (referenceUV_torusSteinerWeight_wrap L κ k)
  exact le_antisymm (hle b a) (hle a b)

end TiltedIsing.Impl.Reference
