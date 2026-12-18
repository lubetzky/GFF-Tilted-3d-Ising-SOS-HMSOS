-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopPinnedReadout
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopContractionAmbient
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds

/-! # The compact-width pinned shell identity on transported C.3 cutoffs -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Every nonempty retained word of the transported C.3 lower band
is the signed spatial contraction of the occupied upper blocks,
pinned at its actual output slot (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). The single
common carrier for the integrated lines is `M+1`. -/
theorem nativeUVC3TopCoefficient_eq_pinnedShellContraction
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (w : ℝ) (hw : 0 < w)
    (hside : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M k : ℕ) (hk : 1 ≤ k) (hkM : k ≤ M)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d)))
    (j : Fin u.card ⊕ Fin q) (α : Fin u.card → Bool × Bool) :
    nativeUVC3TopCoefficient L w hL hw top (k-1) M r χ α j =
      ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
        (nativeUVC3TopConnectedShellContraction (r := r) L hL top M (M+1) (k-1 : ℕ) k
          (nativeUVTorusPotential L w hL hw) χ u α) := by
  obtain ⟨_, _, _, _, _, _, H⟩ := nativeUVTorusPotential_uniformBounds w 0 hw le_rfl
  have hv := (H L hL hside).continuous
  have hh : ((k-1 : ℕ) : ℤ) ≤ ((M+1 : ℕ) : ℤ) := by exact_mod_cast (show k-1 ≤ M+1 by omega)
  have hk' : (k : ℤ) ≤ ((M+1 : ℕ) : ℤ) := by exact_mod_cast hkM.trans (Nat.le_succ M)
  rw [← nativeUVC3TopFullCoefficient_eq_shellContraction L hL top M (k-1 : ℕ) k hh hk' _ hv χ u j α,
    nativeUVC3TopFullCoefficient_wrapped_eq_pinned L hL _ hv χ α,
    smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')), one_smul]
  rfl

end TiltedIsing.Impl.Reference
