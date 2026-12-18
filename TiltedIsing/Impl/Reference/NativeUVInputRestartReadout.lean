-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import Mathlib.Tactic

/-! # The signed retained-mode readout of the finite native UV logarithm -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem width_transfer_cast
    (w T L : ℝ) (hw : 0 < w) (hT : 0 < T) [Fact (0 < w*T)] [Fact (0 < L)]
    (h : w*T = L) :
    gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian w hw) L =
      referenceUV_potentialFourier L (fun z => referencePlanar_widthTorusPotential T w hT hw
        (cast (congrArg ReferenceUVSquareTorus h.symm) z)) := by
  subst L
  funext p
  exact gmt20NativeUVWidthGaussian_transfer_eq_torus nativeUVParameters w T hw hT p

/-- The pairing in the native endpoint statement evaluates the actual
finite connected log at the unit-symbol parameters. In these parameters
the discriminant is one, so the order-`r+1` factor is exactly `u^(r+1)`. -/
theorem nativeUVInput_stepLog_eq_restartPairing
    (w : ℝ) (hw : 0 < w) (u : ℂ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hs : 1 ≤ L)
    (M r : ℕ) (S : Finset (Fin (4 * irDim 2 L))) (hS : 2 ≤ S.card) :
    let P := nativeUVParameters
    let v := gmt20NativeUVWidthGaussian w hw
    let C := gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L M
    let X := substitute (gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v u L M)
    (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius M) 2 L
      (stepLogCoefficient C X (r+1))) =
    u^(r+1) * nativeUVRestartPairing L S (fun α =>
      nativeUVCoefficient L hL w hw 0 M (r+1) Fin.elim0 α (.inl ⟨0, by omega⟩)) := by
  classical
  intro P v C X
  let T := L/w
  have hT : 0 < T := div_pos hL hw
  letI periodScaled : Fact (0 < w*T) := ⟨mul_pos hw hT⟩
  have hf : gmt20NativeUVTransfer v L = referenceUV_potentialFourier L (nativeUVTorusPotential L w hL hw) :=
    width_transfer_cast w T L hw hT (mul_div_cancel₀ _ hw.ne')
  obtain ⟨_, _, _, _, _, _, hPot⟩ := nativeUVTorusPotential_uniformBounds w 0 hw le_rfl
  have hv := hPot L hL hs
  let j : Fin S.card ⊕ Fin 0 := .inl ⟨0, by omega⟩
  have H := gmt20NativeUVStepLog_coord_eq_retainedPairing 1 0 0 1 1
    (by norm_num) zero_lt_one v u L hL _ hv.continuous hv.even hf M r S j
  have hd : P.discriminant = 1 := by
    norm_num [P, nativeUVParameters, gmt20ProjectParameters, GMT20Parameters.discriminant]
  let lhs := (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius M) 2 L
    (stepLogCoefficient C X (r+1)))
  change lhs = (u / (P.discriminant : ℂ))^(r+1) * _ at H
  change lhs = _
  rw [hd, Complex.ofReal_one, div_one] at H
  rw [H]
  congr 1
  unfold nativeUVRestartPairing
  refine Finset.sum_congr rfl fun α _ => ?_
  let F (y : (Fin S.card ⊕ Fin 0) → ℝ × ℝ) :=
    (basis _).coord S (ExteriorAlgebra.ιMulti ℂ S.card (fun i =>
      gmt20NativeUVRetainedPositionProbe P L (α i) (y (.inl i))))
  let W := nativeUVCoefficient L hL w hw 0 M (r+1) Fin.elim0 α j
  haveI couplingCount : Nonempty (Fin ((r+1)+0)) := ⟨⟨0, by omega⟩⟩
  letI measureFinite : IsFiniteMeasure W.variation :=
    referenceUV_torusCoefficient_finiteVariation (r := r+1) L hL _ Fin.elim0 α M 0 M j
  obtain ⟨hm, K, hK⟩ := gmt20NativeUVRetainedPositionProbe_test_measurable_bounded P L hL S α
  rw [referenceUV_torusRestoredCoefficient_eq_restoreCoefficient (r := r+1) L hL _ hv.continuous Fin.elim0 α M 0 M j]
  exact referenceUV_restoreCoefficient_complexPair L W F hm K hK

end TiltedIsing.Impl.Reference
