-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedCumulantReadout
public import TiltedIsing.Impl.RG.ReferencePlanarWidthTorusFourier

/-! # Connected readout for the periodized width Gaussian

The multiplier is indexed by the unscaled side `T`; the carrier has side
`w * T`. This keeps the width dependence visible in the interaction.
-/

public section
open MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters
open scoped FirstSourceGaussianBanach

/-- The spatial connected readout for the actual periodized width Gaussian.
The interaction uses its computed Fourier multiplier `gaussianWeight T`. -/
theorem referencePlanar_width_singletonConnected_spatialReadout
    (r : ℕ) (T w : ℝ) (hT : 0 < T) (hw : 0 < w)
    [Fact (0 < T)] [Fact (0 < w * T)] (hside : 1 ≤ T)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (u : Finset (Fin (2 * Fintype.card
      (ReferenceDensityTorusFieldMode (w*T) (mul_pos hw hT) M))))
    (j : Fin u.card ⊕ Fin 0) :
    let L := w*T
    let hL := mul_pos hw hT
    let d := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let Q := fun (a : Bool × Bool) x => referenceUV_positionFieldVector L hL M a.1 a.2 x
    let F := fun β => referenceUV_exteriorCoefficientTest u β Q (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
    let C := -referenceUV_bandCovariance L hL h (h + (n : ℤ)) M
    (↑(r+1) : ℂ) * (∑ β, ∫ᵛ x, F β x ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_torusRestoredCoefficient (r := r+1) L hL
        (referencePlanar_widthTorusPotential T w hT hw) (Fin.elim0 : Fin 0 → Bool) β M h n j]) =
      (↑(r+1) : ℂ) * (monomialBasis d).coord u
        (diracSuccessiveConnectedCoefficient [C]
          (referenceDensityTorusInteraction L hL M 1 (gaussianWeight T)) (r+1)) := by
  obtain ⟨a, b, c, _, _, _, hv⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  have H := referencePlanar_singletonConnected_spatialReadout r (w*T) (mul_pos hw hT)
    M h n (referencePlanar_widthTorusPotential T w hT hw)
    (hv T hT hside).continuous (hv T hT hside).even u j
  dsimp only at H ⊢
  have hf : referenceUV_potentialFourier (w*T)
      (referencePlanar_widthTorusPotential T w hT hw) = gaussianWeight T := by
    funext p
    exact referencePlanar_widthTorusPotential_fourier T w hT hw p
  rw [hf] at H
  exact H

end TiltedIsing.Impl.RG
