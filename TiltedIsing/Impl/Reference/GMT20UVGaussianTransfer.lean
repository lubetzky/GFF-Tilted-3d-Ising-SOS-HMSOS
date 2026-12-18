-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVVertexComparison
public import TiltedIsing.Impl.RG.ReferencePlanarWidthConnectedReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
public import TiltedIsing.Impl.RG.ReferenceLatticeWardWidthParameters
import TiltedIsing.Impl.RG.ReferencePlanarAdaptedConnectedCoupling
import TiltedIsing.Impl.RG.SharpTwoEdgeWardCarrierQuartic
import TiltedIsing.Impl.RG.SharpTwoEdgeWardReferenceBridge
import Mathlib.Tactic

/-!
# The same width Gaussian in the native and pinned torus vertices

The spatial dilation and its density Jacobian are the existing ones.
At period `L = w*T` the potential has the multiplier of the unit Gaussian
at period `T`. This identifies the sampled native potential used in the
finite vertex comparison with the periodized potential in the tree readout.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann MeasureTheory
open scoped ContDiff FirstSourceGaussianBanach

/-- The native potential at spatial width `w`, including its Jacobian. -/
noncomputable def gmt20NativeUVWidthGaussian (w : ℝ) (hw : 0 < w) : GMT20NativePotential where
  toFun := referenceLatticeWardDilatedGaussian w
  smooth := contDiff_const.mul (gmt20GaussianPotential_contDiff.comp
    (show ContDiff ℝ ∞ (fun x : ℝ × ℝ => w⁻¹ • x) from contDiff_id.const_smul w⁻¹))
  radial := referenceLatticeWardDilatedGaussian_radial w hw
  decay := referenceLatticeWardDilatedGaussian_decay w hw
  integral_eq_one := referenceLatticeWardDilatedGaussian_integral w hw

/-- The native Gaussian transfer and the actual width-scaled torus
potential give the same Fourier coefficient at every periodic label. -/
theorem gmt20NativeUVWidthGaussian_transfer_eq_torus (P : GMT20Parameters)
    (w T : ℝ) (hw : 0 < w) (hT : 0 < T) [Fact (0 < w*T)] (p : ℤ × ℤ) :
    gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian w hw) (w*T) p =
      referenceUV_potentialFourier (w*T) (referencePlanar_widthTorusPotential T w hT hw) p := by
  rw [referencePlanar_widthTorusPotential_fourier T w hT hw, gaussianWeight_eq_exp]
  let q : ℝ × ℝ := (2 * Real.pi / (w*T)) • ((p.1 : ℝ), (p.2 : ℝ))
  have hnative : gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian w hw) (w*T) p =
      (referenceLatticeWardWithGaussianWidth (P.toWard 0) w hw).adaptedPotentialFourier q := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact mul_comm (referenceLatticeWardDilatedGaussian w x : ℂ)
      (Complex.exp (-Complex.I * (dot q x : ℂ)))
  rw [hnative, referenceLatticeWardWithGaussianWidth_hasWidth (P.toWard 0) w hw q]
  congr 2
  simp only [referenceLatticeWardGaussianWidthWeight, q, Prod.fst_zero, Prod.snd_zero,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, zero_mul, add_zero, neg_zero, zero_sub]
  field_simp [hw.ne', hT.ne'] <;> ring

/-- With the actual transported Gaussian, the canonical band coefficient
on the right of the native finite comparison is a restored pairing of the
pinned tree measures at the same cutoff. -/
theorem gmt20NativeUVWidthGaussian_band_coord_eq_pinned (P : GMT20Parameters)
    (w T : ℝ) (hw : 0 < w) (hT : 0 < T) [Fact (0 < T)] [Fact (0 < w*T)]
    (hside : 1 ≤ T) (g : ℂ) (N r : ℕ)
    (u : Finset (Fin (2 * Fintype.card (ReferenceDensityTorusFieldMode (w*T)
      (mul_pos hw hT) N)))) (j : Fin u.card ⊕ Fin 0) :
    let L := w*T
    let hL := mul_pos hw hT
    let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
    let Q := fun (a : Bool × Bool) x => referenceUV_positionFieldVector L hL N a.1 a.2 x
    let F := fun β => referenceUV_exteriorCoefficientTest u β Q (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
    let v := referencePlanar_widthTorusPotential T w hT hw
    let z := g / (P.discriminant : ℂ)
    (monomialBasis d).coord u
      (diracSuccessiveConnectedCoefficient [-referenceUV_bandCovariance L hL 0 N N]
        (referenceDensityTorusInteraction L hL N z
          (gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian w hw) L)) (r+1)) =
      z ^ (r+1) * (∑ β, ∫ᵛ x, F β x ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_restoreCoefficient L (referenceUV_torusCoefficient (r := r+1) L hL v
          (Fin.elim0 : Fin 0 → Bool) β N 0 N j)]) := by
  intro L hL d Q F v z
  have hv : gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian w hw) L = gaussianWeight T := by
    funext p
    rw [gmt20NativeUVWidthGaussian_transfer_eq_torus P w T hw hT,
      referencePlanar_widthTorusPotential_fourier T w hT hw]
  have hz : referenceDensityTorusInteraction L hL N z (gaussianWeight T) =
      z • referenceDensityTorusInteraction L hL N 1 (gaussianWeight T) := by
    unfold referenceDensityTorusInteraction
    simp only [Finset.smul_sum, smul_smul, one_mul, mul_assoc]
  rw [hv, hz, referencePlanar_successiveConnected_smul, map_smul, smul_eq_mul]
  obtain ⟨_, _, _, _, _, _, hvo⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  have hp := referencePlanar_width_singletonConnected_spatialReadout r T w hT hw hside N 0 N u j
  dsimp only at hp
  simp only [zero_add] at hp
  simp_rw [referenceUV_torusRestoredCoefficient_eq_restoreCoefficient _ _ _
    (hvo T hT hside).continuous] at hp
  congr 1
  exact (mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero r) hp).symm

end TiltedIsing.Impl.Reference

