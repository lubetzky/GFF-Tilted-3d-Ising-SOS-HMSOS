-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVMomentPlanePairing
public import TiltedIsing.Impl.RG.ReferenceTerminalTailRepaired
import all TiltedIsing.Impl.RG.GaussianUVModeConservation
import TiltedIsing.Impl.RG.UVWardLabelCalibration

/-! # Chirality splitting of the derivative-first UV scalar -/

public section

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

open TiltedIsing.Impl.Reference
open Filter
open scoped FourierTransform Topology

private theorem sourceUV_add (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (f g : ℤˣ → Momentum → ℂ) :
    sourceUV D L N (f + g) = sourceUV D L N f + sourceUV D L N g := by
  simp only [sourceUV, gmt20NativeProfileInsertion, Pi.add_apply, add_smul,
    Finset.sum_add_distrib, smul_add, map_add]

private theorem bareProfile_split (D : AdaptedInfraredCutoffData) (g : ℝ)
    (J : Fin 2 → Bool → Profile) (i : Fin 2) :
    packet9BareProfileFourier J (packet9InitialDensity D g) i =
      packet9BareProfileFourier (labels false false (J 0 false) (J 1 false))
        (packet9InitialDensity D g) i +
      packet9BareProfileFourier (labels true true (J 0 true) (J 1 true))
        (packet9InitialDensity D g) i := by
  have hZero (q : ReferenceSamplingPlane) : 𝓕 (0 : ReferenceSamplingPlane → ℂ) q = 0 := by
    simp [Real.fourier_eq]
  funext w k
  fin_cases i <;> rcases Int.units_eq_one_or w with hw | hw <;>
    simp [packet9BareProfileFourier, packet8CoupledProfiles, Pi.single_apply, hw, hZero]

/-- The finite mixed derivative for two arbitrary complex chirality profiles
is the signed sum over the four ordered chirality pairs. -/
theorem derivativeFirstFinite_eq_chiralitySum (D : AdaptedInfraredCutoffData)
    (g : ℝ) (J : Fin 2 → Bool → Profile) (L : ℝ) (N : ℤ) :
    packet9UVScalarDFAt D g J L N =
      ∑ a : Bool, ∑ b : Bool,
        packet9UVScalarDFAt D g (labels a b (J 0 a) (J 1 b)) L N := by
  change finite D g J L N = ∑ a : Bool, ∑ b : Bool,
    finite D g (labels a b (J 0 a) (J 1 b)) L N
  simp only [Fintype.sum_bool, finite, mixedUV]
  rw [bareProfile_split D g J 0, bareProfile_split D g J 1,
    sourceUV_add, sourceUV_add]
  simp only [map_add, LinearMap.add_apply]
  have hLeft (a b : Bool) :
      packet9BareProfileFourier (labels a b (J 0 a) (J 1 b)) (packet9InitialDensity D g) 0 =
      packet9BareProfileFourier (labels a a (J 0 a) (J 1 a)) (packet9InitialDensity D g) 0 := rfl
  have hRight (a b : Bool) :
      packet9BareProfileFourier (labels a b (J 0 a) (J 1 b)) (packet9InitialDensity D g) 1 =
      packet9BareProfileFourier (labels b b (J 0 b) (J 1 b)) (packet9InitialDensity D g) 1 := rfl
  rw [hLeft true false, hRight true false, hLeft false true, hRight false true]
  ac_rfl

/-- The signed period limit for a complete profile list follows from the
four labelled period limits whenever the inner cutoff limits exist eventually. -/
theorem derivativeFirstPeriod_of_chiralityLimits (D : AdaptedInfraredCutoffData)
    (g : ℝ) (J : Fin 2 → Bool → Profile) (v : Bool → Bool → ℂ)
    (hCut : ∀ᶠ L : ℝ in atTop,
      Tendsto (packet9UVScalarDFAt D g J L) atTop (𝓝 (packet9UVScalarDFLim D g J L)))
    (hLabelCut : ∀ a b, ∀ᶠ L : ℝ in atTop,
      Tendsto (packet9UVScalarDFAt D g (labels a b (J 0 a) (J 1 b)) L) atTop
        (𝓝 (packet9UVScalarDFLim D g (labels a b (J 0 a) (J 1 b)) L)))
    (hPeriod : ∀ a b,
      Tendsto (packet9UVScalarDFLim D g (labels a b (J 0 a) (J 1 b))) atTop (𝓝 (v a b))) :
    Tendsto (packet9UVScalarDFLim D g J) atTop (𝓝 (∑ a : Bool, ∑ b : Bool, v a b)) := by
  have hLabelCut' := Filter.eventually_all.mpr fun a =>
    Filter.eventually_all.mpr (hLabelCut a)
  have hSum := tendsto_finsetSum Finset.univ fun a _ =>
    tendsto_finsetSum Finset.univ fun b _ => hPeriod a b
  refine hSum.congr' ?_
  filter_upwards [hCut, hLabelCut'] with L hFull hLabel
  have hInner := tendsto_finsetSum Finset.univ fun a _ =>
    tendsto_finsetSum Finset.univ fun b _ => hLabel a b
  exact tendsto_nhds_unique
    (hInner.congr' (Eventually.of_forall fun N => (derivativeFirstFinite_eq_chiralitySum D g J L N).symm))
    hFull

end TiltedIsing.Impl.RG.Weak51.UVPairDraft
