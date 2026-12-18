-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SourceTransportComparisonR
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRoutedSpectrum
import TiltedIsing.Impl.RG.AllOrderReferenceAdaptedSupport

/-! # Incoming angular momenta on the support of the tested profile -/

public section

open scoped FourierTransform SchwartzMap
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- A nonzero inverse Fourier profile in the neutral integral supplies
the closed source-momentum bound used in the all-order incoming readout. -/
theorem packet9RouteB_profileAngularMomentum_le
    {m : ℕ} {ε R : ℝ} {S : ℕ × ℕ → ℝ} {a : Fin m → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+)
    (c : Fin 3 → Bool → ℂ) (i : Fin m) (p : ReferenceSamplingPlane)
    (hp : (𝓕⁻ (packet9TransportedSourceR c (a i) k true) :
      𝓢(ReferenceSamplingPlane, ℂ)) p ≠ 0) :
    ‖referenceWickAngularMomentum p‖ ≤ R / ((k : ℕ) : ℝ) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    packet9TransportedSourceR_fourier_eq, Function.comp_apply] at hp
  have hs := packet9_transportedSource_fourier_tsupport_subset c (a i) k true
    (fun r => ha.2.2.2.1 i k r) (subset_closure hp)
  have hk : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  have hUpper : 2 * Real.pi * ((k : ℕ) : ℝ) * ‖p‖ ≤ R := by
    simpa only [packet8ModeMomentum.norm_map, norm_neg] using hs.2
  apply (momentumProductNorm_le _).trans
  rw [referenceWickAngularMomentum, referencePairCoordinates_norm, norm_smul,
    Real.norm_of_nonneg (by positivity), norm_neg, le_div_iff₀ hk]
  convert hUpper using 1 <;> ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
