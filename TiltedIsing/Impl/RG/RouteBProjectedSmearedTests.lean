-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedPreparedRecursion
public import TiltedIsing.Impl.RG.JetKernelLowForm

/-! # Two-anchor tests for the projected Route B recursion -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- An absolutely summable source profile with Fourier support in the
specified reciprocal-periodic band. -/
@[expose] noncomputable def RouteBBandProfile (r : ℝ) (A : ℤ × ℤ → ℂ) : Prop :=
  Summable (fun z => ‖A z‖) ∧ ∀ θ : ℝ × ℝ,
    (∀ G, InfraredReciprocalMomentum G → r < ‖θ - G‖) →
    ∑' z, A z * renormalizedLatticeCharacter θ (selectedPatchFourierCoord z) = 0

/-- Smear the anchor of a singleton source word. -/
@[expose] noncomputable def routeBSmear₁ (A : ℤ × ℤ → ℂ) (c : Fin 3)
    (U : Packet3.SourceWord → SourceRGRawKernel) : SourceRGRawKernel :=
  fun n a x => ∑' z, A z * U [(z, c)] n a x

/-- Smear both anchors of an ordered pair of source words. -/
@[expose] noncomputable def routeBSmear₂ (A B : ℤ × ℤ → ℂ) (c : Fin 2 → Fin 3)
    (U : Packet3.SourceWord → SourceRGRawKernel) : SourceRGRawKernel :=
  fun n a x => ∑' z : (ℤ × ℤ) × (ℤ × ℤ),
    A z.1 * B z.2 * U [(z.1, c 0), (z.2, c 1)] n a x

/-- Equality on low-field tests whose spectral measures lie in `S`. -/
@[expose] def RouteBTestedEq (R : ℝ) (S : Set ℂ) (n : ℕ)
    (K L : SourceRGRawKernel) : Prop :=
  ∀ (φ : JetLowFamily R n),
    (∀ i b, ∀ᵐ q ∂(φ i b).spectralMeasure, q ∈ S) →
    (∀ a, Summable (fun x => K n a x * ∏ i, φ.jetValue i (a i) (x i))) ∧
    (∀ a, Summable (fun x => L n a x * ∏ i, φ.jetValue i (a i) (x i))) ∧
    (∑ a, ∑' x, K n a x * ∏ i, φ.jetValue i (a i) (x i)) =
      ∑ a, ∑' x, L n a x * ∏ i, φ.jetValue i (a i) (x i)

end TiltedIsing.Impl.RG
