-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePhasePairing
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRepresentativeStep
import Mathlib.Tactic

/-! # Fermi phase symmetry for the centered tests -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- The phase of a marked change of origin can be placed on the
test densities. It multiplies both the outgoing product and the
subtracted product at zero and leaves the adapted regions intact. -/
theorem HmsosSampledSourceCenteredPairingAt.fermiPhase
    {D : AdaptedInfraredCutoffData} {j : ℕ} {U W : SourceRGRawKernel}
    (h : HmsosSampledSourceCenteredPairingAt D j U W) (p : Fin 2 → ℝ × ℝ) (u : ℤ × ℤ) :
    HmsosSampledSourceCenteredPairingAt D j (sourceRGRawFermiPhase p u U) (sourceRGRawFermiPhase p u W) := by
  intro k R φ hR hφ
  let c (a : Fin 4) := renormalizedLatticeCharacter
    (infraredSignedMomentum a (p (infraredLabelFlavor a))) u
  let ψ : JetLowFamily R (2 * k + 2) := fun i a => (φ i a).scaleDensity (c a)
  have he (i : Fin (2 * k + 2)) (a : JetLeg) (x : ℤ × ℤ) :
      ψ.jetValue i a x = c a.1 * φ.jetValue i a x := by
    unfold ψ JetLowFamily.jetValue JetLowFunction.jet
    rw [JetLowFunction.scaleDensity_iteratedDirectional, JetLowFunction.scaleDensity_value]
  have htest (K : SourceRGRawKernel) (α : Fin (2 * k + 2) → JetLeg) (x : Fin (2 * k + 2) → ℤ × ℤ) :
      sourceRGRawFermiPhase p u K (2 * k + 2) α x * sourceRGRawOutgoingLowTest φ α x =
        K (2 * k + 2) α x * sourceRGRawOutgoingLowTest ψ α x := by
    simp only [sourceRGRawOutgoingLowTest, sourceRGRawFermiPhase, jetWordMomentum,
      renormalizedLatticeCharacter_sum, he, Finset.prod_mul_distrib, c, mul_assoc]
    split <;> ring
  simp_rw [htest]
  exact h k ψ hR hφ

end TiltedIsing.Impl.RG
