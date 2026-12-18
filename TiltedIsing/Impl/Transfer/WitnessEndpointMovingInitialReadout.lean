-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingInsertionLastMode
public import TiltedIsing.Impl.Transfer.WitnessEndpointShellParity
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses

/-! # Initial parity and scalar of the normalized moving insertion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge

/-- An actual retained insertion with the localized spatial representative
of Lemma 5.47 [`lem:one-insertion-rg`] is even, and its initial scalar is bounded by the
same anchored budget. The Fourier map preserves the scalar exactly; the
chosen insertion support and the torus size do not enter the constant. -/
theorem witnessMovingEndpoint_initialReadout_of_balancedRepresentative
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    {a c q : ℝ} (hc : 0 ≤ c) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (Q : WitnessMovingRetainedAlgebra T y F z)
    (hQ : HasBalancedMovingInsertionRepresentative cut y F z a c x Q q) :
    GrassmannEven Q ∧ ‖grassmannScalarPart _ Q‖ ≤ q := by
  obtain ⟨d, out, K, hread, hbal, hnorm⟩ := hQ
  rw [← hread]
  constructor
  · have hEven := witnessEndpoint_even_of_colourBalanced out K hbal
    rw [grassmannEven_iff_parityMap] at hEven ⊢
    rw [parityMap_exteriorMap, hEven]
  · rw [grassmannScalarPart_exteriorMap]
    refine le_trans ?_ hnorm
    unfold singleInsertionNorm
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

end TiltedIsing.Impl.Transfer
