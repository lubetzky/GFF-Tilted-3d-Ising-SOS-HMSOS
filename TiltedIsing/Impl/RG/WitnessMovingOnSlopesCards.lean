-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
public import TiltedIsing.Impl.Transfer.InteractingWitnessTailPinned
public import TiltedIsing.Impl.Transfer.WitnessMovingOneInsertionBound
import Mathlib.Tactic

/-! # The one-insertion bound on the matched moving first step over the selected slopes `F.K` -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach

noncomputable section

section
variable (F : Family) (K : Set NormalizedLiquidWeight)
  (fast : K → DressedDispersionSourceFastFamily) (cut : K → TorusFirstStepCutoff)
  (z : ℝ → F.K → (w : K) → DressedSourceParameter (fast w).s₀.val (fast w).bStar)
  (Δ : RgBulkScalarFamily (ℝ × ℝ))

/-- The one-insertion bound on the matched moving first step, over the selected slopes `F.K`: a copy of
`OneInsertionMovingBound` with the slice `F.D.slice β`, slopes `ξ : F.K`, and the
matched member `z β ξ w` selected before the torus, twist and insertion. -/
def Packet6OneInsertionMovingRgBoundPremiseOnSlopes (a c : ℝ) : Prop :=
  ∃ C > 0, ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
    ∀ _hβ : β ∈ D.betaRange, ∃ N : ℕ, ∀ (ξ : F.K)
      (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (w : K) (y : Fin 3 → ℂ), IsUnitTwist y →
      let f := fast w
      let u := z β ξ w
      ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ)
        (Q : WitnessMovingRetainedAlgebra T y f u),
        HasBalancedMovingInsertionRepresentative (cut w) y f u a c x Q q →
        ‖witnessMovingUnnormalizedInsertion D β ξ.val T hT (cut w).cutoff.weights y f u Q‖ ≤
          C * q * rgDeletedDeterminantNormalization T
            (rgDressedFourierDispersion (sourceFastSetup f u)) (Δ β ξ.val w.val.toLiquidHoneycombWeights)

/-- The wrapper: the statement for every positive spatial exponent `a`. -/
def Packet6OneInsertionMovingRgPremiseOnSlopes (c : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → Packet6OneInsertionMovingRgBoundPremiseOnSlopes F K fast cut z Δ a c
end

end

end TiltedIsing.Impl.RG.Weak51

