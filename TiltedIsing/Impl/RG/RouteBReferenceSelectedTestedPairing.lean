-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceWardPairTransport

/-! # The ordered two-source tested pairing on the selected receiver -/

public section

open MeasureTheory
open scoped SchwartzMap
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The pairing needed on the receiver carrying the signed
two-source scalar occurrence sum. At the leaf the multiplier is one
before restoration of the common source scale. -/
@[expose] def RouteBSelectedTestedPairing (D : AdaptedInfraredCutoffData)
    (r : ℝ) (v : ℂ) {K : KernelChart} (Q : Item5PrescribedExpansion K) (U : State) : Prop :=
  ∀ (j : ℕ) (i t : Fin 3) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
    Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
    2 * ∫ᵛ y, (∫ z, J₁ (z + y) * J₂ z)
      ∂[ContinuousLinearMap.mul ℝ ℂ; p180PairPush D (U j 0 2 Fin.elim0 ![i,t])] =
      packet8PlanePairing ψ (p180Item5Plane v Q j i t)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
