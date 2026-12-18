-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderRun
public import TiltedIsing.Impl.RG.RouteBReferenceReceiverScalar
import TiltedIsing.Impl.RG.RouteBReferencePreparedNeutralFlavour
import TiltedIsing.Impl.RG.RouteBReferenceRestoredTranslation

/-! # Transport of the two-source Ward multiplier to the restored run -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open MeasureTheory Filter
open scoped SchwartzMap Topology

/-- The sign-corrected all-order primitive used in the signed allocation
comparison gives the two-source multiplier of the restored Item 5 run.
The pair keeps its source order and displacement through the transport. -/
theorem packet9RouteB_referenceWardMultiplier_eq_restored
    (A : AdaptedInfraredCutoffData) (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (v : ℂ) :
    let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c V hfin
    let Q := routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }
    let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A band g c V hfin)
    p180Item5Plane v Q = p180Item5Plane v X := by
  intro Z Q X
  have hQ : Q = packet9RouteBReferenceAllOrderRun A band g (-c) V hfin :=
    packet9RouteBReferenceAllOrderRun_negatedContacts A band g c V hfin
  have hAux : routeBRestoreInitialOrdinaryQuartic A g
        (routeBOrientedTaylorRun A band g (-c) V hfin) =
      routeBRestoreInitialOrdinaryQuartic A g
        (routeBPhaseZeroTaylorRun_negatedContacts A band g c V hfin) :=
    (congrArg (routeBRestoreInitialOrdinaryQuartic A g)
      (routeBPhaseZeroTaylorRun_negatedContacts_eq_oriented_neg A band g c V hfin)).symm
  have hPair (j : ℕ) (e f : CoefficientRgEdge) :
      Q.connectedOutput j [e,f] = X.connectedOutput j [e,f] := by
    rw [hQ, packet9RouteBReferenceAllOrderRun_pair, hAux]
    exact (routeBRestoredInitialOrdinaryQuartic_pair A band g c V hfin j e f).symm
  funext j i t k
  have hKernel : p180Item5Kernel v Q j i t = p180Item5Kernel v X j i t := by
    funext z
    change 2 * (v * Q.connectedOutput j [(0, i), (-z, t)] 0 Fin.elim0 Fin.elim0) =
      2 * (v * X.connectedOutput j [(0, i), (-z, t)] 0 Fin.elim0 Fin.elim0)
    rw [hPair]
  unfold p180Item5Plane
  rw [hKernel]

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- A Ward-tested pairing on the auxiliary run gives the restored Ward
identity once the UV-first scalar exit identifies the same pair measure. -/
theorem packet9RouteB_restoredWardReceiver_of_scalarExit_and_testedPairing
    (A : AdaptedInfraredCutoffData) (b g ρ r : ℝ) (cL : Fin 3 → Fin 2 → ℂ)
    (W : RouteBReferenceOrders) (hfin) (v : ℂ) (V : State) (hrρ : r ≤ ρ) :
    let D := physicalNativeShellChart A
    let c (i : Fin 3) (χ : Bool) := cL i (referenceLatticeOrientedFlavor D (if χ then 0 else 1))
    let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g cL W hfin)
    let Z := packet9RouteBReferenceAllOrderTaylorRun A b g cL W hfin
    let Q := routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }
    (∀ a : Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) →
      let J := coupled c a
      Packet9PlaneShellLimits D g J ∧
      ∀ j, let μ := V j 0 2 Fin.elim0
        (∀ col, IsFiniteMeasure (μ col).variation) ∧
        packet9PlaneShell D g J j = ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
          ∑ col : Colour, ∫ᵛ x,
            (∫ z : Pl, a 0 (col 0) (z + displacement D x) * a 1 (col 1) z) ∂[Bmul; μ col]) →
    (∀ (j : ℕ) (i t : Fin 3) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(Pl, ℂ)),
      Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
        2 * ∫ᵛ y, (∫ z, J₁ (z + y) * J₂ z)
          ∂[Bmul; p180PairPush D (V j 0 2 Fin.elim0 ![i,t])] =
          packet8PlanePairing ψ (p180Item5Plane v Q j i t)) →
    Packet8F54PlaneIdentity D g r c v X := by
  intro D c X Z Q hExit hTest
  have hTransport : p180Item5Plane v Q = p180Item5Plane v X :=
    packet9RouteB_referenceWardMultiplier_eq_restored A b g cL W hfin v
  apply packet8F54PlaneIdentity_of_torusLimit v X
  intro j i t ψ J₁ J₂ ht
  have hp := packet8PairPeriodLimit_of_receiverScalarExit hrρ hExit j i t ψ J₁ J₂ ht
  rw [hTest j i t ψ J₁ J₂ ht, hTransport] at hp
  exact hp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
