-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrientedReceiving
import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySeedProbe
import Mathlib.Tactic

/-! # Route B sibling runs with the normalized initial ordinary quartic -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference

/-- Put the prescribed native quartic into the initial ordinary kernel,
where shell-zero preparation reads it. The native quartic is already
in the normalized incoming units. -/
@[expose] noncomputable def routeBRestoreInitialOrdinaryQuartic
    (A : AdaptedInfraredCutoffData) (g : ℝ)
    (X : Item5PrescribedExpansion (physicalKernelChart A false)) :
    Item5PrescribedExpansion (physicalKernelChart A false) :=
  let D := physicalKernelChart A false
  let G := physicalNativeShellChart A
  let K := JetKernel.localize D.p (infraredScale G.shell 0) ⟨0, 0, packet7C3Quartic G g 0⟩
  { X with ordinary := K.add X.ordinary }

/-- The restored oriented sibling reads the normalized native quartic
in its first prepared ordinary input. -/
theorem routeBRestoreInitialOrdinaryQuartic_firstReadout_of_finiteAt
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    let D := physicalKernelChart A false
    let G := physicalNativeShellChart A
    let s := infraredScale G.shell 0
    let X := routeBOrientedTaylorRun A b g c V hfin
    let Y := (routeBRestoreInitialOrdinaryQuartic A g X).toPrimitive
    X.ordinary.FiniteAt κ ρ s →
    ((D.input (Y.state 0).1 (Y.ordinaryPrefix 0)).localReadout s).quartic =
      packet7C3Quartic G g 0 :=
  routeBOrientedTaylorRun_restoredOrdinary_firstQuartic_of_finiteAt A b g c V hfin hκ hρ

/-- The oriented and auxiliary siblings with the same restored ordinary
seed retain the signed pair identity at every receiving shell. -/
theorem routeBRestoredInitialOrdinaryQuartic_pair
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) (e f : CoefficientRgEdge) :
    let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)
    let Q := routeBRestoreInitialOrdinaryQuartic A g
      (routeBPhaseZeroTaylorRun_negatedContacts A b g c V hfin)
    X.connectedOutput j [e, f] = Q.connectedOutput j [e, f] := by
  intro X Q
  let Z := packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin
  let H := routeBRestoreInitialOrdinaryQuartic A g Z
  have hs : Z.source = (Q.routeBScale (-1)).source := by
    funext t a u w
    change Z.source t a u w = (-1 : ℂ) * (-Z.source t a u w)
    ring
  have hX : X = Q.routeBScale (-1) := by
    let update (I : PosWord → Raw) (S : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) :=
      { H with initial := I, source := S }
    exact congrArg₂ update (routeBOrientedTaylorRun_initial A b g c V hfin) hs
  rw [hX, Q.routeBScale_connectedOutput (-1) j [e,f] (by simp) (by simp)]
  funext n a x
  norm_num

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
