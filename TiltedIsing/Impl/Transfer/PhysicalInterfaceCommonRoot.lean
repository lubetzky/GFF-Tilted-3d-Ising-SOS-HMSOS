-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceRootedFiniteness
public import TiltedIsing.Impl.Transfer.PhysicalSosPalm

/-! # Common-root indexing for the physical interface history

See the proof of Proposition 6.19 [`prop:physical-interface-law`]. The complete unbounded interface fiber is carried along
when the rooted SOS history is changed to its horizontal-face Palm root.
This is the support correspondence needed by the sampling statement; it does
not by itself assert equality of probability laws or stationarity.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

/-- A horizontal-face-rooted SOS history together with the actual unbounded
interface fiber over the corresponding physical root. The interface fiber
retains its full bubble-free carrier. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
abbrev PhysicalInterfaceCommonRootHistory (n Θ₁ Θ₂ : ℕ+) :=
  Σ P : PhysicalSosPalmSection n Θ₁ Θ₂,
    UnboundedInterfaceSosFiber
      (physicalSosRootCylinder
        ((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm P))

/-- The rooted interface carrier is equivalent to the common-rooted SOS
history and its full unbounded interface fiber. The base equivalence is the
physical root to horizontal-face Palm correspondence; the dependent fiber is
reindexed without changing any interface. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterface_commonRootHistoryEquiv {n Θ₁ Θ₂ : ℕ+} :
    PhysicalInterfaceRoot n Θ₁ Θ₂ ≃
      PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ :=
  (physicalInterfaceRootSosSigmaEquiv
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).trans
    (Equiv.sigmaCongrLeft'
      (physicalSosPalmSectionEquiv n Θ₁ Θ₂))

/-! **Statement — common-root proof ingredient for
`prop:physical-interface-law#sampling-stationarity`**
(the proof of Proposition 6.19 [`prop:physical-interface-law`]).

Verbatim Lean statement:

```lean
def physicalInterface_commonRootHistoryEquiv {n Θ₁ Θ₂ : ℕ+} :
    PhysicalInterfaceRoot n Θ₁ Θ₂ ≃
      PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂
```

* Fixed torus and slopes: the implicit `n Θ₁ Θ₂` binders.
* Physically rooted interface: the equivalence domain
  `PhysicalInterfaceRoot n Θ₁ Θ₂`.
* Diagonal-history horizontal-face root: the codomain's first coordinate
  `PhysicalSosPalmSection n Θ₁ Θ₂`.
* Common root is used for the whole history: the Palm section equivalence
  reindexes the complete history; the associated unbounded interface fiber
  remains as the codomain's second coordinate.
* Actual interface history: `UnboundedInterfaceSosFiber` uses the frozen
  bubble-free interface carrier above the matching rooted SOS height.

This is the support-level rooted correspondence. The source's conditional
law identity and joint stationarity require probability-law and translation
observable statements beyond this equivalence.
-/

end
end TiltedIsing.Impl.Transfer
