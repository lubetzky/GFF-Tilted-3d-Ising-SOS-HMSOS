-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryContactCarrier
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The perturbed three-step image weight

The exact display eq. (4.5) [`eq:interface-image-weight`].
The canonical matching surface fixes the common diagonal height of the
image. An interface has an existential slab cutoff, rather than a fixed
cutoff or a multiplicity for each slab containing it. All connectivity
and no-bubble restrictions remain in the source configuration carrier.
The nonnegative sum takes values in ENNReal; this exact identity does
not assert the separate low-temperature finiteness theorem.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

/-- Actual periodic bubble-free interfaces with no fixed slab cutoff
(§4 [`sec:model-grassmann`]). A configuration is counted once, regardless of how
many finite slabs contain it. -/
abbrev UnboundedBubbleFreeInterface (n Θ₁ Θ₂ : ℕ+) :=
  {σ : Cube → Bool // ∃ K : ℕ,
    σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ K ∧
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ K σ}

/-- Forgetting the no-bubble proof retains the actual periodic spin. -/
def UnboundedBubbleFreeInterface.periodicSurface {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) : PeriodicTorusSurface n Θ₁ Θ₂ :=
  ⟨I.val, I.property.choose, I.property.choose_spec.1⟩

/-- The three successive sorting steps of §4 [`sec:model-grassmann`]. -/
def UnboundedBubbleFreeInterface.image {n Θ₁ Θ₂ : ℕ+}
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) : Cube → Bool :=
  tetris 0 (tetris 1 (tetris 2 I.val))

/-- The rooted fiber over a matching in the physical sector. Equality
to its canonical stepped surface fixes the diagonal translation quotient
(§4 [`sec:model-grassmann`]). -/
abbrev InterfaceMatchingFiber {n Θ₁ Θ₂ : ℕ+} (φ : TorusTiling n Θ₁ Θ₂) :=
  {I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ //
    I.image = matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ φ)}

/-- The actual excess-area Boltzmann weight with the admissible contact
functional of eq. (4.5) [`eq:interface-image-weight`]. -/
def interfacePerturbedWeight {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) : ENNReal :=
  ENNReal.ofReal (Real.exp
    (-β * ((TiltedIsing.isingEnergy n I.val : ℝ) - torusArea n Θ₁ Θ₂) +
      (interfaceContactFunctional U.family β (interfacePhysicalContactWorld U hn φ)).U
        (interfacePhysicalContactFaces U hn φ hφ I.periodicSurface)))

/-- Pushforward weight at a rooted physical matching, eq. (4.5) [`eq:interface-image-weight`].
The test is on the actual three-step image, retaining every source
configuration restriction and the original contact functional. -/
def interfaceImageWeight {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) : ENNReal :=
  ∑' I : UnboundedBubbleFreeInterface n Θ₁ Θ₂,
    if I.image = matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ φ)
    then interfacePerturbedWeight U β hn φ hφ I else 0

/-- `eq:interface-image-weight` (eq. (4.5) [`eq:interface-image-weight`]): the pushforward
weight is exactly the perturbed Boltzmann sum on its three-step fiber. -/
theorem interfaceImageWeight_eq {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) :
    interfaceImageWeight U β hn φ hφ =
      ∑' I : InterfaceMatchingFiber φ,
        ENNReal.ofReal (Real.exp
          (-β * ((TiltedIsing.isingEnergy n I.val.val : ℝ) - torusArea n Θ₁ Θ₂) +
            (interfaceContactFunctional U.family β
              (interfacePhysicalContactWorld U hn φ)).U
                (interfacePhysicalContactFaces U hn φ hφ I.val.periodicSurface))) := by
  change interfaceImageWeight U β hn φ hφ =
    ∑' I : InterfaceMatchingFiber φ, interfacePerturbedWeight U β hn φ hφ I.val
  exact (tsum_subtype
    {I : UnboundedBubbleFreeInterface n Θ₁ Θ₂ |
      I.image = matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ φ)}
    (interfacePerturbedWeight U β hn φ hφ)).symm

end
end TiltedIsing.Impl.Interface

/-!
## `eq:interface-image-weight`

```lean
theorem interfaceImageWeight_eq {C₀ : ℕ} (U: InterfacePerturbation C₀)
 (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn: 3 ≤ (n: ℕ))
 (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂):
 interfaceImageWeight U β hn φ hφ =
 ∑' I: InterfaceMatchingFiber φ,
 ENNReal.ofReal (Real.exp
 (-β * ((TiltedIsing.isingEnergy n I.val.val: ℝ) - torusArea n Θ₁ Θ₂) +
 (interfaceContactFunctional U.family β
 (interfacePhysicalContactWorld U hn φ)).U
 (interfacePhysicalContactFaces U hn φ hφ I.val.periodicSurface)))
```
* Admissible perturbation: `U: InterfacePerturbation C₀`.
* Free inverse temperature: `β : ℝ`; no threshold is added to the identity.
* Physical tilted periods: `n Θ₁ Θ₂`; `hn` selects the contact-sector API.
* Every prescribed-sector matching: `φ hφ`, with `hφ : φ ∈ gammaCompatible ...`.
* The left side is its pushforward Boltzmann weight, `interfaceImageWeight`.
* The sum is over actual bubble-free interfaces with precisely that three-step image,
 `InterfaceMatchingFiber φ`; the canonical matching surface fixes the diagonal height.
* The area term is `isingEnergy n I.val.val - torusArea n Θ₁ Θ₂` (`A(I)-N₀`).
* The perturbation is the `interfaceContactFunctional` on actual physical contact faces.
* ENNReal represents the nonnegative sum even before finiteness is proved.
* `hn` supplies the contact-sector carrier. The source states the regime of eq. (4.5) [`eq:interface-image-weight`] in `thm:history-rg-input`: "For sufficiently large `β` and all sufficiently large `n` depending on `β`". The identity here in fact needs only `3 ≤ n`, uniformly in all witness
 scales. No small-torus extension of the contact-sector carrier is asserted.

-/
