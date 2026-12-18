-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryContactCarrier

/-! # Contact variation along an actual interface history

Eq. (3.31) [`eq:contact-variation-history`]. The energy is the
contact sum on the physical sector's actual plaquette carrier.
There is no imposed transition-height cutoff.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped symmDiff
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The actual reconstructed interface, viewed in the existing periodic
surface carrier. Admissibility supplies its finite tilted band. -/
def CompleteInterfaceHistory.periodicInterface
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) : PeriodicTorusSurface n Θ₁ Θ₂ :=
  ⟨X.interface, X.interfaceAdmissible.choose,
    X.interfaceAdmissible.choose_spec.1⟩

/-- Eq. (3.31) [`eq:contact-variation-history`]: the perturbation
variation is bounded by the old patch and the actual history excess.
The physical-sector binder specifies which of the perturbation's label
families is used. The assertion is uniform in that sector and persists
under every restriction of its labels. -/
theorem interfaceContactVariation_history {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (t : ℝ) (ht : U.threshold ≤ t)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWφ : (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (hW : X.FootprintsIn (W : Set _)) :
    restrictedContactEnergy U.family t (interfacePhysicalContactWorld U hn M) keep
        (interfacePhysicalContactFaces U hn M hM X.periodicInterface) -
      restrictedContactEnergy U.family t (interfacePhysicalContactWorld U hn M) keep
        (interfacePhysicalContactFaces U hn M hM φ) ≤
      2 * (U.normC * Real.exp (-U.normc * t)) * W.card +
        (U.normC * Real.exp (-U.normc * t)) * X.excess := by
  classical
  let ε := U.normC * Real.exp (-U.normc * t)
  have hε : 0 ≤ ε := mul_nonneg U.normC_pos.le (Real.exp_pos _).le
  have hv := (interfaceContactVariation U.family U.normC U.normc U.threshold U.normC_pos
    U.normc_pos U.threshold_pos U.contactNorm t ht (interfacePhysicalContactWorld U hn M)
    keep (fun _ => True) (interfacePhysicalContactFaces U hn M hM X.periodicInterface)
      (interfacePhysicalContactFaces U hn M hM φ)).2.2.1
  have hc := interfacePhysicalContactFaces_difference_card_le U hn M hM
    X.periodicInterface φ
  have hcR : (((interfacePhysicalContactFaces U hn M hM X.periodicInterface \
        interfacePhysicalContactFaces U hn M hM φ) ∪
      (interfacePhysicalContactFaces U hn M hM φ \
        interfacePhysicalContactFaces U hn M hM X.periodicInterface)).card : ℝ) ≤
      ((interfaceQuotientFaces n Θ₁ Θ₂ X.interface ∆
        interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard : ℝ) := by
    exact_mod_cast hc
  have hs := (interfaceHistory_symmetricDifferenceBound X W hWφ hW).2.1
  have hm := mul_le_mul_of_nonneg_right (hcR.trans hs) hε
  have ha := le_abs_self (restrictedContactEnergy U.family t
    (interfacePhysicalContactWorld U hn M) keep
      (interfacePhysicalContactFaces U hn M hM X.periodicInterface) -
    restrictedContactEnergy U.family t (interfacePhysicalContactWorld U hn M) keep
      (interfacePhysicalContactFaces U hn M hM φ))
  dsimp only [ε] at hm
  nlinarith [ha.trans hv]

end
end TiltedIsing.Impl.Interface

/-!
## `eq:contact-variation-history`

```lean
theorem interfaceContactVariation_history {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (t : ℝ) (ht : U.threshold ≤ t)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWφ : (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (hW : X.FootprintsIn (W : Set _)) :
    restrictedContactEnergy U.family t (interfacePhysicalContactWorld U hn M) keep
        (interfacePhysicalContactFaces U hn M hM X.periodicInterface) -
      restrictedContactEnergy U.family t (interfacePhysicalContactWorld U hn M) keep
        (interfacePhysicalContactFaces U hn M hM φ) ≤
      2 * (U.normC * Real.exp (-U.normc * t)) * W.card +
        (U.normC * Real.exp (-U.normc * t)) * X.excess
```

* Physical periods and monotone reference: implicit `n Θ₁ Θ₂ φ hφ`.
* The admissible perturbation and sufficiently large inverse temperature: `U t ht`.
* Actual physical cylinder world: `hn M hM`; `hM` is membership in the physical sector, which defines the period subgroup of this world. The equivalence with physical plaquette orbits is PROVED by `interfacePhysicalSector_periodLattice` and `interfacePhysicalPlaquetteEquiv`; no face-identification premise is supplied.
* Every history: `X`, with its actual admissible reconstructed interface and actual area excess; all three inverse steps and no-bubble remain in the imported history carrier.
* Finite reference patch and old-footprint condition: `W hWφ hW`.
* Restriction of labels allowed by §3.3.5 [`sec:interface-perturbations`]: arbitrary `keep`; choosing `fun _ => True` is the unrestricted source formula.
* Actual perturbation difference: the left side is `restrictedContactEnergy` on the canonical physical contact-face images of `X.interface` and `φ`.
* Rate `ε_t`: the literal `U.normC * Real.exp (-U.normc * t)`, depending only on the fixed perturbation constants.
* Conclusion: the right side is exactly `2 ε_t |W| + ε_t E(X)`; there is no numerical bound among the premises.
* The inverse-temperature threshold and rate are independent of the reference, matching, history, footprint, and label restriction. The existing perturbation carrier uses the local-embedding regime `hn` for its auxiliary sectors.
-/

/-!
Exact target output:

```text
'TiltedIsing.Impl.Interface.interfaceContactVariation_history' depends on axioms:
[propext, Classical.choice, Quot.sound]
```
-/
