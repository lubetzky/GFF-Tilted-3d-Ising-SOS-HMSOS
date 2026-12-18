-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalFatChart

/-! # Canonical coefficients on the physical sector

§4.1.1 [`sec:canonical-extension`]: the small branch is the periodic coefficient by
planar agreement and independence of the chosen lift; the large branch
is the periodic coefficient by reference independence.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance canonicalPhysicalTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- All three canonical coefficients agree with the actual periodic
coefficients in every physical reference, §4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalCoefficients_eq_periodic
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (hslope : (((Θ₁ : ℕ) : ℝ)/(n : ℕ), ((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K)
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hc : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    canonicalCoefficients K hK β hR P = canonicalPeriodicParts β hR φ P := by
  classical
  by_cases hs : IsSmallCanonicalPattern K hK P
  · have hdiam : HasFlatDiameter n Θ₁ Θ₂
        (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _))
        (Classical.choose (periodicLocality K hK)*(n : ℕ)) := by
      intro x hx y hy
      obtain ⟨a,b,ha,hb,hd⟩ := hs x hx y hy
      exact ⟨a,b,ha,hb,hd.trans (mul_le_mul_of_nonneg_right
        (periodicLocalityCutoff_le_locality K hK) (Nat.cast_nonneg _))⟩
    obtain ⟨T,hT,hf,ht,hfat⟩ := ((Classical.choose_spec (periodicLocality K hK)).2
      n Θ₁ Θ₂ hslope β hR φ φ P hφ hφ hc).2 hdiam
    let E : CanonicalPlanarExtension P :=
      ⟨T,periodicSortingPlanarReference φ,hT.1,hT.2.2.2,hT.2.1,hT.2.2.1⟩
    rw [canonicalCoefficients_small_eq K hK hn β hR P hs E]
    exact Prod.ext hf.symm (Prod.ext ht.symm hfat.symm)
  · exact canonicalCoefficients_large K hK β hR P hs φ hφ hc

end
end TiltedIsing.Impl.RG

/-!
## CanonicalCoefficients_eq_periodic

```lean
theorem canonicalCoefficients_eq_periodic
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (hslope : (((Θ₁ : ℕ) : ℝ)/(n : ℕ), ((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K)
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hc : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    canonicalCoefficients K hK β hR P = canonicalPeriodicParts β hR φ P
```

* §4.1.1 [`sec:canonical-extension`]: every physical reference `φ`, every connected pattern `P` contained in its projected surface (`hφ`), and all three coefficient parts.
* Fixed slope range is `K`, `hK`, `hslope`; the source standing large-volume convention is `hn`.
* Source history scales are supplied by `β`, `hR` and the actual definitions of the two triples.
* The equality is between the actual canonical definition and `canonicalPeriodicParts`; no extra transport, extension or activity premise is assumed.
* The small branch uses planar agreement and the already proved arbitrary-lift choice independence; the large branch uses reference independence.
-/
