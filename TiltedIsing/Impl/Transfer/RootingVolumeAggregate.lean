-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.RootingVolume
public import TiltedIsing.Impl.Transfer.RootingUniqueLiftBijectionFull
public import TiltedIsing.Impl.Transfer.PhysicalClassIdentification

/-!
# Aggregate volume-charge and rooting theorem

The source lemma the proof of Proposition 6.10 [`prop:history-rooting`], §6.2.3 [`sec:hmsos-rooting`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge

/-- The volume charge, its preservation under the first sorting map, and the unique-lift
parametrization of the diagonal rooting quotient
(§6.2.3 [`sec:hmsos-rooting`]). -/
theorem rooting_volume_charge_and_bijection (n Θ₁ Θ₂ : ℕ+) :
    (∀ H : ℤ × ℤ → ℤ, H ∈ physicalHmsosHeights n Θ₁ Θ₂ →
      ∀ v : ℤ × ℤ × ℤ,
        physicalHmsosVolume n (physicalHmsosTranslate v H) -
            physicalHmsosVolume n H =
          ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) * v.1 +
            ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) * v.2.1 +
            ((n : ℕ) : ℤ) ^ 2 * v.2.2) ∧
    (∀ H : ℤ × ℤ → ℤ, H ∈ physicalHmsosHeights n Θ₁ Θ₂ →
      ∀ φ : ℤ × ℤ → ℤ,
        (∀ x : ℤ × ℤ,
          φ (x.1 + ((n : ℕ) : ℤ), x.2) = φ x - ((Θ₁ : ℕ) : ℤ) ∧
          φ (x.1, x.2 + ((n : ℕ) : ℤ)) = φ x - ((Θ₂ : ℕ) : ℤ)) →
        rootingT1Config H = occupiedCubeConfiguration φ →
          rootingVolume n H = rootingVolume n φ) ∧
    (∀ M : TorusTiling n Θ₁ Θ₂, ∀ hM : M ∈ gammaCompatible n Θ₁ Θ₂,
      0 ≤ physicalHmsosVolume n (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) ∧
      physicalHmsosVolume n (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) <
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) ∧
      rootingT1TorusTiling n Θ₁ Θ₂ (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM)
        (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M hM).1 = M) ∧
    (∃ e : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ ≃ RootingVolumeExactPreimageSum n Θ₁ Θ₂,
      (∀ c, Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) (e c).2.1 = c) ∧
      (∀ c, rootingVolumeWindow n Θ₁ Θ₂ (e c).2.1 ∧
        ∀ K : PhysicalHmsosHeightClass n Θ₁ Θ₂,
          Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) K = c →
          rootingVolumeWindow n Θ₁ Θ₂ K → K = (e c).2.1) ∧
      (∀ c, rootingT1Config ((e c).2.1.1) = rootingT1Config
        (diagonalTilingVolumeLift n Θ₁ Θ₂ (e c).1.1 (e c).1.2)) ∧
      (∀ c, ∀ H : PhysicalHmsosHeightClass n Θ₁ Θ₂,
        Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) H = c →
        physicalHmsosExcessEnergy n Θ₁ Θ₂ ((e c).2.1).1 =
          physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1)) ∧
    (∀ H : PhysicalHmsosHeightClass n Θ₁ Θ₂, ∀ k : ℤ, k ≠ 0 →
      physicalHmsosTranslate (k, k, k) H.1 ≠ H.1) ∧
    (∀ H K : ℤ × ℤ → ℤ,
      ∀ hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂,
      ∀ hK : K ∈ physicalHmsosHeights n Θ₁ Θ₂,
        rootingT1Config H = rootingT1Config K →
          rootingT1TorusTiling n Θ₁ Θ₂ H hH = rootingT1TorusTiling n Θ₁ Θ₂ K hK) ∧
    (∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      ∀ H : ℤ × ℤ → ℤ,
      ∀ hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂,
        rootingT1TorusTiling n Θ₁ Θ₂ H hH = M.1 →
          ∃ k : ℤ, rootingT1Config H = physicalHmsosCubeTranslate (k, k, k)
            (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1))) ∧
    (∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      ∀ t : diagonalLattice n Θ₁ Θ₂, ∀ v w : ℤ × ℤ × ℤ,
        diagonalProjection v = t.val → diagonalProjection w = t.val →
          ∃ k : ℤ, w = v + (k, k, k)) := by
  refine ⟨?_, ?_⟩
  · intro H hH v
    have hclass : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂ := by
      rw [physicalHmsosRootingClass_eq_periods]
      exact hH
    exact physicalHmsosVolume_translate n Θ₁ Θ₂ H hclass v
  · refine ⟨?_, ?_⟩
    · intro H hH φ hφPeriods hT₁
      exact rooting_volume_preserved n Θ₁ Θ₂ H hH φ hφPeriods hT₁
    · rcases rooting_volume_unique_lift_bijection_full n Θ₁ Θ₂ with
        ⟨hLift, _hOrbit, _hCanonical, _hPeriod, hEquiv, _hWeight, hNoFix,
          hSameTiling, hSurfaceLift, hKernel⟩
      exact ⟨hLift, hEquiv, hNoFix, hSameTiling, hSurfaceLift, hKernel⟩

/-!
## the proof of Proposition 6.10 [`prop:history-rooting`]

Lean statement (verbatim):

```lean
theorem rooting_volume_charge_and_bijection (n Θ₁ Θ₂ : ℕ+) :
    (∀ H : ℤ × ℤ → ℤ, H ∈ physicalHmsosHeights n Θ₁ Θ₂ →
      ∀ v : ℤ × ℤ × ℤ,
        physicalHmsosVolume n (physicalHmsosTranslate v H) -
            physicalHmsosVolume n H =
          ((n : ℕ) : ℤ) * ((Θ₁ : ℕ) : ℤ) * v.1 +
            ((n : ℕ) : ℤ) * ((Θ₂ : ℕ) : ℤ) * v.2.1 +
            ((n : ℕ) : ℤ) ^ 2 * v.2.2) ∧
    (∀ H : ℤ × ℤ → ℤ, H ∈ physicalHmsosHeights n Θ₁ Θ₂ →
      ∀ φ : ℤ × ℤ → ℤ,
        (∀ x : ℤ × ℤ,
          φ (x.1 + ((n : ℕ) : ℤ), x.2) = φ x - ((Θ₁ : ℕ) : ℤ) ∧
          φ (x.1, x.2 + ((n : ℕ) : ℤ)) = φ x - ((Θ₂ : ℕ) : ℤ)) →
        rootingT1Config H = occupiedCubeConfiguration φ →
          rootingVolume n H = rootingVolume n φ) ∧
    (∀ M : TorusTiling n Θ₁ Θ₂, ∀ hM : M ∈ gammaCompatible n Θ₁ Θ₂,
      0 ≤ physicalHmsosVolume n (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) ∧
      physicalHmsosVolume n (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) <
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) ∧
      rootingT1TorusTiling n Θ₁ Θ₂ (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM)
        (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M hM).1 = M) ∧
    (∃ e : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ ≃ RootingVolumeExactPreimageSum n Θ₁ Θ₂,
      (∀ c, Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) (e c).2.1 = c) ∧
      (∀ c, rootingVolumeWindow n Θ₁ Θ₂ (e c).2.1 ∧
        ∀ K : PhysicalHmsosHeightClass n Θ₁ Θ₂,
          Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) K = c →
          rootingVolumeWindow n Θ₁ Θ₂ K → K = (e c).2.1) ∧
      (∀ c, rootingT1Config ((e c).2.1.1) = rootingT1Config
        (diagonalTilingVolumeLift n Θ₁ Θ₂ (e c).1.1 (e c).1.2)) ∧
      (∀ c, ∀ H : PhysicalHmsosHeightClass n Θ₁ Θ₂,
        Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) H = c →
        physicalHmsosExcessEnergy n Θ₁ Θ₂ ((e c).2.1).1 =
          physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1)) ∧
    (∀ H : PhysicalHmsosHeightClass n Θ₁ Θ₂, ∀ k : ℤ, k ≠ 0 →
      physicalHmsosTranslate (k, k, k) H.1 ≠ H.1) ∧
    (∀ H K : ℤ × ℤ → ℤ,
      ∀ hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂,
      ∀ hK : K ∈ physicalHmsosHeights n Θ₁ Θ₂,
        rootingT1Config H = rootingT1Config K →
          rootingT1TorusTiling n Θ₁ Θ₂ H hH = rootingT1TorusTiling n Θ₁ Θ₂ K hK) ∧
    (∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      ∀ H : ℤ × ℤ → ℤ,
      ∀ hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂,
        rootingT1TorusTiling n Θ₁ Θ₂ H hH = M.1 →
          ∃ k : ℤ, rootingT1Config H = physicalHmsosCubeTranslate (k, k, k)
            (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1))) ∧
    (∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      ∀ t : diagonalLattice n Θ₁ Θ₂, ∀ v w : ℤ × ℤ × ℤ,
        diagonalProjection v = t.val → diagonalProjection w = t.val →
          ∃ k : ℤ, w = v + (k, k, k))
```

- Periodic HMSOS height and winding sector: `H ∈ physicalHmsosHeights n Θ₁ Θ₂`.
- Every lattice translation `v ∈ ℤ³`: the first conjunct quantifies over `v`.
- Volume translation charge: the first conjunct is the formula at §6.2.3 [`sec:hmsos-rooting`].
- T₁ image represented as a vertical height with the same periods: the second conjunct
  quantifies over `φ`, its period identities, and `rootingT1Config H = occupiedCubeConfiguration φ`.
- Volume preservation `V(H)=V(φ)`: the conclusion of the second conjunct.
- Unique half-open lift and projection back to the tiling: the third conjunct.
- Quotient bijection with the exact preimage sum, its unique volume-window representative,
  the represented tiling, and preserved excess energy: the fourth conjunct.
- Absence of diagonal translation stabilizers: the fifth conjunct.
- Equal physical `T₁` configurations determine equal torus tilings: the sixth conjunct.
- A physical height inducing a torus tiling is a diagonal translate of its matching surface:
  the seventh conjunct.
- Uniqueness of a lift up to an integer multiple of `d`: the eighth conjunct.
- Constant scope: `N₀ = n(n + Θ₁ + Θ₂)` occurs in the final conjunct's volume window.
- Source: §6.2.3 [`sec:hmsos-rooting`]; graph node the proof of Proposition 6.10 [`prop:history-rooting`].

-/

end TiltedIsing.Impl.Transfer

end
