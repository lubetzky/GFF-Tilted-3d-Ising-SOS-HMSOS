-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.RootingUniqueLiftBijectionQuotient

/-!
# Full unique-lift statement for diagonal rooting

This wrapper supplements the volume-window bijection with the explicit integer-diagonal
ambiguity of lifts of a diagonal displacement, §6.2.3 [`sec:hmsos-rooting`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- Two ambient vectors with the same diagonal projection differ by an integer diagonal vector.
This is the kernel calculation for `diagonalProjection` used in the unique-lift clause at
§6.2.3 [`sec:hmsos-rooting`]. -/
theorem diagonalProjection_same_fiber_unique (v w : ℤ × ℤ × ℤ)
    (hvw : diagonalProjection v = diagonalProjection w) :
    ∃ k : ℤ, w = v + (k, k, k) := by
  rcases v with ⟨vx, ⟨vy, vz⟩⟩
  rcases w with ⟨wx, ⟨wy, wz⟩⟩
  have hp : diagProj (vx, vy, vz) = diagProj (wx, wy, wz) := hvw
  change (vx - vz, vy - vz) = (wx - wz, wy - wz) at hp
  have hpx : vx - vz = wx - wz := congrArg Prod.fst hp
  have hpy : vy - vz = wy - wz := congrArg Prod.snd hp
  have hx : wx = vx + (wz - vz) := by omega
  have hy : wy = vy + (wz - vz) := by omega
  have hz : wz = vz + (wz - vz) := by omega
  refine ⟨wz - vz, ?_⟩
  apply Prod.ext
  · exact hx
  · apply Prod.ext
    · exact hy
    · exact hz

/-- The completed unique-lift result: the rooting theorem, equality of the selected torus
tiling whenever two physical outputs have the same `T₁` surface, and uniqueness up to `ℤd` of
ambient displacement lifts of a diagonal-lattice vector. The last clause is the explicit
translation ambiguity in the source's statement that a compatible tiling lifts uniquely up to
the diagonal direction (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem rooting_volume_unique_lift_bijection_full (n Θ₁ Θ₂ : ℕ+) :
    (∀ M : TorusTiling n Θ₁ Θ₂, ∀ hM : M ∈ gammaCompatible n Θ₁ Θ₂,
      0 ≤ physicalHmsosVolume n (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) ∧
      physicalHmsosVolume n (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) <
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) ∧
        rootingT1TorusTiling n Θ₁ Θ₂ (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM)
          (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M hM).1 = M) ∧
    (∀ H : PhysicalHmsosHeightClass n Θ₁ Θ₂, ∃! k : ℤ,
      0 ≤ physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H.1) ∧
      physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H.1) <
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ)) ∧
    (∀ H : PhysicalHmsosHeightClass n Θ₁ Θ₂, ∃ k : ℤ,
      physicalHmsosTranslate (k, k, k) H.1 ∈ physicalHmsosRootingClass n Θ₁ Θ₂ ∧
      rootingT1Config (physicalHmsosTranslate (k, k, k) H.1) =
        rootingT1Config (physicalHmsosSelectedLift n Θ₁ Θ₂ H)) ∧
    (∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂, ∀ t : diagonalLattice n Θ₁ Θ₂,
      ∀ v : ℤ × ℤ × ℤ, diagonalProjection v = t.val →
        (∀ c, matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1) (c + v) =
          matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1) c) →
        v = matchingPeriodHom (physicalMatchingEquiv n Θ₁ Θ₂ M.1) t) ∧
    (∃ e : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ ≃ RootingVolumeExactPreimageSum n Θ₁ Θ₂,
      (∀ c, Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) (e c).2.1 = c) ∧
      (∀ c, rootingVolumeWindow n Θ₁ Θ₂ (e c).2.1 ∧ ∀ K : PhysicalHmsosHeightClass n Θ₁ Θ₂,
        Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) K = c →
        rootingVolumeWindow n Θ₁ Θ₂ K → K = (e c).2.1) ∧
      (∀ c, rootingT1Config ((e c).2.1.1) = rootingT1Config
        (diagonalTilingVolumeLift n Θ₁ Θ₂ (e c).1.1 (e c).1.2)) ∧
      (∀ c, ∀ H : PhysicalHmsosHeightClass n Θ₁ Θ₂,
        Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) H = c →
        physicalHmsosExcessEnergy n Θ₁ Θ₂ ((e c).2.1).1 =
          physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1)) ∧
    (∀ H : PhysicalHmsosHeightClass n Θ₁ Θ₂, ∀ β : ℝ, ∀ v : ℤ × ℤ × ℤ,
      Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂
        (physicalHmsosTranslate v H.1) : ℝ)) =
        Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 : ℝ))) ∧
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
      ∀ t : diagonalLattice n Θ₁ Θ₂,
      ∀ v w : ℤ × ℤ × ℤ,
        diagonalProjection v = t.val → diagonalProjection w = t.val →
          ∃ k : ℤ, w = v + (k, k, k)) := by
  rcases rooting_volume_unique_lift_bijection n Θ₁ Θ₂ with
    ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, ?_, ?_, ?_⟩
  · intro H K hH hK hcfg
    exact rootingT1TorusTiling_eq_of_config_eq n Θ₁ Θ₂ H K hH hK hcfg
  · intro M H hH hHM
    have hsurface := rootingT1Config_eq_diagonalTranslate_matchingSurface n Θ₁ Θ₂ H hH
    have hmatching : physicalMatchingEquiv n Θ₁ Θ₂ M.1 =
        rootingT1PeriodicMatching n Θ₁ Θ₂ H hH := by
      have hroot := physicalMatchingEquiv_rootingT1TorusTiling n Θ₁ Θ₂ H hH
      rw [hHM] at hroot
      exact hroot
    rw [hmatching.symm] at hsurface
    exact ⟨diagonalSurfaceHeight (rootingT1Config H) 0 - 1, hsurface⟩
  · intro M t v w hv hw
    exact diagonalProjection_same_fiber_unique v w (hv.trans hw.symm)

end TiltedIsing.Impl.Transfer

end

/-!
## `prop:history-rooting#unique-lift-bijection` full wrapper

Lean statement (verbatim):

```lean
theorem rooting_volume_unique_lift_bijection_full (n Θ₁ Θ₂ : ℕ+) :
    (∀ M : TorusTiling n Θ₁ Θ₂, ∀ hM : M ∈ gammaCompatible n Θ₁ Θ₂,
      0 ≤ physicalHmsosVolume n (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) ∧
      physicalHmsosVolume n (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM) <
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ) ∧
        rootingT1TorusTiling n Θ₁ Θ₂ (diagonalTilingVolumeLift n Θ₁ Θ₂ M hM)
          (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M hM).1 = M) ∧
    (∀ H : PhysicalHmsosHeightClass n Θ₁ Θ₂, ∃! k : ℤ,
      0 ≤ physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H.1) ∧
      physicalHmsosVolume n (physicalHmsosTranslate (k, k, k) H.1) <
        (((n : ℕ) * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℕ) : ℤ)) ∧
    (∀ H : PhysicalHmsosHeightClass n Θ₁ Θ₂, ∃ k : ℤ,
      physicalHmsosTranslate (k, k, k) H.1 ∈ physicalHmsosRootingClass n Θ₁ Θ₂ ∧
      rootingT1Config (physicalHmsosTranslate (k, k, k) H.1) =
        rootingT1Config (physicalHmsosSelectedLift n Θ₁ Θ₂ H)) ∧
    (∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂, ∀ t : diagonalLattice n Θ₁ Θ₂,
      ∀ v : ℤ × ℤ × ℤ, diagonalProjection v = t.val →
        (∀ c, matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1) (c + v) =
          matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1) c) →
        v = matchingPeriodHom (physicalMatchingEquiv n Θ₁ Θ₂ M.1) t) ∧
    (∃ e : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ ≃ RootingVolumeExactPreimageSum n Θ₁ Θ₂,
      (∀ c, Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) (e c).2.1 = c) ∧
      (∀ c, rootingVolumeWindow n Θ₁ Θ₂ (e c).2.1 ∧ ∀ K : PhysicalHmsosHeightClass n Θ₁ Θ₂,
        Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) K = c →
        rootingVolumeWindow n Θ₁ Θ₂ K → K = (e c).2.1) ∧
      (∀ c, rootingT1Config ((e c).2.1.1) = rootingT1Config
        (diagonalTilingVolumeLift n Θ₁ Θ₂ (e c).1.1 (e c).1.2)) ∧
      (∀ c, ∀ H : PhysicalHmsosHeightClass n Θ₁ Θ₂,
        Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) H = c →
        physicalHmsosExcessEnergy n Θ₁ Θ₂ ((e c).2.1).1 =
          physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1)) ∧
    (∀ H : PhysicalHmsosHeightClass n Θ₁ Θ₂, ∀ β : ℝ, ∀ v : ℤ × ℤ × ℤ,
      Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂
        (physicalHmsosTranslate v H.1) : ℝ)) =
        Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1 : ℝ))) ∧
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
      ∀ t : diagonalLattice n Θ₁ Θ₂,
      ∀ v w : ℤ × ℤ × ℤ,
        diagonalProjection v = t.val → diagonalProjection w = t.val →
          ∃ k : ℤ, w = v + (k, k, k))
```

* Every compatible torus tiling has its selected lift in the half-open volume window and projects
  back to that tiling: the first conjunct.
* Each physical diagonal orbit has exactly one translate in the volume window: the second
  conjunct.
* Every orbit has a translate whose `T₁` configuration is that of its selected lift: the third
  conjunct.
* A quotient period with a periodic matching surface equals the matching's canonical period:
  the fourth conjunct.
* The classes modulo diagonal translations are equivalent to the exact preimage sum, with the
  representative in its class, the unique window representative, the corresponding torus tiling,
  and preserved excess energy: the fifth conjunct.
* Excess energy, and hence its Boltzmann weight, is invariant under any physical translation:
  the sixth conjunct.
* No nonzero integer diagonal translation fixes a physical HMSOS height: the seventh conjunct.
* Equal physical `T₁` surfaces select the same compatible torus tiling: the eighth conjunct,
  proved by `rootingT1TorusTiling_eq_of_config_eq`.
* A compatible tiling's monotone surface lift is unique up to integer diagonal translation: the
  ninth conjunct, proved using the `rootingT1Config_eq_diagonalTranslate_matchingSurface`.
* Two ambient displacements with the same quotient projection differ by an integer multiple of
  `d=(1,1,1)`: the tenth conjunct, proved by `diagonalProjection_same_fiber_unique`.

-/

