-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorMovingCylinder
import Mathlib.Tactic

/-! # Pass finite source error estimates to the limiting cylinder -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Filter Topology

/-- An error bound against the common infinite source functional
controls the error against the infinite orientation-cylinder mass.
The comparison uses arbitrarily large canonical tori at the same
weight, with a constant determined by the window and source radius
(§5.5.2 [`sec:finite-volume-sources`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgCylinder_sub_limit_le_of_commonSourceMgf
    {ι : Type} {l : Filter ι} [NeBot l] {T : RGTorusShape} {U : ι → RGTorusShape}
    (P : PMF (RGTorusPerfectEdgeMatching T))
    (Q : ∀ k, PMF (RGTorusPerfectEdgeMatching (U k)))
    (hiP : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (hiQ : ∀ k v, Function.Injective (quotientNeighbor (rgPeriodLattice (U k).basis) v))
    (S : Finset HexVertex) (η : S → Fin 3)
    (L : CoefficientRgFiniteSource (coefficientRgCylinderSourceEdges S η) → ℂ)
    {t a m : ℝ} (ht : 0 < t) {b : ι → ℝ} (hb : Tendsto b l (𝓝 0))
    (hP : ∀ A, ‖A‖ ≤ t → ‖coefficientRgPMFSourceMgf P _ A - L A‖ ≤ a)
    (hQ : ∀ᶠ k in l, ∀ A, ‖A‖ ≤ t → ‖coefficientRgPMFSourceMgf (Q k) _ A - L A‖ ≤ b k)
    (hlim : Tendsto (fun k => coefficientRgCanonicalCylinderMass (Q k) S η) l (𝓝 m)) :
    |coefficientRgCanonicalCylinderMass P S η - m| ≤
      (2 : ℝ) ^ (coefficientRgCylinderSourceEdges S η).card * a /
        (Real.exp t - 1) ^ (coefficientRgCylinderSourceEdges S η).card := by
  let card := (coefficientRgCylinderSourceEdges S η).card
  have hl := (tendsto_const_nhds.sub hlim :
    Tendsto (fun k => coefficientRgCanonicalCylinderMass P S η -
      coefficientRgCanonicalCylinderMass (Q k) S η) l
      (𝓝 (coefficientRgCanonicalCylinderMass P S η - m))).abs
  have hr : Tendsto (fun k => (2 : ℝ) ^ card * (a + b k) / (Real.exp t - 1) ^ card)
      l (𝓝 ((2 : ℝ) ^ card * a / (Real.exp t - 1) ^ card)) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds.add hb).const_mul ((2 : ℝ) ^ card)).div_const
        ((Real.exp t - 1) ^ card)
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [hQ] with k hk
  apply coefficientRgCanonicalCylinderMass_sub_le_of_sourceMgf P (Q k) hiP (hiQ k) S η ht
  intro A hA
  calc
    ‖coefficientRgPMFSourceMgf P _ A - coefficientRgPMFSourceMgf (Q k) _ A‖
        ≤ ‖coefficientRgPMFSourceMgf P _ A - L A‖ +
          ‖coefficientRgPMFSourceMgf (Q k) _ A - L A‖ := by
      rw [norm_sub_rev (coefficientRgPMFSourceMgf (Q k) _ A) (L A)]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ a + b k := add_le_add (hP A hA) (hk A hA)

end TiltedIsing.Impl.RG
