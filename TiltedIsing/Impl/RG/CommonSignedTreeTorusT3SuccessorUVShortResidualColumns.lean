-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortPatchChange
import Mathlib.Tactic

/-! # Absolute mass of the grouped short residual columns -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

/-- Price the sum of the norms of the original BBF residual first changes.
Each changed column is integrated as a cofactor on the original forest cube.
Any subset of retained columns has the same bound. -/
theorem physicalT3_uvShortResidualChanges_mass_le_of_cofactorCaps
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2)
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (tree : Finset (ForestPair V)) (htree : tree ∈ wickSpanningTrees)
    (b w : Fin q → V) (hist : ContractionHistory q tree.toList.length)
    (C : Matrix (Fin q) (Fin q) ℂ) (x z : Fin q → HexCoord)
    {η detMass cap : ℝ} (hη : 0 ≤ η) (hdet : 0 ≤ detMass) (hcap : 0 ≤ cap) :
    let d := q - tree.toList.length
    let P : Matrix (Fin q) (Fin q) ℂ := fun i k => physicalVacuumNativeSiteImage S O j (x i) (z k) 0
    let mass (t : HexCoord) := firstIntegrationSpatialWeight η t *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j t‖
    Summable mass →
    (∀ a k : Fin d, HasSum (physicalVacuumNativeSiteImage S O j (x (contractionResidualBlack hist a))
      (z (contractionResidualWhite hist k))) (C (contractionResidualBlack hist a)
        (contractionResidualWhite hist k))) →
    (∀ a k : Fin d,
      let t := torusFirstStepModeCoordinates (x (contractionResidualBlack hist a)) -
        torusFirstStepModeCoordinates (z (contractionResidualWhite hist k))
      momentumNorm (t.1, t.2) ≤ vacuumTreeSystole T / 4) →
    (∀ a k : Fin d, ‖shellResidualMarkedColumn tree b w hist C P k (Pi.single a 1)‖ * detMass ≤ cap) →
    ∀ W : Finset (Fin d),
      (∑ k ∈ W, ‖shellResidualColumnIntegral tree b w hist C P k‖) *
        detMass ≤
      Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
        ((d : ℝ)^2 * cap * ∑' t, mass t) := by
  intro d P mass hmass himage hshort hcofactor W
  let row (a : Fin d × Fin d) :=
    (C (contractionResidualBlack hist a.1) (contractionResidualWhite hist a.2) -
      P (contractionResidualBlack hist a.1) (contractionResidualWhite hist a.2)) *
      shellResidualMarkedColumn tree b w hist C P a.2 (Pi.single a.1 1)
  obtain ⟨_, hbound⟩ := physicalT3_shortResidualPatch_mass_le_of_cofactorCaps
    S O j tree htree b w hist C x z hη hdet hcap hmass himage hshort hcofactor
  have hgroup (k : Fin d) :
      shellResidualColumnIntegral tree b w hist C P k = ∑ a : Fin d, row (a,k) := by
    exact shellResidualColumnIntegral_eq_sum_entries tree htree b w hist C P k
  calc
    _ ≤ ∑ k ∈ W, ∑ a : Fin d, ‖row (a,k)‖ * detMass := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      rw [hgroup, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) hdet
    _ = ∑ a ∈ (Finset.univ : Finset (Fin d)) ×ˢ W, ‖row a‖ * detMass := by
      rw [Finset.sum_product, Finset.sum_comm]
    _ ≤ _ := hbound ((Finset.univ : Finset (Fin d)) ×ˢ W)

end TiltedIsing.Impl.RG.Packet3
