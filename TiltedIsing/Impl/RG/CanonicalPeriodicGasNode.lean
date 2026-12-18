-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicUnionGeometry
public import TiltedIsing.Impl.RG.CanonicalMatchingSupport
public import TiltedIsing.Impl.RG.CanonicalGeometricBounds

/-! # Regrouping the periodic support gas by actual mixed coefficients

§4.1.1 [`sec:canonical-extension`]: an unrestricted available-support set gives exactly the
existing full periodic mixed coefficient, not an auxiliary gas weight.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG.CanonicalPeriodicGas
open TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos Set
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n Θ₁ Θ₂ : ℕ+}
local instance gasNodeSiteEq : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance gasNodeTileEq : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The unrestricted component-fiber sum is the actual periodic HMSOS
mixed coefficient `periodicHmsosCoefficient`. -/
theorem coefficient_univ_eq (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    coefficient φ β hR Set.univ P = periodicHmsosCoefficient β φ
      (historyBudget β) (historyLength β) (historyRadius β) hR P := by
  unfold coefficient periodicHmsosCoefficient periodicMixedCoefficient
  apply tsum_congr
  intro F
  simp only [Set.mem_univ,implies_true,and_true,summand_iff]

/-- The periodic constrained support gas regrouped into the actual
periodic mixed coefficients, §4.1.1 [`sec:canonical-extension`]. Pattern collections here
use disjoint tile sets; within the fixed reference this is equivalent
to disjoint triangle supports. -/
theorem periodicSupportGas_eq_mixedPatternGas
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) (hR : 2 ≤ historyRadius β) :
    hmsosSupportGas φ β Set.univ =
      ∑' G : DisjointPatternCollection (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂),
        ∏ P ∈ G.val, periodicHmsosCoefficient β φ
          (historyBudget β) (historyLength β) (historyRadius β) hR P := by
  rw [(mixedGas_grouping φ β hR Set.univ).2]
  apply tsum_congr
  intro G
  apply Finset.prod_congr rfl
  intro P hP
  exact coefficient_univ_eq φ β hR P

end
end TiltedIsing.Impl.RG.CanonicalPeriodicGas
