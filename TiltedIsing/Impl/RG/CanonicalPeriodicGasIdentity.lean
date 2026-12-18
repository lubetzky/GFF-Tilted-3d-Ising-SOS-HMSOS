-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicGasEquivalence

/-! # Periodic pattern-gas regrouping

§4.1.1 [`sec:canonical-extension`]: retain the actual constrained periodic HMSOS activities
and the unique connected components of their enlarged-footprint graph.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG.CanonicalPeriodicGas
open TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos Set
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n Θ₁ Θ₂ : ℕ+}
local instance CanonicalPeriodicGasIdentitySiteEq : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance CanonicalPeriodicGasIdentityTileEq : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The compatible-support gas at Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`], with actual
HMSOS defect activities and any available-support restriction. This is
the defect-gas side supplied by polymer factorization. -/
def hmsosSupportGas (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (A : Set (Finset (TransverseTorus n Θ₁ Θ₂))) : ENNReal :=
  ∑' F : AvailableDefectFamily A, ∏ D ∈ F.val, periodicHmsosDefectActivity φ β D

/-- Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]: the canonical component
map is a weight-preserving bijection with disjoint-triangle-support
pattern collections decorated by their connected coefficient summands.
Consequently the source gas equals the product-coefficient expansion.
Availability can be arbitrary, so in particular it can be finite and
locally specified. -/
theorem mixedGas_grouping (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂))) :
    (∃ e : AvailableDefectFamily A ≃ MixedPatternDecoration φ β hR A,
      (∀ F, patternDecorationBlocks φ β hR A (e F) = mixedComponents φ β hR F.val) ∧
      (∀ F, (∏ D ∈ F.val, periodicHmsosDefectActivity φ β D) =
        ∏ P : ↥(e F).1.val, ∏ D ∈ ((e F).2 P).val, periodicHmsosDefectActivity φ β D)) ∧
    hmsosSupportGas φ β A =
      ∑' G : DisjointPatternCollection, ∏ P ∈ G.val, coefficient φ β hR A P := by
  refine ⟨⟨mixedGasEquiv φ β hR A,mixedGasEquiv_blocks φ β hR A,
    mixedGasEquiv_weight φ β hR A⟩,?_⟩
  let e := mixedGasEquiv φ β hR A
  calc
    hmsosSupportGas φ β A =
        ∑' d : MixedPatternDecoration φ β hR A,
          ∏ P : ↥d.1.val, ∏ D ∈ (d.2 P).val, periodicHmsosDefectActivity φ β D := by
      unfold hmsosSupportGas
      rw [← e.tsum_eq]
      exact tsum_congr (mixedGasEquiv_weight φ β hR A)
    _ = ∑' G : DisjointPatternCollection,
        ∑' f : (∀ P : ↥G.val, MixedSummandFiber φ β hR A P.val),
          ∏ P : ↥G.val, ∏ D ∈ (f P).val, periodicHmsosDefectActivity φ β D := by
      simpa only [MixedPatternDecoration] using
        (ENNReal.tsum_sigma (fun (G : DisjointPatternCollection)
          (f : ∀ P : ↥G.val, MixedSummandFiber φ β hR A P.val) =>
          ∏ P : ↥G.val, ∏ D ∈ (f P).val, periodicHmsosDefectActivity φ β D))
    _ = _ := by
      apply tsum_congr
      intro G
      rw [tsum_fintype]
      exact (mixedCoefficient_product_fibers φ β hR A G.val).symm

end
end TiltedIsing.Impl.RG.CanonicalPeriodicGas
