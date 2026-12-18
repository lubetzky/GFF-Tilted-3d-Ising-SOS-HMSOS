-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortSupportLine
import Mathlib.Tactic

/-! # Principal selected lines on the native short quartet carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The principal selected product at a short lower tuple is bounded by
the periodized positive line mass on the original quotient slots.
The same positive matrix works for every lift and choice of residual
column. This allows the existing native rooted counting to sum the
principal selected lines. -/
theorem UVNativeTupleHistory.principalSelected_enorm_le_of_latticeMass
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2)
    {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    {P : Fin (k+1) → TorusFirstTreesInput T J} (h : UVNativeTupleHistory P)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    (mass : HexCoord → ℝ) (hmass : Summable mass)
    (hM : ∀ z, ‖physicalVacuumNativeLatticeRow S.family S.member O j z‖ ≤ mass z) :
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords P)
    let role := firstTreeChoiceRole (fun t => (label t).2 != 0) h.1.val
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.1.property
    let w := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.1.property
    let principal := fun i l => physicalVacuumNativeSiteImage S O j
      (o (rgBerezinCoordinateIndex T i)) (o (rgBerezinCoordinateIndex T l)) 0
    let line := fun i l => (vacuumShortQuotientLine T mass
      (rgBerezinCoordinateIndex T i) (rgBerezinCoordinateIndex T l) : ℂ)
    ‖contractionCovarianceProduct (Matrix.submatrix principal b w) h.2.2.val‖ₑ ≤
      h.selectedMass 0 line := by
  intro label role b w principal line
  have hpos (z : HexCoord) : 0 ≤ mass z := (norm_nonneg _).trans (hM z)
  have hline (i l : Fin (Fintype.card X[T])) : ‖principal i l‖ ≤ ‖line i l‖ := by
    let I := rgBerezinCoordinateIndex T
    let d := torusFirstStepModeCoordinates (o (I i)) - torusFirstStepModeCoordinates (o (I l))
    let Γ := torusFirstStepModePeriodLattice T
    have hs : Summable (fun γ : Γ => mass (d + γ.val)) :=
      hmass.comp_injective (fun _ _ he => Subtype.ext (add_left_cancel he))
    have hq : vacuumShortQuotientLine T mass (I i) (I l) = ∑' γ : Γ, mass (d + γ.val) :=
      vacuumShortQuotientLine_eq_of_positions T mass _ _ _ _ (ho _) (ho _)
    calc
      ‖principal i l‖ = ‖physicalVacuumNativeLatticeRow S.family S.member O j d‖ := by
        dsimp only [principal]
        rw [physicalVacuumNativeSiteImage_norm_eq]
        simp only [AddSubgroup.coe_zero, add_zero, d, I]
      _ ≤ mass d := hM d
      _ ≤ ∑' γ : Γ, mass (d + γ.val) := by
        simpa only [AddSubgroup.coe_zero, add_zero] using hs.le_tsum 0 (fun γ _ => hpos _)
      _ = ‖line i l‖ := by
        change _ = ‖(vacuumShortQuotientLine T mass (I i) (I l) : ℂ)‖
        rw [hq, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => hpos _)]
  have hsym : h.selectedMass 0 line = ‖contractionCovarianceProduct
      (Matrix.submatrix line b w) h.2.2.val‖ₑ := by
    simp only [selectedMass, firstIntegrationSpatialWeight, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul]
    rfl
  rw [hsym, ← ofReal_norm, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines,
    torusFirstStep_contractionCovarianceProduct_eq_selectedLines, norm_prod, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hline _ _)

end TiltedIsing.Impl.RG.Packet3
