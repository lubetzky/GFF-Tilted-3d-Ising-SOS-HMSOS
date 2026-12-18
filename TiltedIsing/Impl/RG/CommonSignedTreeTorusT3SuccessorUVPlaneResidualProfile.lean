-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneIncidentResidual
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import Mathlib.Tactic

/-! # Transfer of the plane incident history bound to the outgoing pin -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal

/-- The labelled external occurrence of a collected plane history. -/
@[expose] noncomputable def uvPlaneHistorySourceSlot (P : TorusFirstTreesPlanarInput) {k : ℕ}
    (h : PlaneUnaryHistoryAt P k) (i : Fin k) : HexVertex :=
  let label := firstTreeInputSlotLabel (vacuumBarePlanarWords (fun _ : Fin 1 => P))
  let role := firstTreeChoiceRole (fun l => !(label l).2) h.val.1.val
  label (firstTreeRoleExternalSlot role h.val.1.property
    (Fin.cast h.property.1.symm i))

/-- The pin can be transferred through any labelled emitted occurrence.
Its primitive source vertex belongs to the support used in the incident cap. -/
theorem uvPlaneHistorySourceSlot_mem (P : TorusFirstTreesPlanarInput) {k : ℕ}
    (h : PlaneUnaryHistoryAt P k) (i : Fin k) :
    uvPlaneHistorySourceSlot P h i ∈ P.support :=
  (vacuumPlanar_bareWords_mem_iff_support (fun _ : Fin 1 => P) 0
    (uvPlaneHistorySourceSlot P h i)).mp (List.get_mem _ _)

private theorem planeUnaryHistoryAt_tsum_le_degreeSum
    (P : TorusFirstTreesPlanarInput)
    (mass : (k : ℕ) → PlaneUnaryHistoryAt P k → ℝ≥0∞) (k : ℕ) :
    (∑' h, mass k h) ≤
      ∑ j ∈ Finset.range (2 * P.edges.card + 1), ∑ h, mass j h := by
  classical
  rw [tsum_fintype (L := SummationFilter.unconditional (PlaneUnaryHistoryAt P k))]
  by_cases hk : k ∈ Finset.range (2 * P.edges.card + 1)
  · exact Finset.single_le_sum
      (f := fun j => ∑ h : PlaneUnaryHistoryAt P j, mass j h) (fun _ _ => bot_le) hk
  · have hlt : 2 * P.edges.card < k := by
      rw [Finset.mem_range] at hk
      omega
    have hc : Fintype.card (PlaneUnaryHistoryAt P k) = 0 :=
      Nat.eq_zero_of_le_zero ((planeUnaryHistoryAt_card_le P k).trans_eq
        (Nat.choose_eq_zero_of_lt hlt))
    letI : IsEmpty (PlaneUnaryHistoryAt P k) := Fintype.card_eq_zero_iff.mp hc
    simp

/-- A finite-degree slice of the incident sum, with a specified labelled
slot carried through an outgoing profile. The primitive support length
uses a separate size reserve. The profile is summed once over plane
positions, even when the selected occurrence varies with the history. -/
theorem uvUnaryPlane_residualProfile_le_of_incidentBudget
    {k : ℕ} (mass : (P : TorusFirstTreesPlanarInput) →
      (j : ℕ) → PlaneUnaryHistoryAt P j → ℝ≥0∞)
    (slot : ∀ P, PlaneUnaryHistoryAt P k → Fin k)
    (activity : TorusFirstTreesPlanarInput → ℝ≥0∞)
    {s sMax a δ : ℝ} (hs : 0 ≤ s) (hMax : s ≤ sMax) (ha : 0 ≤ a) (hδ : 0 < δ)
    (B : ℝ≥0∞) (g : HexVertex → ℝ≥0∞)
    (hsite : ∀ x : HexVertex, (∑' P : TorusFirstTreesPlanarInput, if x ∈ P.support then
      ENNReal.ofReal (Real.exp (δ * (P.edges.card : ℝ))) * activity P else 0) ≤ B)
    (hinc : ∀ P, (∑ j ∈ Finset.range (2 * P.edges.card + 1), ∑ h, mass P j h) ≤ activity P) :
    (∑' h : Σ P, PlaneUnaryHistoryAt P k,
      (ENNReal.ofReal (Real.exp (a * Real.sqrt (s * vacuumInputConnectingLength h.1))) *
        mass h.1 k h.2) * g (uvPlaneHistorySourceSlot h.1 h.2 (slot h.1 h.2))) ≤
      (ENNReal.ofReal (Real.exp (a^2 * sMax / (2*δ))) * B) * ∑' x, g x := by
  classical
  let C := ENNReal.ofReal (Real.exp (a^2 * sMax / (2*δ)))
  let reserve (P : TorusFirstTreesPlanarInput) :=
    ENNReal.ofReal (Real.exp (δ * (P.edges.card : ℝ)))
  let W (P : TorusFirstTreesPlanarInput) :=
    ENNReal.ofReal (Real.exp (a * Real.sqrt (s * vacuumInputConnectingLength P)))
  refine physicalT3_uvRootProfile_le_of_inputActivity
    (fun h : Σ P, PlaneUnaryHistoryAt P k => h.1)
    (fun h => uvPlaneHistorySourceSlot h.1 h.2 (slot h.1 h.2))
    TorusFirstTreesPlanarInput.support (fun h => W h.1 * mass h.1 k h.2)
    (fun P => C * (reserve P * activity P)) g (C * B)
    (fun h => uvPlaneHistorySourceSlot_mem h.1 h.2 _) ?_ ?_
  · intro P
    let e : PlaneUnaryHistoryAt P k ≃ {h : Σ P, PlaneUnaryHistoryAt P k // h.1 = P} :=
      { toFun := fun h => ⟨⟨P,h⟩,rfl⟩
        invFun := fun h => h.property ▸ h.val.2
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨⟨p,h⟩,rfl⟩; rfl }
    rw [← e.tsum_eq]
    change (∑' h, W P * mass P k h) ≤ _
    rw [ENNReal.tsum_mul_left, ← mul_assoc]
    refine mul_le_mul' ?_ ((planeUnaryHistoryAt_tsum_le_degreeSum P (mass P) k).trans (hinc P))
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (vacuumInputConnectingLength_exp_le_of_sizeReserve P hs hMax ha hδ)
  · intro x
    calc
      _ = C * ∑' P : TorusFirstTreesPlanarInput, if x ∈ P.support then
          reserve P * activity P else 0 := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro P
        split_ifs <;> simp
      _ ≤ C * B := mul_le_mul_of_nonneg_left (hsite x) bot_le

/-- For a spatial profile, summing the pulled-back profile over the
support vertices uses its lattice mass once per vertex colour. -/
theorem uvUnaryPlane_outgoingProfile_tsum (pin : Pt) (g : Pt → ℝ≥0∞) :
    (∑' x : HexVertex, g (torusFirstStepModeCoordinates x.1 - pin)) = 2 * ∑' z, g z := by
  change (∑' x : HexCoord × Bool, g (torusFirstStepModeCoordinates x.1 - pin)) = _
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype (L := SummationFilter.unconditional Bool), Finset.sum_const,
    Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat, ← ENNReal.tsum_mul_left]
  exact (torusFirstStepModeCoordinates.toEquiv.trans (Equiv.subRight pin)).tsum_eq
    (fun z => 2 * g z)

end TiltedIsing.Impl.RG.Packet3
