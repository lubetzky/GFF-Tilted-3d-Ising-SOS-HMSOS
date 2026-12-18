-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortSupportLine
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeSlots
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTuplePatch
import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedLineBudget
import Mathlib.Tactic

/-! # Rooted support products for the short line majorant -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped ENNReal

/-- Replace the fibre majorant of a line between lifted fast slots by
the same majorant on the original torus slot labels. -/
theorem VacuumRegularAllocatedHistory.shortLineMajorant_eq_quotient
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E}
    (a : VacuumRegularAllocatedHistory D T (k := k+1) e) (u : a.Lifts hT) (mass : HexCoord → ℝ) :
    let i := a.outer
    let word := physicalTorusOuterWords i.1
    let slots := firstTreeInputSlotEnum word
    let label := firstTreeInputSlotLabel word
    let x := vacuumRegularReferenceSlot a (vacuumRegularLiftReference D T hT e a.1 a.2.1)
    let pos (q : Fin (Fintype.card (FirstTreeInputSlot word))) := x q + (u.val.1 (slots q).1).val
    let site (q : Fin (Fintype.card (FirstTreeInputSlot word))) := rgBerezinCoordinateIndex T (label q).1
    ∀ b w, vacuumShortLineMajorant (torusFirstStepModePeriodLattice T) mass
        (torusFirstStepModeCoordinates (pos b) - torusFirstStepModeCoordinates (pos w)) =
      vacuumShortQuotientLine T mass (site b) (site w) := by
  intro i word slots label x pos site b w
  let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
  have hx (q : Fin (Fintype.card (FirstTreeInputSlot word))) :
      (pos q : HexCoord ⧸ rgPeriodLattice T.basis) = site q :=
    (((physicalVacuumHistory_exists_translatableSlotLift (fun _ => 1)
      i R.endpoint R.embedded R.projects).choose_spec u.val.1).1 q).1
  exact (vacuumShortQuotientLine_eq_of_positions T mass _ _ _ _ (hx b) (hx w)).symm

/-- The positive short covariance on the original fast slots is
dominated by the support edge weight. Thus the marked line and the
ordinary lines have the same rooted counting measure. -/
theorem vacuumShort_orientedEndpointWeight_le_support
    {T : RGTorusShape} {n : ℕ} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (q : Fin (k+1) → TorusFirstTreesInput T J)
    (mass : HexCoord → ℝ) (hm : ∀ d, 0 ≤ mass d) :
    let word := physicalTorusOuterWords q
    let slots := firstTreeInputWordFamily word
    let label := firstTreeInputSlotLabel word
    ∀ (B W : Fin n ↪ Fin (Fintype.card (FirstTreeInputSlot word))) (u v : Fin (k+1)),
      let x t := rgBerezinCoordinateIndex T (label t).1
      let L : Matrix (Fin n) (Fin n) ℂ := fun i j =>
        (vacuumShortQuotientLine T mass (x (B i)) (x (W j)) : ℂ)
      firstTreeOrientedEndpointWeight (slots.owner ∘ B) (slots.owner ∘ W) L u v ≤
        firstTreeSupportEdge (vacuumShortSupportLine T mass)
          (torusFirstTreesInputSupport (q u)) (torusFirstTreesInputSupport (q v)) := by
  intro word slots label B W u v x L
  let Y t : QuotientHexVertex (rgPeriodLattice T.basis) := (x t, decide ((label t).2 = 0))
  obtain ⟨hinj,hmem⟩ := vacuumTorus_nativeSlot_injective_and_mem q
  apply firstTreeOrientedEndpointWeight_le (slots.owner ∘ B) (slots.owner ∘ W) L (Y ∘ B) (Y ∘ W)
    (fun u => torusFirstTreesInputSupport (q u)) (vacuumShortSupportLine T mass)
    (hinj.comp B.injective) (hinj.comp W.injective) (fun i => hmem (B i)) (fun j => hmem (W j)) _ u v
  intro i j
  unfold vacuumShortSupportLine
  apply ENNReal.ofReal_le_ofReal
  have h₀ (p r : HexCoord ⧸ rgPeriodLattice T.basis) : 0 ≤ vacuumShortQuotientLine T mass p r :=
    tsum_nonneg (fun γ => hm _)
  have he : ‖L i j‖ = vacuumShortQuotientLine T mass (x (B i)) (x (W j)) := by
    unfold L
    rw [Complex.norm_real, Real.norm_of_nonneg (h₀ _ _)]
  rw [he]
  exact le_add_of_nonneg_right (h₀ _ _)

/-- Sum a pointwise short-line product estimate over the original
vacuum histories. Only the positive line matrix enters the tree
count. The factor multiplying the product can include the short
winding factor, the two factorials and the endpoint costs. -/
theorem vacuumShort_historyMass_le_supportProducts
    {X : Type*} {n k : ℕ} (a : GaussianOccurrenceFamily (Fin (k+1)) n)
    (colour : Fin n → Bool) (L : Matrix (Fin n) (Fin n) ℂ)
    (support : Fin (k+1) → Finset X) (line : X → X → ℝ≥0∞)
    (hsymm : ∀ x y, line x y = line y x)
    (i₀ : TorusFirstStepBBFCoordinateIndex (d := 0) a colour) (c : ℝ) (hc : 0 ≤ c)
    (row : TorusFirstStepBBFCoordinateIndex (d := 0) a colour → ℝ)
    (hrow : ∀ i, let role := firstTreeChoiceRole colour i.1.val
      let B := firstTreeRoleBlackSlot role i.1.property
      let W := firstTreeRoleWhiteSlot role i.1.property
      row i ≤ c * ‖contractionCovarianceProduct (L.submatrix B W) i.2.2.1.val‖) :
    let role := firstTreeChoiceRole colour i₀.1.val
    let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role i₀.1.property)
    let B := firstTreeRoleBlackSlot role i₀.1.property
    let W := firstTreeRoleWhiteSlot role i₀.1.property
    let L' := L.submatrix B W
    (∀ u v, firstTreeOrientedEndpointWeight f.blackVertex f.whiteVertex L' u v ≤
      firstTreeSupportEdge line (support u) (support v)) →
    ENNReal.ofReal (∑' i, row i) ≤ ENNReal.ofReal c *
      ∑ S : {S : Finset (ForestPair (Fin (k+1))) // S ∈ wickSpanningTrees},
        ∏ j : Fin k, firstTreeSupportEdge (fun x y => 2*line x y)
          (support (firstTreeLabelledParent S j)) (support j.succ) := by
  classical
  intro role f B W L' hline
  let I := TorusFirstStepBBFChoice colour
  let J (P : I) :=
    Σ S : {S : Finset (ForestPair (Fin (k+1))) // S ∈ wickSpanningTrees},
      let role := firstTreeChoiceRole colour P.val
      let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role P.property)
      {h // h ∈ compatibleContractionHistories S.val.toList f.blackVertex f.whiteVertex} ×
        (Fin (firstTreeRoleCount role .external) → Fin (2 * 0))
  have hchoice (P : I) (j : J P) : P = i₀.1 := by
    apply Subtype.ext
    exact (vacuumPlanar_bbfVacuumChoice_eq_univ (⟨P,j⟩ :
      TorusFirstStepBBFCoordinateIndex (d := 0) a colour)).trans
      (vacuumPlanar_bbfVacuumChoice_eq_univ i₀).symm
  let T := wickSpanningTrees (V := Fin (k+1))
  let H (S : Finset (ForestPair (Fin (k+1)))) :=
    compatibleContractionHistories S.toList f.blackVertex f.whiteVertex
  let ext := i₀.2.2.2
  have he (x : Fin (firstTreeRoleCount role .external) → Fin (2 * 0)) : x = ext := by
    funext j
    exact Fin.elim0 (ext j)
  let core (S : Finset (ForestPair (Fin (k+1)))) (h : ContractionHistory
      (firstTreeRoleCount role .fastBlack) S.toList.length) := c * ‖contractionCovarianceProduct L' h‖
  let term (j : Σ S : T, H S.val × (Fin (firstTreeRoleCount role .external) → Fin (2 * 0))) :=
    c * ‖contractionCovarianceProduct L' j.2.1.val‖
  have hs : (∑' i, row i) ≤ c * firstTreeEndpointSum f.blackVertex f.whiteVertex L' := by
    rw [tsum_fintype, sum_sigma_eq_vacuum_fibre i₀.1 hchoice row]
    calc
      _ ≤ ∑ j : J i₀.1, term j := Finset.sum_le_sum fun j _ => hrow ⟨i₀.1,j⟩
      _ = ∑ S ∈ T, ∑ h ∈ H S, core S h :=
        sum_vacuum_trees (T := T) (H := H) ext he core term (fun _ _ => rfl)
      _ ≤ _ := by
        unfold core firstTreeEndpointSum
        simp only [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hc
        exact Finset.sum_le_sum fun S _ => firstTreeHistoryNormSum_le S.toList f.blackVertex f.whiteVertex L'
  apply (ENNReal.ofReal_le_ofReal hs).trans
  rw [ENNReal.ofReal_mul hc]
  exact mul_le_mul_of_nonneg_left
    (torusFirstStep_endpointSum_le_supportProducts_of_orientedBound
      f.blackVertex f.whiteVertex L' support line hsymm hline) bot_le

end TiltedIsing.Impl.RG.Packet3

