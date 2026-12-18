-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChoiceTreeBudget
public import TiltedIsing.Impl.RG.FirstNodePatchForms
import Mathlib.Tactic

/-! # Summed Gram and exterior costs in the ultraviolet comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal

/-- Sum the numerical majorants of the canonical ultraviolet comparison
over balanced choices and compatible histories. The residual Gram costs
for the two colours and the physical exterior costs match the independent
slot budgets (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingCanonicalChoice_gramAndExteriorBudget_le_supportTrees
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {m : ℕ} (p : Fin (m + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (cut : TorusFirstStepCutoff) (cD c₀ Cg rB rW : ℝ)
    (hrB : 0 ≤ rB) (hrW : 0 ≤ rW) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let colour j := (label j).2
    let Γ := torusFirstStepModePeriodLattice T
    let support v := (firstTreePatchSupport (patch v)).image (quotientHex Γ)
    let edge := lastMode_movingVacuumSupportEdge D Γ
    let R := Real.sqrt (1 + c₀ ^ 2)
    let B (i : Σ v, Fin (n v)) :=
      if (patch i.1).IsWhiteInterior i.2 then 1 else max 1 (max (3 * C.ordinaryMass) Cg / c₀)
    let leg (i : FirstTreePatchLabel n) := Real.exp (2 * cD) *
      (if i.2 then
        firstNodeWhiteExternalCost cut.cutoff.weights cut.profile.toFun cut.cutoff.d.1 (2 * cD) rW
      else firstNodeBlackExternalCost (patch i.1.1) cut.cutoff.weights cut.profile.toFun
        cut.cutoff.d.1 (2 * cD) rB i.1.2)
    let fast j := if colour j then R else B (label j).1
    let exterior j := leg (label j)
    let budget (P : {P : Finset (Fin (Fintype.card (FirstTreeInputSlot words))) //
        firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite =
          firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack}) :=
      let role := firstTreeChoiceRole colour P.val
      let q := firstTreeRoleCount role .fastBlack
      let b := firstTreeRoleBlackSlot role P.property
      let w := firstTreeRoleWhiteSlot role P.property
      let e := firstTreeRoleExternalSlot role P.property
      let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
        (firstTreeBalancedRoleEnum role P.property)
      let row i := (label (b i)).1
      let col j := (label (w j)).1
      let mass i j := ∑' γ : Γ,
        let z := firstBalanceBlackCentre (patch (col j).1) (col j).2 -
          torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) + γ.val
        firstIntegrationTreeSpatialWeight C.rowExponent z * D.envelope z
      ∑ S ∈ wickSpanningTrees (V := Fin (m + 1)),
        ∑ h ∈ compatibleContractionHistories S.toList f.blackVertex f.whiteVertex,
          (∏ i : Fin S.toList.length, mass
            ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
            ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))) *
          (((∏ _ : Fin (q - S.toList.length), R) *
              ∏ i, B (col (contractionResidualWhite h i))) * ∏ i, exterior (e i))
    ENNReal.ofReal (∑ P, budget P) ≤
      ENNReal.ofReal (∏ i, (fast i + exterior i)) *
        ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin m, firstTreeSupportEdge (fun x y => 2 * edge x y)
            (support (firstTreeLabelledParent S j)) (support j.succ) := by
  intro n patch words label colour Γ support edge R B leg fast exterior budget
  have hR : 1 ≤ R := (Real.le_sqrt zero_le_one (by positivity)).mpr (by nlinarith [sq_nonneg c₀])
  have hB (i : Σ v, Fin (n v)) : 1 ≤ B i := by
    unfold B
    split
    · exact le_rfl
    · exact le_max_left _ _
  have hf j : 1 ≤ fast j := by
    unfold fast
    split
    · exact hR
    · exact hB _
  have he j : 0 ≤ exterior j := by
    change 0 ≤ leg (label j)
    unfold leg
    apply mul_nonneg (Real.exp_nonneg _)
    split
    · exact firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hrW
    · exact firstNodeBlackExternalCost_nonneg _ _ _ _ _ _ hrB _
  have hcompare := lastMode_movingCanonicalChoice_budget_le_supportTrees T L M p hi D fast exterior hf he
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hcompare
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro P _
  let role := firstTreeChoiceRole colour P.val
  let b := firstTreeRoleBlackSlot role P.property
  let w := firstTreeRoleWhiteSlot role P.property
  have hb (i) : fast (b i) = R := by
    have hcolour : colour (b i) = true :=
      firstTreeChoiceRole_black_colour _ _ _ (firstTreeRoleBlackSlot_role role P.property i)
    exact ite_eq_left hcolour
  have hw (j) : fast (w j) = B (label (w j)).1 := by
    have hcolour : colour (w j) = false :=
      firstTreeChoiceRole_white_colour _ _ _ (firstTreeRoleWhiteSlot_role role P.property j)
    change (if colour (w j) then R else B (label (w j)).1) = _
    rw [hcolour]
    rfl
  unfold budget
  dsimp only
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro h _
  change _ * (((∏ _ : Fin (_ - S.toList.length), R) *
      ∏ i, B (label (w (contractionResidualWhite h i))).1) * _) =
    _ * (((∏ i, fast (b (contractionResidualBlack h i))) *
      ∏ i, fast (w (contractionResidualWhite h i))) * _)
  simp only [hb, hw]
  rfl

end TiltedIsing.Impl.Transfer
