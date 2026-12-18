-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChoiceGramBudget
import Mathlib.Tactic

/-! # The signed history sum of a labelled ultraviolet input -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal

/-- Sum the signed all-output errors of the compatible histories and
balanced choices for one labelled ultraviolet tuple. The connected
support tree bounds their total mass using the same row, Gram and
exterior costs as the marked history comparison. The factor is common
to those histories (Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVLabelledHistorySum_le_of_selectedBudget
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
    let choice := {P : Finset (Fin (Fintype.card (FirstTreeInputSlot words))) //
        firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite =
          firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack}
    let role (P : choice) := firstTreeChoiceRole colour P.val
    let q (P : choice) := firstTreeRoleCount (role P) .fastBlack
    let black (P : choice) i := (label (firstTreeRoleBlackSlot (role P) P.property i)).1
    let white (P : choice) i := (label (firstTreeRoleWhiteSlot (role P) P.property i)).1
    let ext (P : choice) := firstTreeRoleExternalSlot (role P) P.property
    let occ (P : choice) := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum (role P) P.property)
    let histories (P : choice) (S : Finset (ForestPair (Fin (m + 1)))) :=
      compatibleContractionHistories S.toList (occ P).blackVertex (occ P).whiteVertex
    let line (P : choice) (i j : Fin (q P)) := ∑' γ : Γ,
      let z := firstBalanceBlackCentre (patch (white P j).1) (white P j).2 -
        torusFirstStepModeCoordinates (-(patch (black P i).1).white (black P i).2) + γ.val
      firstIntegrationTreeSpatialWeight C.rowExponent z * D.envelope z
    let mass (P : choice) (S : Finset (ForestPair (Fin (m + 1))))
        (h : ContractionHistory (q P) S.toList.length) :=
      (∏ i : Fin S.toList.length, line P
        ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
        ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))) *
      (((∏ _ : Fin (q P - S.toList.length), R) *
        ∏ i, B (white P (contractionResidualWhite h i))) * ∏ i, exterior (ext P i))
    ∀ {O : Type*} (outputs : Finset O) (weight : O → ℝ) (_ : ∀ U ∈ outputs, 0 ≤ weight U)
      (torus plane : ∀ (P : choice) (S : Finset (ForestPair (Fin (m + 1)))),
        ContractionHistory (q P) S.toList.length → O → ℂ)
      (factor : ℝ) (_ : 0 ≤ factor),
      (∀ P S, S ∈ wickSpanningTrees → ∀ h ∈ histories P S,
        (∑ U ∈ outputs, weight U * ‖torus P S h U - plane P S h U‖) ≤ factor * mass P S h) →
    ENNReal.ofReal (∑ U ∈ outputs, weight U *
      ‖(∑ P, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories P S, torus P S h U) -
        ∑ P, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories P S, plane P S h U‖) ≤
      ENNReal.ofReal factor * (ENNReal.ofReal (∏ i, (fast i + exterior i)) *
        ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin m, firstTreeSupportEdge (fun x y => 2 * edge x y)
            (support (firstTreeLabelledParent S j)) (support j.succ)) := by
  intro n patch words label colour Γ support edge R B leg fast exterior choice role q black white ext occ histories
    line mass O outputs weight hw torus plane factor hf hlocal
  have hmajor : (∑ U ∈ outputs, weight U *
      ‖(∑ P, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories P S, torus P S h U) -
        ∑ P, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories P S, plane P S h U‖) ≤
      factor * ∑ P, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories P S, mass P S h := by
    let error P S h U := weight U * ‖torus P S h U - plane P S h U‖
    calc
      _ ≤ ∑ U ∈ outputs, ∑ P, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories P S, error P S h U := by
        apply Finset.sum_le_sum
        intro U hU
        simp only [error, ← Finset.sum_sub_distrib, ← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (hw U hU)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
        exact norm_sum_le _ _
      _ = ∑ P, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories P S, ∑ U ∈ outputs, error P S h U := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro P _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun S _ => Finset.sum_comm
      _ ≤ _ := by
        simp only [Finset.mul_sum]
        exact Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun S hS =>
          Finset.sum_le_sum fun h hh => hlocal P S hS h hh
  refine (ENNReal.ofReal_le_ofReal hmajor).trans ?_
  rw [ENNReal.ofReal_mul hf]
  apply mul_le_mul_of_nonneg_left _ bot_le
  exact lastMode_movingCanonicalChoice_gramAndExteriorBudget_le_supportTrees
    T L M p hi D cut cD c₀ Cg rB rW hrB hrW

end TiltedIsing.Impl.Transfer

end
