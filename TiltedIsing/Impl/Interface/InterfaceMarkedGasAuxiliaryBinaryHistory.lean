-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryLowerAssembly
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestrictedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty

/-! # Admissible binary reassembly on the matching cylinder

Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]. The actual histories can be combined
stage by stage when their expanded reference windows are disjoint.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S
local notation "T" => auxiliaryUnionIntermediate X Y h
local notation "R" => auxiliaryUnionFinal X Y h hS
local notation "GO" => (X.history.lower.outerDefects ∪ Y.history.lower.outerDefects)
local notation "GI" => auxiliaryUnionInnerFamily X Y h hS
local notation "N₀" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0
local notation "N₁" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1

/-- All inner states of the union retain the prescribed tests in their sorting frame. -/
theorem auxiliaryUnionInnerFamily_rotated_noBubble (hN : N₁ ≠ 0)
    (d : CylAxisDefect Pₛ 1 T) (hd : d ∈ GI) :
    PlaneNoBubble (axisRotatedConfig 1 d.configuration) := by
  have hT := auxiliaryUnionIntermediate_valid X Y h hS
  rcases (auxiliaryUnionInnerFamily_mem_iff X Y h hS hN d).mp hd with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · change PlaneNoBubble (axisRotatedConfig 1 (cylSingleRebase a.val T))
    rw [auxiliaryUnionIntermediate_swap X Y h]
    exact cylSingleRebase_rotated_noBubble_of_neighborhood_eq a.val
      ((X.innerStep.2 hN).2.2 a.val a.2) (auxiliaryUnionIntermediate_orders Y X h.symm).1
      ((auxiliaryUnionIntermediate_valid Y X h.symm hS).2.2 hN)
      (auxiliaryOuterUnion_intermediate_eq_at_innerCollar Y X h.symm a)
  · exact cylSingleRebase_rotated_noBubble_of_neighborhood_eq b.val
      ((Y.innerStep.2 hN).2.2 b.val b.2) (auxiliaryUnionIntermediate_orders X Y h).1
      (hT.2.2 hN) (auxiliaryOuterUnion_intermediate_eq_at_innerCollar X Y h b)

/-- The actual binary union of the first two inverse sorts. -/
def auxiliaryUnionTwoStepHistory : CylTwoStepHistory Pₛ ref (auxiliaryReference_isMonotone S) where
  outerDefects := GO
  outerSupportsNonempty := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · exact X.history.lower.outerSupportsNonempty d hd
    · exact Y.history.lower.outerSupportsNonempty d hd
  outerSeparated := auxiliaryOuterFamily_union_separated X Y h
  intermediate := T
  intermediatePeriodic := (auxiliaryUnionIntermediate_valid X Y h hS).1
  intermediateHmsos := (auxiliaryUnionIntermediate_valid X Y h hS).2.1
  intermediateIsPatch := rfl
  outerTetris := by
    by_cases hn : N₀ ≠ 0
    · exact Or.inl ((auxiliaryUnionIntermediate_sorting X Y h).1 hn)
    · exact Or.inr ((auxiliaryUnionIntermediate_sorting X Y h).2 (not_ne_iff.mp hn))
  innerDefects := GI
  innerSupportsNonempty := by
    intro d hd
    by_cases hn : N₁ ≠ 0
    · rcases (auxiliaryUnionInnerFamily_mem_iff X Y h hS hn d).mp hd with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact X.history.lower.innerSupportsNonempty a.val a.2
      · exact Y.history.lower.innerSupportsNonempty b.val b.2
    · rw [auxiliaryUnionInnerFamily, dite_eq_right hn] at hd
      exact (Finset.notMem_empty _ hd).elim
  innerSeparated := auxiliaryUnionInnerFamily_separated X Y h hS
  finalSurface := R
  finalPeriodic := (auxiliaryUnionFinal_valid X Y h hS).1
  finalSos := (auxiliaryUnionFinal_valid X Y h hS).2
  finalIsPatch := rfl
  innerTetris := by
    by_cases hn : N₁ ≠ 0
    · exact Or.inl ((auxiliaryUnionFinal_sorting X Y h hS).1 hn)
    · exact Or.inr ((auxiliaryUnionFinal_sorting X Y h hS).2 (not_ne_iff.mp hn))

/-- The vertical sorting map fixes the assembled lower output. -/
theorem auxiliaryUnionFinal_tetris_self : tetris 2 R = R :=
  tetris_eq_self_of_antitone 2 R
    (hasFiberEndsTwo_iff.mpr (auxiliaryUnionFinal_valid X Y h hS).1.2)
    (auxiliaryUnionFinal_valid X Y h hS).2

/-- A state of the second history rebases as an actual vertical state over the merged graph. -/
def auxiliaryUnionVerticalDefectRight (d : ↥Y.history.verticalDefects) :
    CylAxisDefect Pₛ 2 R :=
  cylRebasedDefect d.val (auxiliaryUnionFinal_valid X Y h hS).1.1
    (auxiliaryUnionFinal_tetris_self X Y h hS)
    (fun c hc => auxiliaryUnionFinal_eq_at_verticalCollar X Y h hS d c
      (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist])))
    (cylSingleRebase_vertical_noBubble
      (isGraphConfiguration_of_antitone2_ends (auxiliaryUnionFinal_valid X Y h hS).2
        (auxiliaryUnionFinal_valid X Y h hS).1.2)
      (auxiliaryUnionFinal_valid X Y h hS).1.2
      (auxiliaryUnionFinal_eq_at_verticalCollar X Y h hS d))

/-- A state of the first history rebases as an actual vertical state over the merged graph. -/
def auxiliaryUnionVerticalDefectLeft (d : ↥X.history.verticalDefects) :
    CylAxisDefect Pₛ 2 R :=
  cylRebasedDefect d.val (auxiliaryUnionFinal_valid X Y h hS).1.1
    (auxiliaryUnionFinal_tetris_self X Y h hS)
    (fun c hc => (congrFun (auxiliaryUnionFinal_swap X Y h hS) c).trans
      (auxiliaryUnionFinal_eq_at_verticalCollar Y X h.symm hS d c
        (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))))
    (by
      rw [auxiliaryUnionFinal_swap X Y h hS]
      exact (auxiliaryUnionVerticalDefectRight Y X h.symm hS d).periodicBubbleFree.2)

/-- The combined vertical family over the union of the two lower histories. -/
def auxiliaryUnionVerticalFamily : Finset (CylAxisDefect Pₛ 2 R) :=
  cylRebasedFamily X.history.verticalDefects (auxiliaryUnionVerticalDefectLeft X Y h hS) ∪
  cylRebasedFamily Y.history.verticalDefects (auxiliaryUnionVerticalDefectRight X Y h hS)

theorem auxiliaryUnionVerticalFamily_separated :
    CylAxisDefectFamilySeparated (auxiliaryUnionVerticalFamily X Y h hS) := by
  let f := auxiliaryUnionVerticalDefectLeft X Y h hS
  let g := auxiliaryUnionVerticalDefectRight X Y h hS
  intro a ha b hb hab x hx y hy
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · exact cylRebasedFamily_separated_of_support_eq f (fun _ => rfl)
      X.history.verticalSeparated a ha b hb hab x hx y hy
  · obtain ⟨d, rfl⟩ := (cylRebasedFamily_mem_iff f _).mp ha
    obtain ⟨e, rfl⟩ := (cylRebasedFamily_mem_iff g _).mp hb
    exact auxiliaryVerticalSupports_cross_separated X Y h hS d e x y hx hy
  · obtain ⟨d, rfl⟩ := (cylRebasedFamily_mem_iff g _).mp ha
    obtain ⟨e, rfl⟩ := (cylRebasedFamily_mem_iff f _).mp hb
    exact auxiliaryVerticalSupports_cross_separated Y X h.symm hS d e x y hx hy
  · exact cylRebasedFamily_separated_of_support_eq g (fun _ => rfl)
      Y.history.verticalSeparated a ha b hb hab x hx y hy

/-- The reconstructed union interface of the two histories. -/
def auxiliaryUnionInterface : Cube → Bool :=
  combineCylAxisDefectFamily Pₛ 2 R (auxiliaryUnionVerticalFamily X Y h hS)
    (auxiliaryUnionVerticalFamily_separated X Y h hS)

/-- Combining the two vertical patches passes the actual cylinder end tests. -/
theorem auxiliaryUnionInterface_admissible : CylInterface Pₛ (auxiliaryUnionInterface X Y h hS) := by
  have hv := auxiliaryUnionFinal_valid X Y h hS
  have he : HasVerticalEnds (auxiliaryUnionInterface X Y h hS) :=
    cylCombine_verticalEnds hv.1.2 _ _
  unfold auxiliaryUnionInterface at he ⊢
  rw [← auxiliaryRebase_sameReference] at he ⊢
  exact ⟨cylRebase_periodic_of_periodic _ _ hv.1.1,
    cylVerticalRebase_planeNoBubble _ _
      (isGraphConfiguration_of_antitone2_ends hv.2 hv.1.2) he (fun _ _ _ _ => rfl)⟩

/-- Two active auxiliary histories on the same matching, with disjoint expanded
windows, can be inserted together as one admissible three-stage history.

Statement for binary insertion at Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
The sector `S` is arbitrary with active vertical direction `hS`.
The two actual histories `X` and `Y` have disjoint expanded windows by
`h`. The output `AuxiliaryInterfaceHistory S` uses their original first
states and their rebased second and third states, with all active and
inactive inverse-sorting tests on the matching cylinder.
-/
def auxiliaryUnionHistory : AuxiliaryInterfaceHistory S where
  history :=
    { lower := auxiliaryUnionTwoStepHistory X Y h hS
      verticalDefects := auxiliaryUnionVerticalFamily X Y h hS
      verticalNonempty := by
        intro d hd
        rcases Finset.mem_union.mp hd with hd | hd
        · obtain ⟨a, rfl⟩ := (cylRebasedFamily_mem_iff _ _).mp hd
          exact X.history.verticalNonempty a.val a.2
        · obtain ⟨b, rfl⟩ := (cylRebasedFamily_mem_iff _ _).mp hd
          exact Y.history.verticalNonempty b.val b.2
      verticalSeparated := auxiliaryUnionVerticalFamily_separated X Y h hS
      interface := auxiliaryUnionInterface X Y h hS
      interfaceAdmissible := auxiliaryUnionInterface_admissible X Y h hS
      interfaceIsPatch := rfl
      verticalTetris := by
        change tetris 2 (auxiliaryUnionInterface X Y h hS) = R
        unfold auxiliaryUnionInterface
        rw [← auxiliaryRebase_sameReference]
        exact cylRebase_tetris_of_support_eq _ (auxiliaryUnionFinal_tetris_self X Y h hS)
          (fun _ _ _ _ => rfl) }
  outerStep := ⟨(auxiliaryUnionIntermediate_sorting X Y h).2, fun hn =>
    ⟨(auxiliaryUnionIntermediate_sorting X Y h).1 hn, fun d hd => by
      rcases Finset.mem_union.mp hd with hd | hd
      · exact (X.outerStep.2 hn).2 d hd
      · exact (Y.outerStep.2 hn).2 d hd⟩⟩
  innerStep := ⟨(auxiliaryUnionFinal_sorting X Y h hS).2, fun hn =>
    ⟨(auxiliaryUnionFinal_sorting X Y h hS).1 hn,
      (auxiliaryUnionIntermediate_valid X Y h hS).2.2 hn,
      auxiliaryUnionInnerFamily_rotated_noBubble X Y h hS hn⟩⟩
  verticalIdentityOfInactive := fun hn => (hS.ne' hn).elim

end
end TiltedIsing.Impl.Interface
