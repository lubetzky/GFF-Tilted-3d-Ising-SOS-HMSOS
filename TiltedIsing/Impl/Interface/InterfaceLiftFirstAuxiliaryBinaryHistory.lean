-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryInsertion
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryHistory
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedCylLowerSum
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestrictedFaces
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryVerticalNeighborhood
import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicOuterBox

/-! # Binary assembly of histories with disjoint revised windows

Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]. The lower stages are
reconstructed in order, with original spin readout on retained collars.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

section Separation

private theorem cylSupports_separated_of_collars {Λ : Type} [AddCommGroup Λ]
    {P : Λ →+ Cube} {i : Fin 3} {A B : Set (CylAxisSquareTorus P i)} {Face : Type}
    {V W : Finset Face} (h : Disjoint V W) (f : Square → Face)
    (hA : ∀ v ∈ nbhd2 (cylAxisSupportLift P i A), f v ∈ V)
    (hB : ∀ v ∈ nbhd2 (cylAxisSupportLift P i B), f v ∈ W)
    (x y : CylAxisSquareTorus P i) (hx : x ∈ A) (hy : y ∈ B) :
    ¬ (x = y ∨ CylAxisQuotientSqStarAdj P i x y) := by
  intro ha
  obtain ⟨v, w, hv, hw, hadj⟩ :
      ∃ v w : Square, (QuotientAddGroup.mk v : CylAxisSquareTorus P i) = x ∧
        QuotientAddGroup.mk w = y ∧ (v = w ∨ SqStarAdj v w) := by
    rcases ha with rfl | ha
    · obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨v, v, hv, hv, Or.inl rfl⟩
    · obtain ⟨v, w, hv, hw, ha⟩ := ha
      exact ⟨v, w, hv, hw, Or.inr ha⟩
  have hvA : v ∈ cylAxisSupportLift P i A := by
    change QuotientAddGroup.mk v ∈ A
    rwa [hv]
  have hwB : w ∈ cylAxisSupportLift P i B := by
    change QuotientAddGroup.mk w ∈ B
    rwa [hw]
  have hd : sqStarDist v w ≤ 2 := by
    rcases hadj with rfl | hadj
    · simp [sqStarDist_eq_supDist]
    · rw [sqStarDist_eq_supDist, hadj.2]
      decide
  exact Finset.disjoint_left.mp h (hA v (mem_nbhd2_of_sqStarDist_le hvA (by
    simp [sqStarDist_eq_supDist]))) (hB v (mem_nbhd2_of_sqStarDist_le hwB hd))

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))

local notation "Pₛ" => auxiliaryPeriodMap S

include h in
/-- Actual inner states of separate auxiliary histories have nonincident quotient supports
whenever their histories' expanded footprints are disjoint. -/
theorem auxiliaryLiftFirstInnerSupports_cross_separated
    (a : CylHistoryInnerDefect X.history.lower) (b : CylHistoryInnerDefect Y.history.lower)
    (x y : CylAxisSquareTorus Pₛ 1) (hx : x ∈ a.val.support) (hy : y ∈ b.val.support) :
    ¬ (x = y ∨ CylAxisQuotientSqStarAdj Pₛ 1 x y) :=
  cylSupports_separated_of_collars h (fun v => cylOrientedFace Pₛ (auxiliaryInnerReferenceDot S v))
    (auxiliaryLiftFirstInnerCollar_dot_mem X a) (auxiliaryLiftFirstInnerCollar_dot_mem Y b) x y hx hy

include h in
/-- Actual vertical states of separate auxiliary histories have nonincident quotient
supports whenever their histories' expanded footprints are disjoint. -/
theorem auxiliaryLiftFirstVerticalSupports_cross_separated
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (a : ↥X.history.verticalDefects) (b : ↥Y.history.verticalDefects)
    (x y : CylAxisSquareTorus Pₛ 2) (hx : x ∈ a.val.support) (hy : y ∈ b.val.support) :
    ¬ (x = y ∨ CylAxisQuotientSqStarAdj Pₛ 2 x y) :=
  cylSupports_separated_of_collars h
    (fun v => cylOrientedFace Pₛ (columnReferenceFace (auxiliaryReference S) v))
    (auxiliaryLiftFirstVerticalCollar_dot_mem X hS a) (auxiliaryLiftFirstVerticalCollar_dot_mem Y hS b) x y hx hy

end Separation

section Outer

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i j : Fin 3} {τ : Cube → Bool}

private theorem cylDefect_antitone_of_combination
    (F : Finset (CylAxisDefect P i τ)) (hF : CylAxisDefectFamilySeparated F)
    (d : CylAxisDefect P i τ) (hd : d ∈ F) (hτ : AntitoneIn j τ)
    (hFull : AntitoneIn j (combineCylAxisDefectFamily P i τ F hF)) :
    AntitoneIn j d.configuration := by
  have he : cylSingleRebase d τ = d.configuration := by
    funext c
    rw [cylSingleRebase_apply]
    split_ifs with hc
    · rfl
    · exact (cylDefect_eq_off_support d c hc).symm
  rw [← he]
  exact cylRebase_antitone_of_neighborhood_eq hF (cylSingletonSeparated d)
    (Finset.singleton_subset_iff.mpr hd) hτ hFull (fun _ _ _ _ => rfl)

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S

/-- The intermediate configuration of the binary union reads the union of the
actual first-stage states. -/
def auxiliaryLiftFirstUnionIntermediate : Cube → Bool :=
  combineCylAxisDefectFamily Pₛ 0 ref (X.history.lower.outerDefects ∪ Y.history.lower.outerDefects)
    (auxiliaryLiftFirstOuterFamily_union_separated X Y h)

/-- The combined intermediate configuration preserves both transverse orders. -/
theorem auxiliaryLiftFirstUnionIntermediate_orders :
    AntitoneIn 1 (auxiliaryLiftFirstUnionIntermediate X Y h) ∧
      AntitoneIn 2 (auxiliaryLiftFirstUnionIntermediate X Y h) := by
  have key (j : Fin 3) (hX : AntitoneIn j X.history.lower.intermediate)
      (hY : AntitoneIn j Y.history.lower.intermediate) :
      AntitoneIn j (auxiliaryLiftFirstUnionIntermediate X Y h) := by
    have hRef := antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) j
    apply cylCombine_antitone_of_members _ _ hRef
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · apply cylDefect_antitone_of_combination _ X.history.lower.outerSeparated d hd hRef
      rw [← X.history.lower.intermediateIsPatch]
      exact hX
    · apply cylDefect_antitone_of_combination _ Y.history.lower.outerSeparated d hd hRef
      rw [← Y.history.lower.intermediateIsPatch]
      exact hY
  have hX := planarHistory_hmsos_orders _ X.history.lower.intermediateHmsos
  have hY := planarHistory_hmsos_orders _ Y.history.lower.intermediateHmsos
  exact ⟨key 1 hX.1 hY.1, key 2 hX.2 hY.2⟩

private theorem auxiliaryLiftFirstUnionIntermediate_choice (c : Cube) :
    auxiliaryLiftFirstUnionIntermediate X Y h c = ref c ∨
      auxiliaryLiftFirstUnionIntermediate X Y h c = X.history.lower.intermediate c ∨
      auxiliaryLiftFirstUnionIntermediate X Y h c = Y.history.lower.intermediate c := by
  let F := X.history.lower.outerDefects ∪ Y.history.lower.outerDefects
  by_cases hm : ∃ d ∈ F, axisPlanePoint 0 c ∈ cylAxisSupportLift Pₛ 0 d.support
  · obtain ⟨d, hd, hc⟩ := hm
    have he := combineCylAxisDefectFamily_eq_on_support F
      (auxiliaryLiftFirstOuterFamily_union_separated X Y h) d hd c hc
    right
    rcases Finset.mem_union.mp hd with hdX | hdY
    · rw [X.history.lower.intermediateIsPatch]
      exact Or.inl (he.trans (combineCylAxisDefectFamily_eq_on_support _
        X.history.lower.outerSeparated d hdX c hc).symm)
    · rw [Y.history.lower.intermediateIsPatch]
      exact Or.inr (he.trans (combineCylAxisDefectFamily_eq_on_support _
        Y.history.lower.outerSeparated d hdY c hc).symm)
  · exact Or.inl (combineCylAxisDefectFamily_eq_off_support F
      (auxiliaryLiftFirstOuterFamily_union_separated X Y h) c (fun d hd hc => hm ⟨d, hd, hc⟩))

private theorem auxiliaryLiftFirstUnionIntermediate_ends (j : Fin 3)
    (hRef : HasFiberEnds j ref) (hX : HasFiberEnds j X.history.lower.intermediate)
    (hY : HasFiberEnds j Y.history.lower.intermediate) :
    HasFiberEnds j (auxiliaryLiftFirstUnionIntermediate X Y h) := by
  let R := auxiliaryLiftFirstUnionIntermediate X Y h
  let a := fun c => if R c = X.history.lower.intermediate c then
    X.history.lower.intermediate c else Y.history.lower.intermediate c
  have he : HasFiberEnds j a := by
    apply hasFiberEnds_of_two_choices hX hY
    intro
    unfold a
    split_ifs <;> simp
  apply hasFiberEnds_of_two_choices hRef he
  intro c
  rcases auxiliaryLiftFirstUnionIntermediate_choice X Y h c with hc | hc | hc
  · exact Or.inl hc
  · have hc' : R c = X.history.lower.intermediate c := hc
    exact Or.inr (hc'.trans (ite_eq_left hc').symm)
  · by_cases ht : R c = X.history.lower.intermediate c
    · exact Or.inr (ht.trans (ite_eq_left ht).symm)
    · exact Or.inr (hc.trans (ite_eq_right ht).symm)

/-- The combined outer patch is an admissible HMSOS intermediate surface
on the matching cylinder. It also has the active inner sorting ends. -/
theorem auxiliaryLiftFirstUnionIntermediate_valid
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    CylSurface Pₛ (auxiliaryLiftFirstUnionIntermediate X Y h) ∧
      IsHMSOSSurface (auxiliaryLiftFirstUnionIntermediate X Y h) ∧
      (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 →
        HasFiberEnds 1 (auxiliaryLiftFirstUnionIntermediate X Y h)) := by
  have hEnds := auxiliaryLiftFirstUnionIntermediate_ends X Y h 2
    (auxiliaryReference_hasFiberEnds S 2 hS.ne')
    (hasFiberEndsTwo_iff.mpr X.history.lower.intermediatePeriodic.2)
    (hasFiberEndsTwo_iff.mpr Y.history.lower.intermediatePeriodic.2)
  have hp : CylPeriodic Pₛ (auxiliaryLiftFirstUnionIntermediate X Y h) := by
    rw [auxiliaryLiftFirstUnionIntermediate, ← auxiliaryRebase_sameReference]
    exact cylRebase_periodic_of_periodic _ _ (auxiliaryReference_periodic S)
  have hord := auxiliaryLiftFirstUnionIntermediate_orders X Y h
  refine ⟨⟨hp, hasFiberEndsTwo_iff.mp hEnds⟩, ⟨?_, columnHeight_antitone_x2 _ hEnds hord.1⟩, ?_⟩
  · exact isGraphConfiguration_of_antitone2_ends hord.2 (hasFiberEndsTwo_iff.mp hEnds)
  · intro hN
    exact auxiliaryLiftFirstUnionIntermediate_ends X Y h 1 (auxiliaryReference_hasFiberEnds S 1 hN)
      (X.innerStep.2 hN).2.1 (Y.innerStep.2 hN).2.1

end Outer

section InnerAssembly

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S
local notation "T" => auxiliaryLiftFirstUnionIntermediate X Y h
local notation "N₁" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1

/-- The intermediate patch is independent of the order of the two histories. -/
theorem auxiliaryLiftFirstUnionIntermediate_swap :
    T = auxiliaryLiftFirstUnionIntermediate Y X h.symm := by
  funext c
  exact combineCylAxisDefectFamily_congr (Finset.union_comm _ _)
    (auxiliaryLiftFirstOuterFamily_union_separated X Y h)
    (auxiliaryLiftFirstOuterFamily_union_separated Y X h.symm) c

variable (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

/-- A rebased member retains the vertical order of the original second stage. -/
theorem auxiliaryLiftFirstUnion_inner_rebase_antitone
    (d : CylHistoryInnerDefect Y.history.lower) :
    AntitoneIn 2 (cylSingleRebase d.val T) := by
  apply cylRebase_antitone_of_neighborhood_eq Y.history.lower.innerSeparated _
    (Finset.singleton_subset_iff.mpr d.2) (auxiliaryLiftFirstUnionIntermediate_orders X Y h).2
  · rw [← Y.history.lower.finalIsPatch]
    exact Y.history.lower.finalSos
  · intro a ha c hc
    obtain rfl := Finset.mem_singleton.mp ha
    exact auxiliaryLiftFirstOuterUnion_intermediate_eq_at_innerCollar X Y h d c hc

include hS in
/-- A rebased member retains the prescribed vertical ends. -/
theorem auxiliaryLiftFirstUnion_inner_rebase_verticalEnds
    (d : CylHistoryInnerDefect Y.history.lower) :
    HasVerticalEnds (cylSingleRebase d.val T) := by
  apply hasFiberEndsTwo_iff.mp
  apply hasFiberEnds_of_two_choices
    (hasFiberEndsTwo_iff.mpr (auxiliaryLiftFirstUnionIntermediate_valid X Y h hS).1.2)
    (hasFiberEndsTwo_iff.mpr d.val.periodicBubbleFree.2.1)
  intro c
  rw [cylSingleRebase_apply]
  split_ifs <;> simp

/-- The selected inner state of the second history rebased over the actual
union intermediate configuration. -/
def auxiliaryLiftFirstUnionInnerDefectRight (hN : N₁ ≠ 0)
    (d : CylHistoryInnerDefect Y.history.lower) : CylAxisDefect Pₛ 1 T :=
  cylRebasedDefect d.val (auxiliaryLiftFirstUnionIntermediate_valid X Y h hS).1.1
    (tetris_eq_self_of_antitone 1 T ((auxiliaryLiftFirstUnionIntermediate_valid X Y h hS).2.2 hN)
      (auxiliaryLiftFirstUnionIntermediate_orders X Y h).1)
    (fun c hc => auxiliaryLiftFirstOuterUnion_intermediate_eq_at_innerCollar X Y h d c
      (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist])))
    (planeNoBubble_of_antitone2_ends (auxiliaryLiftFirstUnion_inner_rebase_antitone X Y h d)
      (auxiliaryLiftFirstUnion_inner_rebase_verticalEnds X Y h hS d))

/-- The selected inner state of the first history rebased over the actual
union intermediate configuration. -/
def auxiliaryLiftFirstUnionInnerDefectLeft (hN : N₁ ≠ 0)
    (d : CylHistoryInnerDefect X.history.lower) : CylAxisDefect Pₛ 1 T :=
  cylRebasedDefect d.val (auxiliaryLiftFirstUnionIntermediate_valid X Y h hS).1.1
    (tetris_eq_self_of_antitone 1 T ((auxiliaryLiftFirstUnionIntermediate_valid X Y h hS).2.2 hN)
      (auxiliaryLiftFirstUnionIntermediate_orders X Y h).1)
    (fun c hc => (congrFun (auxiliaryLiftFirstUnionIntermediate_swap X Y h) c).trans
      (auxiliaryLiftFirstOuterUnion_intermediate_eq_at_innerCollar Y X h.symm d c
        (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))))
    (by
      rw [auxiliaryLiftFirstUnionIntermediate_swap X Y h]
      exact planeNoBubble_of_antitone2_ends (auxiliaryLiftFirstUnion_inner_rebase_antitone Y X h.symm d)
        (auxiliaryLiftFirstUnion_inner_rebase_verticalEnds Y X h.symm hS d))

/-- The rebased second-stage family for the union. An inactive direction is
the identity step and contributes the empty family. -/
def auxiliaryLiftFirstUnionInnerFamily : Finset (CylAxisDefect Pₛ 1 T) :=
  if hN : N₁ ≠ 0 then
    cylRebasedFamily X.history.lower.innerDefects (auxiliaryLiftFirstUnionInnerDefectLeft X Y h hS hN) ∪
    cylRebasedFamily Y.history.lower.innerDefects (auxiliaryLiftFirstUnionInnerDefectRight X Y h hS hN)
  else ∅

/-- The reassembled second-stage family is separated on the common cylinder. -/
theorem auxiliaryLiftFirstUnionInnerFamily_separated :
    CylAxisDefectFamilySeparated (auxiliaryLiftFirstUnionInnerFamily X Y h hS) := by
  unfold auxiliaryLiftFirstUnionInnerFamily
  split_ifs with hN
  · let f := auxiliaryLiftFirstUnionInnerDefectLeft X Y h hS hN
    let g := auxiliaryLiftFirstUnionInnerDefectRight X Y h hS hN
    intro a ha b hb hab x hx y hy
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact cylRebasedFamily_separated_of_support_eq f (fun _ => rfl)
        X.history.lower.innerSeparated a ha b hb hab x hx y hy
    · obtain ⟨d, rfl⟩ := (cylRebasedFamily_mem_iff f _).mp ha
      obtain ⟨e, rfl⟩ := (cylRebasedFamily_mem_iff g _).mp hb
      exact auxiliaryLiftFirstInnerSupports_cross_separated X Y h d e x y hx hy
    · obtain ⟨d, rfl⟩ := (cylRebasedFamily_mem_iff g _).mp ha
      obtain ⟨e, rfl⟩ := (cylRebasedFamily_mem_iff f _).mp hb
      exact auxiliaryLiftFirstInnerSupports_cross_separated Y X h.symm d e x y hx hy
    · exact cylRebasedFamily_separated_of_support_eq g (fun _ => rfl)
        Y.history.lower.innerSeparated a ha b hb hab x hx y hy
  · exact fun d hd => (Finset.notMem_empty d hd).elim

/-- The combined lower output reads the rebased second-stage family. -/
def auxiliaryLiftFirstUnionFinal : Cube → Bool :=
  combineCylAxisDefectFamily Pₛ 1 T (auxiliaryLiftFirstUnionInnerFamily X Y h hS)
    (auxiliaryLiftFirstUnionInnerFamily_separated X Y h hS)

end InnerAssembly

section LowerAssembly

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S
local notation "T" => auxiliaryLiftFirstUnionIntermediate X Y h
local notation "F" => auxiliaryLiftFirstUnionInnerFamily X Y h hS
local notation "R" => auxiliaryLiftFirstUnionFinal X Y h hS
local notation "N₀" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0
local notation "N₁" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1

/-- Membership in the actual combined active inner family reads one original state. -/
theorem auxiliaryLiftFirstUnionInnerFamily_mem_iff (hN : N₁ ≠ 0) (d : CylAxisDefect Pₛ 1 T) :
    d ∈ F ↔
      (∃ a, auxiliaryLiftFirstUnionInnerDefectLeft X Y h hS hN a = d) ∨
      (∃ b, auxiliaryLiftFirstUnionInnerDefectRight X Y h hS hN b = d) := by
  rw [auxiliaryLiftFirstUnionInnerFamily, dite_eq_left hN, Finset.mem_union,
    cylRebasedFamily_mem_iff, cylRebasedFamily_mem_iff]

/-- The merged lower output remains a graph with the vertical ends on the common cylinder. -/
theorem auxiliaryLiftFirstUnionFinal_valid : CylSurface Pₛ R ∧ IsSosInputSurface R := by
  have hT := (auxiliaryLiftFirstUnionIntermediate_valid X Y h hS).1
  have hper : CylPeriodic Pₛ R := by
    rw [auxiliaryLiftFirstUnionFinal, ← auxiliaryRebase_sameReference]
    exact cylRebase_periodic_of_periodic _ _ hT.1
  have he : HasVerticalEnds R := by
    unfold auxiliaryLiftFirstUnionFinal
    exact cylCombine_verticalEnds hT.2 _ _
  refine ⟨⟨hper, he⟩, ?_⟩
  apply cylCombine_antitone_of_members _ _ (auxiliaryLiftFirstUnionIntermediate_orders X Y h).2
  intro d hd
  by_cases hN : N₁ ≠ 0
  · rcases (auxiliaryLiftFirstUnionInnerFamily_mem_iff X Y h hS hN d).mp hd with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · change AntitoneIn 2 (cylSingleRebase a.val T)
      rw [auxiliaryLiftFirstUnionIntermediate_swap X Y h]
      exact auxiliaryLiftFirstUnion_inner_rebase_antitone Y X h.symm a
    · exact auxiliaryLiftFirstUnion_inner_rebase_antitone X Y h b
  · have he : F = ∅ := dite_eq_right hN
    exact (Finset.notMem_empty _ (he ▸ hd)).elim

/-- The first inverse sorting equation of the union, separated into active and inactive cases. -/
theorem auxiliaryLiftFirstUnionIntermediate_sorting :
    (N₀ ≠ 0 → tetris 0 T = ref) ∧ (N₀ = 0 → T = ref) := by
  constructor
  · intro hn
    unfold auxiliaryLiftFirstUnionIntermediate
    rw [← auxiliaryRebase_sameReference]
    exact cylRebase_tetris_of_support_eq _ (auxiliaryReference_tetris_self S 0 hn)
      (fun _ _ _ _ => rfl)
  · intro hn
    have hF : X.history.lower.outerDefects ∪ Y.history.lower.outerDefects = ∅ := by
      simp [(auxiliaryHistory_inactiveDefects X).1 hn, (auxiliaryHistory_inactiveDefects Y).1 hn]
    have hE : CylAxisDefectFamilySeparated (∅ : Finset (CylAxisDefect Pₛ 0 ref)) :=
      fun d hd => (Finset.notMem_empty d hd).elim
    funext c
    unfold auxiliaryLiftFirstUnionIntermediate
    rw [combineCylAxisDefectFamily_congr hF (auxiliaryLiftFirstOuterFamily_union_separated X Y h) hE,
      combineCylAxisDefectFamily_empty]

/-- The combined second inverse sorting equation meets the active and inactive tests. -/
theorem auxiliaryLiftFirstUnionFinal_sorting :
    (N₁ ≠ 0 → tetris 1 R = T) ∧ (N₁ = 0 → R = T) := by
  constructor
  · intro hn
    unfold auxiliaryLiftFirstUnionFinal
    rw [← auxiliaryRebase_sameReference]
    exact cylRebase_tetris_of_support_eq _ (tetris_eq_self_of_antitone 1 T
      ((auxiliaryLiftFirstUnionIntermediate_valid X Y h hS).2.2 hn)
      (auxiliaryLiftFirstUnionIntermediate_orders X Y h).1) (fun _ _ _ _ => rfl)
  · intro hn
    have hF : F = ∅ := dite_eq_right (fun he => he hn)
    have hE : CylAxisDefectFamilySeparated (∅ : Finset (CylAxisDefect Pₛ 1 T)) :=
      fun d hd => (Finset.notMem_empty d hd).elim
    funext c
    unfold auxiliaryLiftFirstUnionFinal
    rw [combineCylAxisDefectFamily_congr hF (auxiliaryLiftFirstUnionInnerFamily_separated X Y h hS) hE,
      combineCylAxisDefectFamily_empty]

include hS in
/-- The union retains the actual intermediate reference on the vertical collar
of the second history. -/
theorem auxiliaryLiftFirstUnionIntermediate_eq_at_verticalCollar
    (d : ↥Y.history.verticalDefects) (c : Cube)
    (hc : axisPlanePoint 2 c ∈ nbhd2 (cylAxisSupportLift Pₛ 2 d.val.support)) :
    T c = Y.history.lower.intermediate c := by
  rw [Y.history.lower.intermediateIsPatch]
  symm
  unfold auxiliaryLiftFirstUnionIntermediate
  apply combineCylAxisDefectSubfamily_eq_of_changesRetained
  · exact Finset.subset_union_right
  · intro a ha hChange
    rcases Finset.mem_union.mp ha with ha | ha
    · have hX := cyl_patch_changed_spin_of_member _ X.history.lower.outerSeparated a ha c hChange
      rw [← X.history.lower.intermediateIsPatch] at hX
      exact (hX (auxiliaryLiftFirstVerticalCollar_foreign_lower_eq X hS Y h d
        (axisPlanePoint 2 c) hc c.2.2).1).elim
    · exact ha

private theorem auxiliaryLiftFirstUnionInner_states_read_right (hN : N₁ ≠ 0)
    (d : CylHistoryInnerDefect Y.history.lower) (c : Cube)
    (hc : axisPlanePoint 1 c ∈ cylAxisSupportLift Pₛ 1 d.val.support) :
    T c = Y.history.lower.intermediate c ∧
      (auxiliaryLiftFirstUnionInnerDefectRight X Y h hS hN d).configuration c = d.val.configuration c := by
  refine ⟨auxiliaryLiftFirstOuterUnion_intermediate_eq_at_innerCollar X Y h d c
    (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist])), ?_⟩
  change cylSingleRebase d.val T c = d.val.configuration c
  rw [cylSingleRebase_apply, ite_eq_left hc]

/-- The combined lower output retains the full local graph on the vertical
collar of the second history, so its vertical defect can be inserted unchanged there. -/
theorem auxiliaryLiftFirstUnionFinal_eq_at_verticalCollar
    (d : ↥Y.history.verticalDefects) (c : Cube)
    (hc : axisPlanePoint 2 c ∈ nbhd2 (cylAxisSupportLift Pₛ 2 d.val.support)) :
    R c = Y.history.lower.finalSurface c := by
  have hT := auxiliaryLiftFirstUnionIntermediate_eq_at_verticalCollar X Y h hS d c hc
  by_cases hN : N₁ ≠ 0
  · by_cases hy : ∃ a : CylHistoryInnerDefect Y.history.lower,
        axisPlanePoint 1 c ∈ cylAxisSupportLift Pₛ 1 a.val.support
    · obtain ⟨a, ha⟩ := hy
      let g := auxiliaryLiftFirstUnionInnerDefectRight X Y h hS hN a
      have hg : g ∈ F := (auxiliaryLiftFirstUnionInnerFamily_mem_iff X Y h hS hN g).mpr (Or.inr ⟨a, rfl⟩)
      change combineCylAxisDefectFamily Pₛ 1 T F _ c = _
      rw [combineCylAxisDefectFamily_eq_on_support _ _ g hg c ha,
        (auxiliaryLiftFirstUnionInner_states_read_right X Y h hS hN a c ha).2,
        Y.history.lower.finalIsPatch,
        combineCylAxisDefectFamily_eq_on_support _ _ a.val a.2 c ha]
    · have hyEq : Y.history.lower.finalSurface c = Y.history.lower.intermediate c := by
        rw [Y.history.lower.finalIsPatch]
        exact combineCylAxisDefectFamily_eq_off_support _ _ _ (fun a ha hca => hy ⟨⟨a, ha⟩, hca⟩)
      rw [hyEq, ← hT]
      by_contra hn
      obtain ⟨b, hb, hChange⟩ := cyl_patch_changed_spin_member F
        (auxiliaryLiftFirstUnionInnerFamily_separated X Y h hS) c hn
      rcases (auxiliaryLiftFirstUnionInnerFamily_mem_iff X Y h hS hN b).mp hb with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · change cylSingleRebase a.val T c ≠ T c at hChange
        have ha : axisPlanePoint 1 c ∈ cylAxisSupportLift Pₛ 1 a.val.support := by
          by_contra hs
          exact hChange (by rw [cylSingleRebase_apply, ite_eq_right hs])
        have hX := auxiliaryLiftFirstVerticalCollar_foreign_lower_eq X hS Y h d (axisPlanePoint 2 c) hc c.2.2
        have hXT : T c = X.history.lower.intermediate c :=
          (congrFun (auxiliaryLiftFirstUnionIntermediate_swap X Y h) c).trans
            (auxiliaryLiftFirstOuterUnion_intermediate_eq_at_innerCollar Y X h.symm a c
              (mem_nbhd2_of_sqStarDist_le ha (by simp [sqStarDist_eq_supDist])))
        have hf : a.val.configuration c = X.history.lower.finalSurface c := by
          rw [X.history.lower.finalIsPatch,
            combineCylAxisDefectFamily_eq_on_support _ _ a.val a.2 c ha]
        rw [cylSingleRebase_apply, ite_eq_left ha, hXT, hf] at hChange
        exact hChange (hX.2.trans hX.1.symm)
      · change cylSingleRebase a.val T c ≠ T c at hChange
        exact hChange (by rw [cylSingleRebase_apply, ite_eq_right (fun ha => hy ⟨a, ha⟩)])
  · rw [(auxiliaryLiftFirstUnionFinal_sorting X Y h hS).2 (not_ne_iff.mp hN),
      Y.innerStep.1 (not_ne_iff.mp hN)]
    exact hT

/-- The combined lower output is independent of the order of the originals. -/
theorem auxiliaryLiftFirstUnionFinal_swap : R = auxiliaryLiftFirstUnionFinal Y X h.symm hS := by
  by_cases hN : N₁ ≠ 0
  · funext c
    have compare (A B : AuxiliaryInterfaceHistory S)
        (hd : Disjoint (auxiliaryLiftFirstExpandedFaces A) (auxiliaryLiftFirstExpandedFaces B))
        (d : CylHistoryInnerDefect A.history.lower)
        (hs : axisPlanePoint 1 c ∈ cylAxisSupportLift Pₛ 1 d.val.support) :
        auxiliaryLiftFirstUnionFinal A B hd hS c = auxiliaryLiftFirstUnionFinal B A hd.symm hS c := by
      let a := auxiliaryLiftFirstUnionInnerDefectLeft A B hd hS hN d
      let b := auxiliaryLiftFirstUnionInnerDefectRight B A hd.symm hS hN d
      have ha := (auxiliaryLiftFirstUnionInnerFamily_mem_iff A B hd hS hN a).mpr (Or.inl ⟨d, rfl⟩)
      have hb := (auxiliaryLiftFirstUnionInnerFamily_mem_iff B A hd.symm hS hN b).mpr (Or.inr ⟨d, rfl⟩)
      unfold auxiliaryLiftFirstUnionFinal
      rw [combineCylAxisDefectFamily_eq_on_support _ _ a ha c hs,
        combineCylAxisDefectFamily_eq_on_support _ _ b hb c hs]
      change cylSingleRebase d.val (auxiliaryLiftFirstUnionIntermediate A B hd) c =
        cylSingleRebase d.val (auxiliaryLiftFirstUnionIntermediate B A hd.symm) c
      rw [cylSingleRebase_apply, cylSingleRebase_apply, ite_eq_left hs, ite_eq_left hs]
    by_cases hX : ∃ d : CylHistoryInnerDefect X.history.lower,
        axisPlanePoint 1 c ∈ cylAxisSupportLift Pₛ 1 d.val.support
    · obtain ⟨d, hd⟩ := hX
      exact compare X Y h d hd
    by_cases hY : ∃ d : CylHistoryInnerDefect Y.history.lower,
        axisPlanePoint 1 c ∈ cylAxisSupportLift Pₛ 1 d.val.support
    · obtain ⟨d, hd⟩ := hY
      exact (compare Y X h.symm d hd).symm
    have off (A B : AuxiliaryInterfaceHistory S)
        (hd : Disjoint (auxiliaryLiftFirstExpandedFaces A) (auxiliaryLiftFirstExpandedFaces B))
        (hoA : ∀ d : CylHistoryInnerDefect A.history.lower,
          axisPlanePoint 1 c ∉ cylAxisSupportLift Pₛ 1 d.val.support)
        (hoB : ∀ d : CylHistoryInnerDefect B.history.lower,
          axisPlanePoint 1 c ∉ cylAxisSupportLift Pₛ 1 d.val.support) :
        auxiliaryLiftFirstUnionFinal A B hd hS c = auxiliaryLiftFirstUnionIntermediate A B hd c := by
      unfold auxiliaryLiftFirstUnionFinal
      apply combineCylAxisDefectFamily_eq_off_support
      intro d hm
      rcases (auxiliaryLiftFirstUnionInnerFamily_mem_iff A B hd hS hN d).mp hm with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact hoA a
      · exact hoB b
    rw [off X Y h (fun d hs => hX ⟨d, hs⟩) (fun d hs => hY ⟨d, hs⟩),
      off Y X h.symm (fun d hs => hY ⟨d, hs⟩) (fun d hs => hX ⟨d, hs⟩),
      auxiliaryLiftFirstUnionIntermediate_swap X Y h]
  · rw [(auxiliaryLiftFirstUnionFinal_sorting X Y h hS).2 (not_ne_iff.mp hN),
      (auxiliaryLiftFirstUnionFinal_sorting Y X h.symm hS).2 (not_ne_iff.mp hN),
      auxiliaryLiftFirstUnionIntermediate_swap X Y h]

end LowerAssembly

section BinaryHistory

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S
local notation "T" => auxiliaryLiftFirstUnionIntermediate X Y h
local notation "R" => auxiliaryLiftFirstUnionFinal X Y h hS
local notation "GO" => (X.history.lower.outerDefects ∪ Y.history.lower.outerDefects)
local notation "GI" => auxiliaryLiftFirstUnionInnerFamily X Y h hS
local notation "N₀" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0
local notation "N₁" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1

/-- All inner states of the union retain the prescribed tests in their sorting frame. -/
theorem auxiliaryLiftFirstUnionInnerFamily_rotated_noBubble (hN : N₁ ≠ 0)
    (d : CylAxisDefect Pₛ 1 T) (hd : d ∈ GI) :
    PlaneNoBubble (axisRotatedConfig 1 d.configuration) := by
  have hT := auxiliaryLiftFirstUnionIntermediate_valid X Y h hS
  rcases (auxiliaryLiftFirstUnionInnerFamily_mem_iff X Y h hS hN d).mp hd with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · change PlaneNoBubble (axisRotatedConfig 1 (cylSingleRebase a.val T))
    rw [auxiliaryLiftFirstUnionIntermediate_swap X Y h]
    exact cylSingleRebase_rotated_noBubble_of_neighborhood_eq a.val
      ((X.innerStep.2 hN).2.2 a.val a.2) (auxiliaryLiftFirstUnionIntermediate_orders Y X h.symm).1
      ((auxiliaryLiftFirstUnionIntermediate_valid Y X h.symm hS).2.2 hN)
      (auxiliaryLiftFirstOuterUnion_intermediate_eq_at_innerCollar Y X h.symm a)
  · exact cylSingleRebase_rotated_noBubble_of_neighborhood_eq b.val
      ((Y.innerStep.2 hN).2.2 b.val b.2) (auxiliaryLiftFirstUnionIntermediate_orders X Y h).1
      (hT.2.2 hN) (auxiliaryLiftFirstOuterUnion_intermediate_eq_at_innerCollar X Y h b)

/-- The actual binary union of the first two inverse sorts. -/
def auxiliaryLiftFirstUnionTwoStepHistory : CylTwoStepHistory Pₛ ref (auxiliaryReference_isMonotone S) where
  outerDefects := GO
  outerSupportsNonempty := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · exact X.history.lower.outerSupportsNonempty d hd
    · exact Y.history.lower.outerSupportsNonempty d hd
  outerSeparated := auxiliaryLiftFirstOuterFamily_union_separated X Y h
  intermediate := T
  intermediatePeriodic := (auxiliaryLiftFirstUnionIntermediate_valid X Y h hS).1
  intermediateHmsos := (auxiliaryLiftFirstUnionIntermediate_valid X Y h hS).2.1
  intermediateIsPatch := rfl
  outerTetris := by
    by_cases hn : N₀ ≠ 0
    · exact Or.inl ((auxiliaryLiftFirstUnionIntermediate_sorting X Y h).1 hn)
    · exact Or.inr ((auxiliaryLiftFirstUnionIntermediate_sorting X Y h).2 (not_ne_iff.mp hn))
  innerDefects := GI
  innerSupportsNonempty := by
    intro d hd
    by_cases hn : N₁ ≠ 0
    · rcases (auxiliaryLiftFirstUnionInnerFamily_mem_iff X Y h hS hn d).mp hd with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact X.history.lower.innerSupportsNonempty a.val a.2
      · exact Y.history.lower.innerSupportsNonempty b.val b.2
    · rw [auxiliaryLiftFirstUnionInnerFamily, dite_eq_right hn] at hd
      exact (Finset.notMem_empty _ hd).elim
  innerSeparated := auxiliaryLiftFirstUnionInnerFamily_separated X Y h hS
  finalSurface := R
  finalPeriodic := (auxiliaryLiftFirstUnionFinal_valid X Y h hS).1
  finalSos := (auxiliaryLiftFirstUnionFinal_valid X Y h hS).2
  finalIsPatch := rfl
  innerTetris := by
    by_cases hn : N₁ ≠ 0
    · exact Or.inl ((auxiliaryLiftFirstUnionFinal_sorting X Y h hS).1 hn)
    · exact Or.inr ((auxiliaryLiftFirstUnionFinal_sorting X Y h hS).2 (not_ne_iff.mp hn))

/-- The vertical sorting map fixes the assembled lower output. -/
theorem auxiliaryLiftFirstUnionFinal_tetris_self : tetris 2 R = R :=
  tetris_eq_self_of_antitone 2 R
    (hasFiberEndsTwo_iff.mpr (auxiliaryLiftFirstUnionFinal_valid X Y h hS).1.2)
    (auxiliaryLiftFirstUnionFinal_valid X Y h hS).2

/-- A state of the second history rebases as an actual vertical state over the merged graph. -/
def auxiliaryLiftFirstUnionVerticalDefectRight (d : ↥Y.history.verticalDefects) :
    CylAxisDefect Pₛ 2 R :=
  cylRebasedDefect d.val (auxiliaryLiftFirstUnionFinal_valid X Y h hS).1.1
    (auxiliaryLiftFirstUnionFinal_tetris_self X Y h hS)
    (fun c hc => auxiliaryLiftFirstUnionFinal_eq_at_verticalCollar X Y h hS d c
      (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist])))
    (cylSingleRebase_vertical_noBubble
      (isGraphConfiguration_of_antitone2_ends (auxiliaryLiftFirstUnionFinal_valid X Y h hS).2
        (auxiliaryLiftFirstUnionFinal_valid X Y h hS).1.2)
      (auxiliaryLiftFirstUnionFinal_valid X Y h hS).1.2
      (auxiliaryLiftFirstUnionFinal_eq_at_verticalCollar X Y h hS d))

/-- A state of the first history rebases as an actual vertical state over the merged graph. -/
def auxiliaryLiftFirstUnionVerticalDefectLeft (d : ↥X.history.verticalDefects) :
    CylAxisDefect Pₛ 2 R :=
  cylRebasedDefect d.val (auxiliaryLiftFirstUnionFinal_valid X Y h hS).1.1
    (auxiliaryLiftFirstUnionFinal_tetris_self X Y h hS)
    (fun c hc => (congrFun (auxiliaryLiftFirstUnionFinal_swap X Y h hS) c).trans
      (auxiliaryLiftFirstUnionFinal_eq_at_verticalCollar Y X h.symm hS d c
        (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))))
    (by
      rw [auxiliaryLiftFirstUnionFinal_swap X Y h hS]
      exact (auxiliaryLiftFirstUnionVerticalDefectRight Y X h.symm hS d).periodicBubbleFree.2)

/-- The combined vertical family over the union of the two lower histories. -/
def auxiliaryLiftFirstUnionVerticalFamily : Finset (CylAxisDefect Pₛ 2 R) :=
  cylRebasedFamily X.history.verticalDefects (auxiliaryLiftFirstUnionVerticalDefectLeft X Y h hS) ∪
  cylRebasedFamily Y.history.verticalDefects (auxiliaryLiftFirstUnionVerticalDefectRight X Y h hS)

theorem auxiliaryLiftFirstUnionVerticalFamily_separated :
    CylAxisDefectFamilySeparated (auxiliaryLiftFirstUnionVerticalFamily X Y h hS) := by
  let f := auxiliaryLiftFirstUnionVerticalDefectLeft X Y h hS
  let g := auxiliaryLiftFirstUnionVerticalDefectRight X Y h hS
  intro a ha b hb hab x hx y hy
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · exact cylRebasedFamily_separated_of_support_eq f (fun _ => rfl)
      X.history.verticalSeparated a ha b hb hab x hx y hy
  · obtain ⟨d, rfl⟩ := (cylRebasedFamily_mem_iff f _).mp ha
    obtain ⟨e, rfl⟩ := (cylRebasedFamily_mem_iff g _).mp hb
    exact auxiliaryLiftFirstVerticalSupports_cross_separated X Y h hS d e x y hx hy
  · obtain ⟨d, rfl⟩ := (cylRebasedFamily_mem_iff g _).mp ha
    obtain ⟨e, rfl⟩ := (cylRebasedFamily_mem_iff f _).mp hb
    exact auxiliaryLiftFirstVerticalSupports_cross_separated Y X h.symm hS d e x y hx hy
  · exact cylRebasedFamily_separated_of_support_eq g (fun _ => rfl)
      Y.history.verticalSeparated a ha b hb hab x hx y hy

/-- The reconstructed union interface of the two histories. -/
def auxiliaryLiftFirstUnionInterface : Cube → Bool :=
  combineCylAxisDefectFamily Pₛ 2 R (auxiliaryLiftFirstUnionVerticalFamily X Y h hS)
    (auxiliaryLiftFirstUnionVerticalFamily_separated X Y h hS)

/-- Combining the two vertical patches passes the actual cylinder end tests. -/
theorem auxiliaryLiftFirstUnionInterface_admissible : CylInterface Pₛ (auxiliaryLiftFirstUnionInterface X Y h hS) := by
  have hv := auxiliaryLiftFirstUnionFinal_valid X Y h hS
  have he : HasVerticalEnds (auxiliaryLiftFirstUnionInterface X Y h hS) :=
    cylCombine_verticalEnds hv.1.2 _ _
  unfold auxiliaryLiftFirstUnionInterface at he ⊢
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
def auxiliaryLiftFirstUnionHistory : AuxiliaryInterfaceHistory S where
  history :=
    { lower := auxiliaryLiftFirstUnionTwoStepHistory X Y h hS
      verticalDefects := auxiliaryLiftFirstUnionVerticalFamily X Y h hS
      verticalNonempty := by
        intro d hd
        rcases Finset.mem_union.mp hd with hd | hd
        · obtain ⟨a, rfl⟩ := (cylRebasedFamily_mem_iff _ _).mp hd
          exact X.history.verticalNonempty a.val a.2
        · obtain ⟨b, rfl⟩ := (cylRebasedFamily_mem_iff _ _).mp hd
          exact Y.history.verticalNonempty b.val b.2
      verticalSeparated := auxiliaryLiftFirstUnionVerticalFamily_separated X Y h hS
      interface := auxiliaryLiftFirstUnionInterface X Y h hS
      interfaceAdmissible := auxiliaryLiftFirstUnionInterface_admissible X Y h hS
      interfaceIsPatch := rfl
      verticalTetris := by
        change tetris 2 (auxiliaryLiftFirstUnionInterface X Y h hS) = R
        unfold auxiliaryLiftFirstUnionInterface
        rw [← auxiliaryRebase_sameReference]
        exact cylRebase_tetris_of_support_eq _ (auxiliaryLiftFirstUnionFinal_tetris_self X Y h hS)
          (fun _ _ _ _ => rfl) }
  outerStep := ⟨(auxiliaryLiftFirstUnionIntermediate_sorting X Y h).2, fun hn =>
    ⟨(auxiliaryLiftFirstUnionIntermediate_sorting X Y h).1 hn, fun d hd => by
      rcases Finset.mem_union.mp hd with hd | hd
      · exact (X.outerStep.2 hn).2 d hd
      · exact (Y.outerStep.2 hn).2 d hd⟩⟩
  innerStep := ⟨(auxiliaryLiftFirstUnionFinal_sorting X Y h hS).2, fun hn =>
    ⟨(auxiliaryLiftFirstUnionFinal_sorting X Y h hS).1 hn,
      (auxiliaryLiftFirstUnionIntermediate_valid X Y h hS).2.2 hn,
      auxiliaryLiftFirstUnionInnerFamily_rotated_noBubble X Y h hS hn⟩⟩
  verticalIdentityOfInactive := fun hn => (hS.ne' hn).elim

end BinaryHistory

end
end TiltedIsing.Impl.Interface
