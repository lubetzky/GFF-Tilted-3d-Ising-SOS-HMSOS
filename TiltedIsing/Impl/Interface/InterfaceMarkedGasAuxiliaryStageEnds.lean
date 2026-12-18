-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryStageRestriction
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty

/-! # Active auxiliary fiber ends and sorting after deletion -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3}
  {τ τ' : Cube → Bool}

private theorem cylRebase_pointwise_choice
    {F G : Finset (CylAxisDefect P i τ)} (hF : CylAxisDefectFamilySeparated F)
    (hG : CylAxisDefectFamilySeparated G) (hGF : G ⊆ F) (c : Cube) :
    rebaseCylAxisDefectPatch G hG τ' c = τ' c ∨
      rebaseCylAxisDefectPatch G hG τ' c = combineCylAxisDefectFamily P i τ F hF c := by
  by_cases h : ∃ d ∈ G, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
  · right
    rw [rebaseCylAxisDefectPatch, ite_eq_left h]
    obtain ⟨d, hd, hc⟩ := h
    rw [combineCylAxisDefectFamily_eq_on_support G hG d hd c hc,
      combineCylAxisDefectFamily_eq_on_support F hF d (hGF hd) c hc]
  · exact Or.inl (ite_eq_right h)

/-- A pointwise selection between two configurations with fiber ends has those ends. -/
theorem hasFiberEnds_of_two_choices {j : Fin 3} {a b σ : Cube → Bool}
    (ha : HasFiberEnds j a) (hb : HasFiberEnds j b)
    (h : ∀ c, σ c = a c ∨ σ c = b c) :
    HasFiberEnds j σ := by
  intro c
  obtain ⟨⟨al, hal⟩, ⟨ar, har⟩⟩ := ha c
  obtain ⟨⟨bl, hbl⟩, ⟨br, hbr⟩⟩ := hb c
  refine ⟨⟨min al bl, ?_⟩, ⟨max ar br, ?_⟩⟩
  · intro z hz
    rcases h (setCubeCoord c j z) with he | he
    · exact he.trans (hal z (hz.trans_le (min_le_left _ _)))
    · exact he.trans (hbl z (hz.trans_le (min_le_right _ _)))
  · intro z hz
    rcases h (setCubeCoord c j z) with he | he
    · exact he.trans (har z ((le_max_left _ _).trans hz))
    · exact he.trans (hbr z ((le_max_right _ _).trans hz))

/-- The vertical coordinate fiber ends are the vertical column ends. -/
theorem hasFiberEndsTwo_iff {σ : Cube → Bool} :
    HasFiberEnds 2 σ ↔ HasVerticalEnds σ := by
  constructor
  · intro h x
    exact h (x.1, x.2, 0)
  · intro h c
    exact h (c.1, c.2.1)

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryHistoryBaseComponent X → Prop)

local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "ref" => auxiliaryReference S
local notation "T" => cylInterfaceRestrictedIntermediate H F keep
local notation "R" => cylInterfaceRestrictedOutput H F keep

private theorem auxiliaryRestrictedIntermediate_choice (c : Cube) :
    (T) c = ref c ∨ (T) c = (H).intermediate c := by
  unfold cylInterfaceRestrictedIntermediate
  rw [(H).intermediateIsPatch]
  by_cases h : ∃ d ∈ cylInterfaceRetainedOuterDefects H F keep,
      axisPlanePoint 0 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 0 d.support
  · obtain ⟨d, hd, hc⟩ := h
    have hFull := (Finset.mem_filter.mp hd).1
    right
    rw [combineCylAxisDefectFamily_eq_on_support _ _ d hd c hc,
      combineCylAxisDefectFamily_eq_on_support _ _ d hFull c hc]
  · exact Or.inl (combineCylAxisDefectFamily_eq_off_support _ _ c
      (fun d hd hc => h ⟨d, hd, hc⟩))

/-- The selected intermediate surface retains the actual second-axis ends whenever
the second inverse step is active. -/
theorem auxiliaryRestrictedIntermediate_innerEnds
    (h : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0) :
    HasFiberEnds 1 T :=
  hasFiberEnds_of_two_choices (auxiliaryReference_hasFiberEnds S 1 h) (X.innerStep.2 h).2.1
    (auxiliaryRestrictedIntermediate_choice X keep)

/-- Both selected lower configurations retain their vertical fiber ends in an active sector. -/
theorem auxiliaryRestrictedLower_verticalEnds
    (h : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    HasVerticalEnds T ∧ HasVerticalEnds R := by
  have hT := hasFiberEnds_of_two_choices (auxiliaryReference_hasFiberEnds S 2 h.ne')
    (hasFiberEndsTwo_iff.mpr (H).intermediatePeriodic.2) (auxiliaryRestrictedIntermediate_choice X keep)
  refine ⟨hasFiberEndsTwo_iff.mp hT, hasFiberEndsTwo_iff.mp ?_⟩
  apply hasFiberEnds_of_two_choices hT (hasFiberEndsTwo_iff.mpr (H).finalPeriodic.2)
  intro c
  unfold cylInterfaceRestrictedOutput
  rw [(H).finalIsPatch]
  exact cylRebase_pointwise_choice (H).innerSeparated _ (Finset.filter_subset _ _) c

/-- The selected intermediate configuration satisfies the actual HMSOS test. -/
theorem auxiliaryRestrictedIntermediate_hmsos
    (h : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    IsHMSOSSurface T := by
  obtain ⟨h₁, h₂, _⟩ := auxiliaryRestrictedLower_orders X keep
  have he := (auxiliaryRestrictedLower_verticalEnds X keep h).1
  exact ⟨isGraphConfiguration_of_antitone2_ends h₂ he,
    columnHeight_antitone_x2 _ (hasFiberEndsTwo_iff.mpr he) h₁⟩

/-- The second inverse step of the restricted lower configurations satisfies the
active sorting equation and the inactive identity equation. -/
theorem auxiliaryRestrictedOutput_sorting :
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 → tetris 1 R = T) ∧
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 = 0 → R = T) := by
  constructor
  · intro h
    apply cylRebase_tetris_of_support_eq
    · exact tetris_eq_self_of_antitone 1 T (auxiliaryRestrictedIntermediate_innerEnds X keep h)
        (auxiliaryRestrictedLower_orders X keep).1
    · intro d hd c hc
      obtain ⟨hdH, _, hdKeep⟩ := Finset.mem_filter.mp hd
      exact auxiliaryRestrictedIntermediate_innerNeighborhood_eq X keep ⟨d, hdH⟩ hdKeep c
        (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))
  · intro h
    have he := (auxiliaryHistory_inactiveDefects X).2 h
    funext c
    unfold cylInterfaceRestrictedOutput
    rw [rebaseCylAxisDefectPatch, ite_eq_right]
    rintro ⟨d, hd, _⟩
    have hd' := (Finset.mem_filter.mp hd).1
    simpa [he] using hd'

/-- The selected interface sorts along the vertical fibers to the selected lower
output on the actual active cylinder. -/
theorem auxiliaryRestrictedInterface_verticalTetris
    (h : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    tetris 2 (cylInterfaceRestrictedInterface X.history keep) = R := by
  apply cylRebase_tetris_of_support_eq
  · exact tetris_eq_self_of_antitone 2 R
      (hasFiberEndsTwo_iff.mpr (auxiliaryRestrictedLower_verticalEnds X keep h).2)
      (auxiliaryRestrictedLower_orders X keep).2.2
  · intro d hd c hc
    obtain ⟨hdF, _, hdKeep⟩ := Finset.mem_filter.mp hd
    exact (auxiliaryRestrictedLower_neighborhood_eq X h keep ⟨d, hdF⟩ hdKeep
      (axisPlanePoint 2 c) (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))
      c.2.2).2

end
end TiltedIsing.Impl.Interface
