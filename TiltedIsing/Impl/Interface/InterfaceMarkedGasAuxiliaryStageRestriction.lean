-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInnerNeighborhood
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv
import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.IsolatedStageEnergy
import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicOuterBox

/-! # Sorting and graph constraints for restricted auxiliary histories

Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]. A retained support reads the original
inverse step and its neighborhood, so sorting and the transverse orders
survive deletion.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3}
  {τ τ' : Cube → Bool}

private theorem cylRebase_eq_on {G : Finset (CylAxisDefect P i τ)}
    (hG : CylAxisDefectFamilySeparated G) {d : CylAxisDefect P i τ} (hd : d ∈ G) (c : Cube)
    (hc : axisPlanePoint i c ∈ cylAxisSupportLift P i d.support) :
    rebaseCylAxisDefectPatch G hG τ' c = d.configuration c := by
  rw [rebaseCylAxisDefectPatch, ite_eq_left ⟨d, hd, hc⟩]
  exact combineCylAxisDefectFamily_eq_on_support G hG d hd c hc

/-- Patching a selected set of fibers sorts to the new reference if each selected
fiber of the new reference still agrees with the original. -/
theorem cylRebase_tetris_of_support_eq {G : Finset (CylAxisDefect P i τ)}
    (hG : CylAxisDefectFamilySeparated G) (ht : tetris i τ' = τ')
    (hlocal : ∀ d ∈ G, ∀ c : Cube,
      axisPlanePoint i c ∈ cylAxisSupportLift P i d.support → τ' c = τ c) :
    tetris i (rebaseCylAxisDefectPatch G hG τ') = τ' := by
  funext c
  have hplane (z : ℤ) : axisPlanePoint i (setCubeCoord c i z) = axisPlanePoint i c := by
    fin_cases i <;> rfl
  by_cases h : ∃ d ∈ G, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
  · obtain ⟨d, hd, hc⟩ := h
    have hf : fiber i (rebaseCylAxisDefectPatch G hG τ') c = fiber i d.configuration c := by
      funext z
      exact cylRebase_eq_on hG hd _ ((hplane z).symm ▸ hc)
    change sorted (fiber i (rebaseCylAxisDefectPatch G hG τ') c) (cubeCoord c i) = τ' c
    rw [hf]
    exact (congrFun d.tetrisImage c).trans (hlocal d hd c hc).symm
  · have hf : fiber i (rebaseCylAxisDefectPatch G hG τ') c = fiber i τ' c := by
      funext z
      change rebaseCylAxisDefectPatch G hG τ' (setCubeCoord c i z) = _
      have hn : ¬ ∃ d ∈ G, axisPlanePoint i (setCubeCoord c i z) ∈
          cylAxisSupportLift P i d.support := fun ⟨d, hd, hc⟩ => h ⟨d, hd, hplane z ▸ hc⟩
      exact ite_eq_right hn
    change sorted (fiber i (rebaseCylAxisDefectPatch G hG τ') c) (cubeCoord c i) = τ' c
    rw [hf]
    exact congrFun ht c

/-- A retained patch and its unchanged reference collar preserve a transverse order. -/
theorem cylRebase_antitone_of_neighborhood_eq {j : Fin 3}
    {F G : Finset (CylAxisDefect P i τ)}
    (hF : CylAxisDefectFamilySeparated F) (hG : CylAxisDefectFamilySeparated G)
    (hGF : G ⊆ F) (hτ' : AntitoneIn j τ')
    (hFull : AntitoneIn j (combineCylAxisDefectFamily P i τ F hF))
    (hlocal : ∀ d ∈ G, ∀ c : Cube,
      axisPlanePoint i c ∈ nbhd2 (cylAxisSupportLift P i d.support) → τ' c = τ c) :
    AntitoneIn j (rebaseCylAxisDefectPatch G hG τ') := by
  intro c
  let b : Bond := (c, j)
  have hstep : stepCube c j = b.1 + TiltedIsing.unitVec b.2 := by
    fin_cases j <;> ext <;> simp [b, stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
  by_cases h : ∃ d ∈ G, axisPlanePoint i b.1 ∈ cylAxisSupportLift P i d.support ∨
      axisPlanePoint i (b.1 + TiltedIsing.unitVec b.2) ∈ cylAxisSupportLift P i d.support
  · obtain ⟨d, hd, hb⟩ := h
    have hN := axisBondColumns_mem_nbhd2 i (cylAxisSupportLift P i d.support) b hb
    have he (u : Cube) (hu : u = b.1 ∨ u = b.1 + TiltedIsing.unitVec b.2)
        (huN : axisPlanePoint i u ∈ nbhd2 (cylAxisSupportLift P i d.support)) :
        rebaseCylAxisDefectPatch G hG τ' u = combineCylAxisDefectFamily P i τ F hF u := by
      by_cases hc : axisPlanePoint i u ∈ cylAxisSupportLift P i d.support
      · rw [cylRebase_eq_on hG hd u hc, combineCylAxisDefectFamily_eq_on_support F hF d (hGF hd) u hc]
      · have hoff (a : CylAxisDefect P i τ) (ha : a ∈ F) :
            axisPlanePoint i u ∉ cylAxisSupportLift P i a.support := by
          by_cases hda : d = a
          · exact hda ▸ hc
          · have hh := cylSeparated_defects_avoid_incident_face F hF d a (hGF hd) ha hda b hb
            rcases hu with rfl | rfl
            · exact hh.1
            · exact hh.2
        rw [rebaseCylAxisDefectPatch, ite_eq_right, combineCylAxisDefectFamily_eq_off_support F hF u hoff]
        · exact hlocal d hd u huN
        · rintro ⟨a, ha, hac⟩
          exact hoff a (hGF ha) hac
    rw [hstep, he _ (Or.inr rfl) hN.2, he _ (Or.inl rfl) hN.1]
    simpa only [hstep] using hFull c
  · have h₁ : ¬ ∃ d ∈ G, axisPlanePoint i b.1 ∈ cylAxisSupportLift P i d.support :=
      fun ⟨d, hd, hc⟩ => h ⟨d, hd, Or.inl hc⟩
    have h₂ : ¬ ∃ d ∈ G, axisPlanePoint i (b.1 + TiltedIsing.unitVec b.2) ∈
        cylAxisSupportLift P i d.support := fun ⟨d, hd, hc⟩ => h ⟨d, hd, Or.inr hc⟩
    rw [hstep, rebaseCylAxisDefectPatch, ite_eq_right h₂,
      rebaseCylAxisDefectPatch, ite_eq_right h₁]
    simpa only [hstep] using hτ' c

/-- Rebasing to the original reference recovers the ordinary patch combination. -/
theorem auxiliaryRebase_sameReference (G : Finset (CylAxisDefect P i τ))
    (hG : CylAxisDefectFamilySeparated G) :
    rebaseCylAxisDefectPatch G hG τ = combineCylAxisDefectFamily P i τ G hG := by
  funext c
  by_cases h : ∃ d ∈ G, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
  · exact ite_eq_left h
  · rw [rebaseCylAxisDefectPatch, ite_eq_right h]
    exact (combineCylAxisDefectFamily_eq_off_support G hG c fun d hd hc => h ⟨d, hd, hc⟩).symm

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryHistoryBaseComponent X → Prop)

local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "ref" => auxiliaryReference S
local notation "T" => cylInterfaceRestrictedIntermediate H F keep
local notation "R" => cylInterfaceRestrictedOutput H F keep

/-- The retained outer defects of the actual auxiliary history still sort to the
matching reference. In the inactive branch the restriction is the identity. -/
theorem auxiliaryRestrictedIntermediate_sorting :
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 → tetris 0 T = ref) ∧
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 = 0 → T = ref) := by
  constructor
  · intro h
    rw [cylInterfaceRestrictedIntermediate, ← auxiliaryRebase_sameReference]
    exact cylRebase_tetris_of_support_eq _ (auxiliaryReference_tetris_self S 0 h) (fun _ _ _ _ => rfl)
  · intro h
    have he := (auxiliaryHistory_inactiveDefects X).1 h
    funext c
    unfold cylInterfaceRestrictedIntermediate
    apply combineCylAxisDefectFamily_eq_off_support
    intro d hd
    have hd' := (Finset.mem_filter.mp hd).1
    simpa [he] using hd'

/-- The retained lower stages preserve the transverse monotonicity used in the
HMSOS and SOS graph tests. -/
theorem auxiliaryRestrictedLower_orders :
    AntitoneIn 1 T ∧ AntitoneIn 2 T ∧ AntitoneIn 2 R := by
  have houter (j : Fin 3) (href : AntitoneIn j ref) (hH : AntitoneIn j (H).intermediate) :
      AntitoneIn j T := by
    rw [cylInterfaceRestrictedIntermediate, ← auxiliaryRebase_sameReference]
    apply cylRebase_antitone_of_neighborhood_eq (H).outerSeparated _ (Finset.filter_subset _ _) href
    · rw [← (H).intermediateIsPatch]
      exact hH
    · exact fun _ _ _ _ => rfl
  have ht₁ := houter 1 (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) 1)
    (antitoneIn1_of_hmsosSurface (H).intermediateHmsos)
  have ht₂ := houter 2 (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) 2)
    (planarHistory_hmsos_orders _ (H).intermediateHmsos).2
  refine ⟨ht₁, ht₂, ?_⟩
  apply cylRebase_antitone_of_neighborhood_eq (H).innerSeparated _ (Finset.filter_subset _ _) ht₂
  · rw [← (H).finalIsPatch]
    exact (H).finalSos
  · intro d hd
    obtain ⟨hdH, _, hdKeep⟩ := Finset.mem_filter.mp hd
    exact auxiliaryRestrictedIntermediate_innerNeighborhood_eq X keep ⟨d, hdH⟩ hdKeep

end
end TiltedIsing.Impl.Interface
