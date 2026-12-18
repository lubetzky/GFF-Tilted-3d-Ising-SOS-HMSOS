-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopChargedSelection
public import TiltedIsing.Impl.RG.FirstTreesActualChoices
import Mathlib.Tactic

/-! # Charge choices for a fixed bare-plane external selection

The occupied fields have distinguishable labels even when multiple
vertices meet at the same site. The choice of external occurrences
stays fixed while the two charged copies of each fast occurrence are
resolved for the determinant tree estimate.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Finite occurrence family obtained from the original ordered slots.
The field count and the vertex of every slot are preserved. -/
def planeSelectionOccurrenceFamily {s m N : ℕ} (D : PlaneWickDatum s m)
    (index : PlaneSlot D.degree ≃ Fin N) : GaussianOccurrenceFamily (Fin s) N where
  words i := (List.finRange (2 * (D.degree i + 1))).map (fun j => index ⟨i, j⟩)
  owner j := (index.symm j).1
  support i a ha := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    simp
  partition := by
    rw [Fin.sort_univ]
    have he : (((List.finRange s).map fun i =>
        (List.finRange (2 * (D.degree i + 1))).map (fun j => index ⟨i, j⟩)).flatten) =
        (planeSlots D.degree).map index := by
      simp only [planeSlots, List.flatMap, List.map_flatten, List.map_map, Function.comp_def]
    rw [he]
    apply (List.perm_ext_iff_of_nodup ((planeSlots_nodup D.degree).map index.injective)
      (List.nodup_finRange _)).mpr
    intro i
    simp only [List.mem_map, planeSlots_mem, true_and, List.mem_finRange, iff_true]
    exact index.surjective i

/-- The charge role at a slot of a fixed external selection. -/
noncomputable def planeSelectionRole {s m N : ℕ} (D : PlaneWickDatum s m)
    (index : PlaneSlot D.degree ≃ Fin N) (χ : Finset (Fin N)) (i : Fin N) : FirstTreeFieldRole :=
  if index.symm i ∈ Set.range D.external then .external
  else if i ∈ χ then .fastBlack else .fastWhite

/-- Each of the selected occurrences survives as its own spectator,
while the unselected ones choose one of the two charged copies. -/
theorem planeSelectionCumulant_eq_sum_roles {s m N d : ℕ} (D : PlaneWickDatum s m)
    (index : PlaneSlot D.degree ≃ Fin N) (e : Fin (2 * (m + 1)) → GeneratorSpace d)
    (C : Matrix (Fin N) (Fin N) ℂ) :
    let F := planeSelectionOccurrenceFamily D index
    let v := fun i => planeSelectionVector D index e (index.symm i)
    gaussianCovarianceJointCumulant C (F.insertion v) =
      ∑ χ ∈ (Finset.univ : Finset (Finset (Fin N))).filter
          (fun χ => ∀ i, index.symm i ∈ Set.range D.external → i ∈ χ),
        gaussianCovarianceJointCumulant C (F.insertion
          (firstTreeRoleVectors (planeSelectionRole D index χ) id id (fun i => (v i).2))) := by
  dsimp only
  let F := planeSelectionOccurrenceFamily D index
  let v := fun i => planeSelectionVector D index e (index.symm i)
  let b (i : Fin N) : GeneratorSpace N × GeneratorSpace d :=
    if index.symm i ∈ Set.range D.external then v i else (blackVector i, 0)
  let wh (i : Fin N) : GeneratorSpace N × GeneratorSpace d :=
    if index.symm i ∈ Set.range D.external then 0 else (whiteVector i, 0)
  have hsplit : v = b + wh := by
    funext i
    by_cases hi : index.symm i ∈ Set.range D.external
    · simp only [Pi.add_apply, b, wh, ite_eq_left hi, add_zero]
    · simp only [Pi.add_apply, v, b, wh, ite_eq_right hi, planeSelectionVector,
        dite_eq_right hi, Equiv.apply_symm_apply, duplicateMajorana_single, Prod.mk_add_mk, add_zero]
  change gaussianCovarianceJointCumulant C (F.insertion v) = _
  conv_lhs => rw [hsplit, firstTreeCumulant_expand_choices]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro χ _
  by_cases hχ : ∀ i, index.symm i ∈ Set.range D.external → i ∈ χ
  · rw [ite_eq_left hχ]
    congr 2
    funext i
    by_cases hi : index.symm i ∈ Set.range D.external
    · simp only [Finset.piecewise, ite_eq_left (hχ i hi), b, v, planeSelectionVector,
        dite_eq_left hi, planeSelectionRole, ite_eq_left hi, firstTreeRoleVectors]
    · by_cases h : i ∈ χ
      · simp only [Finset.piecewise, ite_eq_left h, b, planeSelectionRole,
          ite_eq_right hi, firstTreeRoleVectors, id_eq]
      · simp only [Finset.piecewise, ite_eq_right h, wh, planeSelectionRole,
          ite_eq_right hi, firstTreeRoleVectors, id_eq]
  · rw [ite_eq_right hχ, ← firstTreeCumulantMultilinear_apply]
    push Not at hχ
    obtain ⟨i, hi, hn⟩ := hχ
    exact (firstTreeCumulantMultilinear C F).map_coord_zero i
      (by simp only [Finset.piecewise, ite_eq_right hn, wh, ite_eq_left hi])

end TiltedIsing.Impl.Reference.GMT17Native
