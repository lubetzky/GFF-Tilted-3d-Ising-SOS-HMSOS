-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.ColumnComponent

/-! # Vertical displacement in separated cylinder patches

The interval argument of the proof of Lemma 3.18 [`lem:sos-column-component`] on the matching period lattice of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}

/-- A spin changed by a patched family lies on a support in that actual family. -/
theorem cyl_patch_changed_spin_support {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (CylAxisDefect P i τ)) (hF : CylAxisDefectFamilySeparated F)
    (c : Cube) (hc : combineCylAxisDefectFamily P i τ F hF c ≠ τ c) :
    ∃ d ∈ F, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support := by
  by_contra hn
  push Not at hn
  exact hc (combineCylAxisDefectFamily_eq_off_support F hF c hn)

/-- A line of consecutive lifted squares covered by separated supports belongs to
one family member. No injectivity of the projection to the torus is needed. -/
theorem cyl_separated_family_interval_one_member {i : Fin 3}
    {τ : Cube → Bool} (F : Finset (CylAxisDefect P i τ))
    (hF : CylAxisDefectFamilySeparated F) (v : ℤ → Square) (a b : ℤ) (hab : a < b)
    (hadj : ∀ k, SqStarAdj (v k) (v (k + 1)))
    (hcover : ∀ k, a ≤ k → k < b → ∃ d ∈ F, v k ∈ cylAxisSupportLift P i d.support) :
    ∃ d ∈ F, ∀ k, a ≤ k → k < b → v k ∈ cylAxisSupportLift P i d.support := by
  obtain ⟨d, hd, had⟩ := hcover a le_rfl hab
  refine ⟨d, hd, ?_⟩
  intro k hk
  induction k, hk using Int.leInduction with
  | base => exact fun _ => had
  | succ k hk ih =>
    intro hkb
    have hkd := ih (by omega)
    obtain ⟨e, he, hke⟩ := hcover (k + 1) (by omega) hkb
    have hed : e = d := by
      by_contra hne
      exact hF d hd e he (Ne.symm hne) _ hkd _ hke
        (Or.inr ⟨v k, v (k + 1), rfl, rfl, hadj k⟩)
    simpa [hed] using hke

/-- One inverse horizontal sorting step of graph surfaces: all changed cubes over
one physical column lie in a single actual defect. Its reference footprint contains
the horizontal face at the reference height (the proof of Lemma 3.18 [`lem:sos-column-component`]). -/
theorem cyl_graph_patch_column_displacement (i : Fin 3)
    (hi : i = 0 ∨ i = 1) (σ τ : Cube → Bool)
    (hσ : IsGraphConfiguration σ) (hτ : IsGraphConfiguration τ)
    (F : Finset (CylAxisDefect P i τ)) (hF : CylAxisDefectFamilySeparated F)
    (hpatch : σ = combineCylAxisDefectFamily P i τ F hF) (z : Square)
    (hne : TiltedIsing.columnHeight σ z ≠ TiltedIsing.columnHeight τ z) :
    ∃ d ∈ F,
      (∀ k, σ (z.1, z.2, k) ≠ τ (z.1, z.2, k) →
        axisPlanePoint i (z.1, z.2, k) ∈ cylAxisSupportLift P i d.support) ∧
      columnReferenceFace τ z ∈ axisReferenceFootprint i τ (nbhd2 (cylAxisSupportLift P i d.support)) := by
  let a := min (TiltedIsing.columnHeight σ z) (TiltedIsing.columnHeight τ z)
  let b := max (TiltedIsing.columnHeight σ z) (TiltedIsing.columnHeight τ z)
  have hab : a < b := by dsimp [a, b]; omega
  obtain ⟨d, hd, hdk⟩ := cyl_separated_family_interval_one_member F hF
    (fun k => axisPlanePoint i (z.1, z.2, k)) a b hab (by
      intro k
      rcases hi with rfl | rfl <;>
        simp [axisPlanePoint, SqStarAdj, Prod.ext_iff]) (by
      intro k hak hkb
      apply cyl_patch_changed_spin_support F hF
      rw [← hpatch]
      exact (graph_spin_ne_iff_interval σ τ hσ hτ z k).mpr ⟨hak, hkb⟩)
  refine ⟨d, hd, ?_, columnReferenceFace_mem τ hτ z, ?_, ?_⟩
  · intro k hk
    have hk' := (graph_spin_ne_iff_interval σ τ hσ hτ z k).mp hk
    exact hdk k hk'.1 hk'.2
  all_goals
    let k := if TiltedIsing.columnHeight σ z < TiltedIsing.columnHeight τ z
      then TiltedIsing.columnHeight τ z - 1 else TiltedIsing.columnHeight τ z
    have hk : a ≤ k ∧ k < b := by dsimp [a, b, k]; split <;> omega
    apply mem_nbhd2_of_sqStarDist_le (hdk k hk.1 hk.2)
    rcases hi with rfl | rfl <;>
      simp [columnReferenceFace, axisPlanePoint, TiltedIsing.unitVec, sqStarDist_eq_supDist, k] <;>
      split <;> simp <;> omega

/-- In a separated patch, a member's changed spin is a changed spin of the patch. -/
theorem cyl_patch_changed_spin_of_member {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (CylAxisDefect P i τ)) (hF : CylAxisDefectFamilySeparated F)
    (d : CylAxisDefect P i τ) (hd : d ∈ F) (c : Cube)
    (hc : d.configuration c ≠ τ c) :
    combineCylAxisDefectFamily P i τ F hF c ≠ τ c := by
  have hmem := d.supportLiftEq ▸ axisDefectSupport_of_spin_ne i _ _ c hc
  rwa [combineCylAxisDefectFamily_eq_on_support F hF d hd c hmem]

/-- If all changed cubes on a column lie in one support, every defect
changing that column is that member of the separated family. -/
theorem cyl_patch_column_member_unique {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (CylAxisDefect P i τ)) (hF : CylAxisDefectFamilySeparated F)
    (d : CylAxisDefect P i τ) (hd : d ∈ F) (z : Square)
    (hall : ∀ k, combineCylAxisDefectFamily P i τ F hF (z.1, z.2, k) ≠ τ (z.1, z.2, k) →
      axisPlanePoint i (z.1, z.2, k) ∈ cylAxisSupportLift P i d.support)
    (e : CylAxisDefect P i τ) (he : e ∈ F)
    (hchange : ∃ k : ℤ, e.configuration (z.1, z.2, k) ≠ τ (z.1, z.2, k)) : e = d := by
  obtain ⟨k, hk⟩ := hchange
  have hkd := hall k (cyl_patch_changed_spin_of_member F hF e he _ hk)
  have hke := e.supportLiftEq ▸ axisDefectSupport_of_spin_ne i _ _ _ hk
  by_contra hne
  exact hF e he d hd hne _ hke _ hkd (Or.inl rfl)

/-- The new horizontal face at a displaced graph height is created by the
same member that carries the whole vertical displacement (the proof of Lemma 3.18 [`lem:sos-column-component`]). -/
theorem cyl_graph_patch_displaced_face_created (i : Fin 3)
    (σ τ : Cube → Bool) (hσ : IsGraphConfiguration σ) (hτ : IsGraphConfiguration τ)
    (F : Finset (CylAxisDefect P i τ)) (hF : CylAxisDefectFamilySeparated F)
    (hpatch : σ = combineCylAxisDefectFamily P i τ F hF)
    (z : Square) (hne : TiltedIsing.columnHeight σ z ≠ TiltedIsing.columnHeight τ z)
    (d : CylAxisDefect P i τ) (hd : d ∈ F)
    (hall : ∀ k, σ (z.1, z.2, k) ≠ τ (z.1, z.2, k) →
      axisPlanePoint i (z.1, z.2, k) ∈ cylAxisSupportLift P i d.support) :
    columnReferenceFace σ z ∈ cylAxisDefectAddedFaces d := by
  have hnot : columnReferenceFace σ z ∉ orientedReferenceFaces τ :=
    fun h => hne ((columnReferenceFace_mem_iff σ τ hτ z).mp h)
  have ht : axisPlanePoint i (columnReferenceFace σ z).1.1 ∈ cylAxisSupportLift P i d.support ∨
      axisPlanePoint i ((columnReferenceFace σ z).1.1 +
        TiltedIsing.unitVec (columnReferenceFace σ z).1.2) ∈ cylAxisSupportLift P i d.support := by
    by_cases hlt : TiltedIsing.columnHeight σ z < TiltedIsing.columnHeight τ z
    · apply Or.inr
      have hk := hall (TiltedIsing.columnHeight σ z)
        ((graph_spin_ne_iff_interval σ τ hσ hτ z _).mpr (by omega))
      simpa [columnReferenceFace, TiltedIsing.unitVec] using hk
    · apply Or.inl
      exact hall (TiltedIsing.columnHeight σ z - 1)
        ((graph_spin_ne_iff_interval σ τ hσ hτ z _).mpr (by omega))
  refine ⟨?_, hnot⟩
  apply (combineCylAxisDefectFamily_face_congr F hF d hd _ ht).mp
  rw [← hpatch]
  exact columnReferenceFace_mem σ hσ z

/-- A changed spin of a family patch has an actual changing family member. -/
theorem cyl_patch_changed_spin_member {i : Fin 3} {τ : Cube → Bool}
    (F : Finset (CylAxisDefect P i τ)) (hF : CylAxisDefectFamilySeparated F)
    (c : Cube) (hc : combineCylAxisDefectFamily P i τ F hF c ≠ τ c) :
    ∃ d ∈ F, d.configuration c ≠ τ c := by
  obtain ⟨d, hd, hcd⟩ := cyl_patch_changed_spin_support F hF c hc
  exact ⟨d, hd, by rwa [combineCylAxisDefectFamily_eq_on_support F hF d hd c hcd] at hc⟩

end
end TiltedIsing.Impl.Interface
