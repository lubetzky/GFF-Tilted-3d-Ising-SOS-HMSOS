-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstFootprint
public import TiltedIsing.Impl.Interface.GraphSurfaceFootprint
import TiltedIsing.Impl.Interface.AxisNeighborhoodPaths
import TiltedIsing.Impl.Interface.FirstFiberIncidence

/-! # Connectivity on the cover for the collar

The arguments stay in the collar of one lifted component, so they give
paths on the cover even on short quotients or for winding supports.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge

variable {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (i : Fin 3)

/-- The radius-two collar of one lifted star component is nearest-neighbor connected. -/
theorem cylLiftFirstCollar_faceConnected (D : Set (CylAxisSquareTorus P i)) (a : Square) :
    SortingPlaneFaceConnected (nbhd2 (cylLiftedSupportComponent P i D a)) := by
  let E := cylAxisSupportLift P i D
  let K := cylLiftedSupportComponent P i D a
  have hsym : Std.Symm (fun x y => x ∈ nbhd2 K ∧ y ∈ nbhd2 K ∧ SqAdj x y) :=
    ⟨fun x y h => ⟨h.2.1, h.1, (by
      unfold SqAdj at *
      rw [← Int.natAbs_neg (y.1 - x.1), ← Int.natAbs_neg (y.2 - x.2)]
      simpa only [neg_sub] using h.2.2)⟩⟩
  let : Std.Symm (fun x y => x ∈ nbhd2 K ∧ y ∈ nbhd2 K ∧ SqAdj x y) := hsym
  have toRoot {v : Square} (hv : v ∈ nbhd2 K) :
      Relation.ReflTransGen (fun x y => x ∈ nbhd2 K ∧ y ∈ nbhd2 K ∧ SqAdj x y) v a := by
    obtain ⟨b, hb, hd⟩ := mem_nbhd2_exists hv
    have hp : Relation.ReflTransGen (fun x y => x ∈ E ∧ y ∈ E ∧ SqStarAdj x y) a b := hb.2
    have lift (c : Square) (hc : c ∈ E) :
        Relation.ReflTransGen (fun x y => x ∈ E ∧ y ∈ E ∧ SqStarAdj x y) a c →
        Relation.ReflTransGen (fun x y => x ∈ K ∧ y ∈ K ∧ SqStarAdj x y) a c := by
      intro h
      clear hb hd hv hp
      induction h with
      | refl => exact .refl
      | @tail u v hu huv ih =>
        exact (ih huv.1).tail ⟨⟨huv.1, hu⟩, ⟨hc, hu.tail huv⟩, huv.2.2⟩
    exact (nbhd2_path_to_center hb hd).trans (symm (nbhd2_path_of_starPath (lift b hb.1 hp)))
  intro x y hx hy
  exact (toRoot hx).trans (symm (toRoot hy))

/-- Dots and complete walls connect every pair of oriented faces selected
by one lifted collar, in the physical cover. -/
theorem cylLiftFirstComponentFaces_connected (σ : Cube → Bool)
    (h : Square → ℤ) (hg : AxisHeightGraph i σ h)
    (D : Set (CylAxisSquareTorus P i)) {a : Square} (ha : a ∈ cylAxisSupportLift P i D) :
    (physicalFaceGraph.induce (cylLiftFirstComponentFaces P i σ D a)).Connected := by
  apply axisReferenceFootprint_connected_of_columnPaths i σ h hg
  · exact ⟨a, mem_nbhd2_of_sqStarDist_le ⟨ha, .refl⟩ (by simp [sqStarDist_eq_supDist])⟩
  · exact cylLiftFirstCollar_faceConnected P i D a

end TiltedIsing.Impl.Interface
