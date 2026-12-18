-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined
public import TiltedIsing.Impl.Interface.SupportConnectivity
public import TiltedIsing.Impl.Interface.FirstFiberIncidence

/-! # Nearest-neighbor paths within lifted two-square neighborhoods

§3.2.1 [`sec:sos-histories`]; the proof of Lemma 3.24 [`lem:interface-components`]. Local finite neighborhoods are used
along paths inside the support. Nothing requires the entire periodic
lift of a connected quotient support to be connected.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos

/-- Neighborhood inclusion, also for infinite supports. -/
theorem nbhd2_mono_of_subset {D E : Set Square} (hDE : D ⊆ E) : nbhd2 D ⊆ nbhd2 E := by
  intro x hx
  obtain ⟨a,ha,hd⟩ := mem_nbhd2_exists hx
  exact mem_nbhd2_of_sqStarDist_le (hDE ha) hd

/-- The singleton neighborhood supplies a nearest-neighbor path to its center. -/
theorem nbhd2_path_to_center {D : Set Square} {x a : Square} (ha : a ∈ D)
    (hxa : sqStarDist x a ≤ 2) :
    Relation.ReflTransGen (fun u v => u ∈ nbhd2 D ∧ v ∈ nbhd2 D ∧ SqAdj u v) x a := by
  let F : Finset Square := {a}
  have hc : SqStarConnected (F : Set Square) := by
    intro u v hu hv
    have hu' : u = a := by simpa [F] using hu
    have hv' : v = a := by simpa [F] using hv
    subst u; subst v; exact .refl
  have hx : x ∈ nbhd2 (F : Set Square) := mem_nbhd2_of_sqStarDist_le (a := a) (by simp [F]) hxa
  have ha' : a ∈ nbhd2 (F : Set Square) :=
    mem_nbhd2_of_sqStarDist_le (a := a) (by simp [F]) (by simp [sqStarDist_eq_supDist])
  have hp := footprintNeighborhood_faceConnected F hc hx ha'
  have hs : (F : Set Square) ⊆ D := by
    intro z hz
    have he : z = a := by simpa [F] using hz
    exact he ▸ ha
  exact Relation.ReflTransGen.mono (fun _ _ h => ⟨nbhd2_mono_of_subset hs h.1,
    nbhd2_mono_of_subset hs h.2.1, h.2.2⟩) _ _ hp

/-- A supported star step can be split into face steps entirely in the same
radius-two neighborhood. -/
theorem nbhd2_path_of_starStep {D : Set Square} {a b : Square}
    (ha : a ∈ D) (hb : b ∈ D) (hab : SqStarAdj a b) :
    Relation.ReflTransGen (fun u v => u ∈ nbhd2 D ∧ v ∈ nbhd2 D ∧ SqAdj u v) a b := by
  let F : Finset Square := {a,b}
  have hc : SqStarConnected (F : Set Square) := by
    intro u v hu hv
    have hu' : u = a ∨ u = b := by simpa [F] using hu
    have hv' : v = a ∨ v = b := by simpa [F] using hv
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact .refl
    · exact .single ⟨by simp [F], by simp [F], hab⟩
    · exact .single ⟨by simp [F], by simp [F], sqStarGraph.adj_symm hab⟩
    · exact .refl
  have hself (c : Square) (hc : c ∈ F) : c ∈ nbhd2 (F : Set Square) :=
    mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist])
  have hp := footprintNeighborhood_faceConnected F hc (hself a (by simp [F]))
    (hself b (by simp [F]))
  have hs : (F : Set Square) ⊆ D := by
    intro z hz
    have he : z = a ∨ z = b := by simpa [F] using hz
    rcases he with rfl | rfl
    · exact ha
    · exact hb
  exact Relation.ReflTransGen.mono (fun _ _ h => ⟨nbhd2_mono_of_subset hs h.1,
    nbhd2_mono_of_subset hs h.2.1, h.2.2⟩) _ _ hp

/-- A path inside a support gives a face path inside its two-square neighborhood. -/
theorem nbhd2_path_of_starPath {D : Set Square} {a b : Square}
    (hp : Relation.ReflTransGen (fun x y => x ∈ D ∧ y ∈ D ∧ SqStarAdj x y) a b) :
    Relation.ReflTransGen (fun x y => x ∈ nbhd2 D ∧ y ∈ nbhd2 D ∧ SqAdj x y) a b := by
  induction hp with
  | refl => exact .refl
  | tail hp hab ih => exact ih.trans (nbhd2_path_of_starStep hab.1 hab.2.1 hab.2.2)

end TiltedIsing.Impl.Interface
