-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.GraphSurfacePaths

/-! # Every face of a graph footprint joins its reference dot

§3.2.1 [`sec:sos-histories`]; the proof of Lemma 3.24 [`lem:interface-components`]. All paths are in the induced
physical face graph of the footprint. No positivity assumption on
transverse walls or monotonicity in the transverse coordinates is used.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge

@[simp] theorem axisColumnCube_eta (i : Fin 3) (c : Cube) :
    axisColumnCube i (axisPlanePoint i c) (cubeCoord c i) = c := by
  fin_cases i <;> rfl

/-- The oriented face at every selected column joins that column's dot by
an interval of its complete wall (§3.2.1 [`sec:sos-histories`]). -/
theorem axisReferenceFootprint_faceToDot (i : Fin 3) (σ : Cube → Bool)
    (h : Square → ℤ) (hg : AxisHeightGraph i σ h) (N : Set Square)
    (q : OrientedReferenceFace) (hq : q ∈ axisReferenceFootprint i σ N) :
    PatchFaceReach (axisReferenceFootprint i σ N) q
      (axisColumnDot i (axisPlanePoint i q.1.1) (h (axisPlanePoint i q.1.1))) := by
  let v := axisPlanePoint i q.1.1
  let k := cubeCoord q.1.1 i
  have he : axisColumnCube i v k = q.1.1 := axisColumnCube_eta i q.1.1
  have hv : v ∈ N := hq.2.1
  change PatchFaceReach (axisReferenceFootprint i σ N) q (axisColumnDot i v (h v))
  have ht : σ q.1.1 = decide (k < h v) := by rw [← he]; exact hg v k
  have hn : σ q.1.1 ≠ σ (q.1.1 + TiltedIsing.unitVec q.1.2) := hq.1.1
  by_cases hij : i = q.1.2
  · have hs : σ (q.1.1 + TiltedIsing.unitVec q.1.2) = decide (k + 1 < h v) := by
      rw [← hij, ← he, ← axisColumnCube_succ]; exact hg v (k + 1)
    have hk : k = h v - 1 := by
      rw [ht, hs] at hn
      by_cases hh : k < h v
      · have hh' : ¬ k + 1 < h v := by intro h'; simp [hh, h'] at hn
        omega
      · have hh' : ¬ k + 1 < h v := by omega
        simp [hh, hh'] at hn
    have hlabel : q.2 = true := by rw [← hq.1.2, ht]; simp [hk]
    have heq : q = axisColumnDot i v (h v) := by
      apply Prod.ext
      · exact Prod.ext (by change q.1.1 = axisColumnCube i v (h v - 1); rw [← hk]; exact he.symm) hij.symm
      · exact hlabel
    rw [heq]
    exact PatchFaceReach.refl (axisColumnDot_mem i σ h hg N v hv)
  · let w := axisColumnNeighbor i q.1.2 v
    have he' : axisColumnCube i w k = q.1.1 + TiltedIsing.unitVec q.1.2 := by
      rw [axisColumnCube_neighbor i q.1.2 hij, he]
    have hw : w ∈ N := by
      have hp := congrArg (axisPlanePoint i) he'
      rw [axisColumnCube_plane] at hp
      exact hp.symm ▸ hq.2.2
    have hs : σ (q.1.1 + TiltedIsing.unitVec q.1.2) = decide (k < h w) := by
      rw [← he']; exact hg w k
    have hk : min (h v) (h w) ≤ k ∧ k < max (h v) (h w) := by
      rw [ht, hs] at hn
      by_cases hvk : k < h v <;> by_cases hwk : k < h w <;>
        simp_all only [decide_true, decide_false, ne_eq, not_true_eq_false, Bool.true_eq_false,
          Bool.false_eq_true, not_false_eq_true] <;> omega
    have heq : q = axisColumnWall i q.1.2 v k (decide (k < h v)) :=
      Prod.ext (Prod.ext he.symm rfl) (hq.1.2.symm.trans ht)
    have hd := axisColumnDot_mem i σ h hg N v hv
    have hm := fun (l : ℤ) (hl : min (h v) (h w) ≤ l) (hl' : l < max (h v) (h w)) =>
      axisColumnWall_mem i q.1.2 hij σ h hg N v hv hw l ⟨hl, hl'⟩
    rw [heq]
    by_cases horder : h v ≤ h w
    · have hk₀ : h v ≤ k := (min_eq_left horder) ▸ hk.1
      have hk₁ : k < h w := (max_eq_right horder) ▸ hk.2
      have hstart := hm (h v) (by omega) (by omega)
      exact ((PatchFaceReach.of_adj hd hstart
        (axisColumnDot_wall_adj i q.1.2 hij v (h v) _)).trans
        (axisColumnWall_interval i q.1.2 hij _ v (fun l => decide (l < h v))
          (h v) k hk₀ (fun l hl hl' => hm l (by omega) (by omega)))).symm
    · have horder' : h w ≤ h v := le_of_not_ge horder
      have hk₀ : h w ≤ k := (min_eq_right horder') ▸ hk.1
      have hk₁ : k < h v := (max_eq_left horder') ▸ hk.2
      exact (axisColumnWall_interval i q.1.2 hij _ v (fun l => decide (l < h v))
        k (h v - 1) (by omega) (fun l hl hl' => hm l (by omega) (by omega))).trans
        ((PatchFaceReach.of_adj hd (hm (h v - 1) (by omega) (by omega))
          (axisColumnDot_lowerWall_adj i q.1.2 hij v (h v) _)).symm)

/-- Every nearest-neighbor square step is a positive or negative transverse
coordinate step for any sorting direction. -/
theorem sqAdj_axisNeighbor (i : Fin 3) (v w : Square) (hv : SqAdj v w) :
    (∃ j : Fin 3, i ≠ j ∧ w = axisColumnNeighbor i j v) ∨
      (∃ j : Fin 3, i ≠ j ∧ v = axisColumnNeighbor i j w) := by
  have hc : w = (v.1 + 1, v.2) ∨ w = (v.1, v.2 + 1) ∨
      v = (w.1 + 1, w.2) ∨ v = (w.1, w.2 + 1) := by
    have hh := hv
    unfold SqAdj at hh
    rcases v with ⟨a,b⟩; rcases w with ⟨c,d⟩
    simp only [Prod.mk.injEq]
    omega
  fin_cases i <;> rcases hc with hc | hc | hc | hc
  all_goals first
    | exact Or.inl ⟨0, by decide, by simpa [axisColumnNeighbor, axisColumnCube,
        axisDefectSupport.axisFiberBase, setCubeCoord, axisPlanePoint, TiltedIsing.unitVec,
        Prod.add_def] using hc⟩
    | exact Or.inl ⟨1, by decide, by simpa [axisColumnNeighbor, axisColumnCube,
        axisDefectSupport.axisFiberBase, setCubeCoord, axisPlanePoint, TiltedIsing.unitVec,
        Prod.add_def] using hc⟩
    | exact Or.inl ⟨2, by decide, by simpa [axisColumnNeighbor, axisColumnCube,
        axisDefectSupport.axisFiberBase, setCubeCoord, axisPlanePoint, TiltedIsing.unitVec,
        Prod.add_def] using hc⟩
    | exact Or.inr ⟨0, by decide, by simpa [axisColumnNeighbor, axisColumnCube,
        axisDefectSupport.axisFiberBase, setCubeCoord, axisPlanePoint, TiltedIsing.unitVec,
        Prod.add_def] using hc⟩
    | exact Or.inr ⟨1, by decide, by simpa [axisColumnNeighbor, axisColumnCube,
        axisDefectSupport.axisFiberBase, setCubeCoord, axisPlanePoint, TiltedIsing.unitVec,
        Prod.add_def] using hc⟩
    | exact Or.inr ⟨2, by decide, by simpa [axisColumnNeighbor, axisColumnCube,
        axisDefectSupport.axisFiberBase, setCubeCoord, axisPlanePoint, TiltedIsing.unitVec,
        Prod.add_def] using hc⟩

/-- Dot paths over a square path stay inside the selected graph footprint. -/
theorem axisReferenceFootprint_dotPath (i : Fin 3) (σ : Cube → Bool)
    (h : Square → ℤ) (hg : AxisHeightGraph i σ h) (N : Set Square)
    {v w : Square} (hv : v ∈ N)
    (hp : Relation.ReflTransGen (fun a b => a ∈ N ∧ b ∈ N ∧ SqAdj a b) v w) :
    PatchFaceReach (axisReferenceFootprint i σ N)
      (axisColumnDot i v (h v)) (axisColumnDot i w (h w)) := by
  induction hp with
  | refl => exact PatchFaceReach.refl (axisColumnDot_mem i σ h hg N v hv)
  | @tail a b hp hab ih =>
    apply ih.trans
    rcases sqAdj_axisNeighbor i a b hab.2.2 with ⟨j,hij,he⟩ | ⟨j,hij,he⟩
    · subst b
      exact axisReferenceFootprint_neighborDots i j hij σ h hg N a hab.1 hab.2.1
    · subst a
      exact (axisReferenceFootprint_neighborDots i j hij σ h hg N b hab.2.1 hab.1).symm

/-- The physical face footprint of an arbitrary graph is connected over a
nonempty nearest-neighbor connected set of columns (§3.2.1 [`sec:sos-histories`]).
The separate periodic argument must apply this locally and pass to orbits. -/
theorem axisReferenceFootprint_connected_of_columnPaths (i : Fin 3) (σ : Cube → Bool)
    (h : Square → ℤ) (hg : AxisHeightGraph i σ h) (N : Set Square)
    (hne : N.Nonempty) (hN : SortingPlaneFaceConnected N) :
    (physicalFaceGraph.induce (axisReferenceFootprint i σ N)).Connected := by
  obtain ⟨v,hv⟩ := hne
  letI : Nonempty ↥(axisReferenceFootprint i σ N) := ⟨⟨_, axisColumnDot_mem i σ h hg N v hv⟩⟩
  refine ⟨?_⟩
  intro q r
  have hq := axisReferenceFootprint_faceToDot i σ h hg N q.val q.property
  have hr := axisReferenceFootprint_faceToDot i σ h hg N r.val r.property
  have hp := axisReferenceFootprint_dotPath i σ h hg N q.property.2.1
    (hN q.property.2.1 r.property.2.1)
  exact (hq.trans (hp.trans hr.symm)).choose_spec.choose_spec

end TiltedIsing.Impl.Interface
