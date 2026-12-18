-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumSourceLifts
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingPlanarMark
import TiltedIsing.Impl.RG.TorusFirstTreesCommonIndex
import Mathlib.Tactic

/-! # Attach the source images to the original planar endpoint edges -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

private theorem sourceOrbit_eq_iff (T : RGTorusShape) (e f : CoefficientRgEdge) :
    rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e) =
      rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f) ↔
      e.2 = f.2 ∧ e.1 - f.1 ∈ rgPeriodLattice T.basis := by
  have hfst (a : CoefficientRgEdge) :
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge a)).1.val =
        quotientHex (rgPeriodLattice T.basis) (blackVertex a.1) := by
    simp [rgPlanarEdgeOrbit, torusFirstStepSourceEdge, blackVertex]
  have hsnd (a : CoefficientRgEdge) : (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge a)).2 = a.2 :=
    edgeOrientation_blackNeighbor _ _
  constructor
  · intro h
    have h₁ := congrArg (fun a : RGTorusEdgeOrbit T => a.1.val) h
    rw [hfst, hfst, quotientHex_eq_iff] at h₁
    exact ⟨(hsnd e).symm.trans ((congrArg Prod.snd h).trans (hsnd f)), h₁.1⟩
  · rintro ⟨hd, hp⟩
    refine Prod.ext (Subtype.ext ?_) ((hsnd e).trans (hd.trans (hsnd f).symm))
    rw [hfst, hfst, quotientHex_eq_iff]
    exact ⟨hp, rfl⟩

/-- At an embedded planar endpoint the original orientation identifies a
unique lifted edge for each assigned quotient source. Different labels
of the ordered allocation may select the same edge. Their incidence
offsets are consequently determined without collapsing those labels.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem vacuumSourceIncidence_exists_unique_of_embedded
    (T : RGTorusShape) {r m : ℕ} (p : Fin (r+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (hmark : ∀ j, rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e j)) ∈
      (p (owner j)).edges.image (rgPlanarEdgeOrbit T)) :
    ∃! a : Fin (m+1) → CoefficientRgEdge, ∀ j,
      torusFirstStepSourceEdge (a j) ∈ (p (owner j)).edges ∧
        (a j).2 = (e j).2 ∧ (a j).1 - (e j).1 ∈ rgPeriodLattice T.basis := by
  have h (j : Fin (m+1)) : ∃ a : CoefficientRgEdge,
      torusFirstStepSourceEdge a ∈ (p (owner j)).edges ∧
        a.2 = (e j).2 ∧ a.1 - (e j).1 ∈ rgPeriodLattice T.basis := by
    obtain ⟨x,hx,hproj⟩ := Finset.mem_image.mp (hmark j)
    obtain ⟨hadj,hblack,_,_⟩ := (p (owner j)).edges_spec hx
    let a : TorusFirstTreesPlanarSourceEdge := ⟨x,hadj,hblack⟩
    have he := a.toFirstSourceEdge_projects
    refine ⟨a.toFirstSourceEdge, he ▸ hx, (sourceOrbit_eq_iff T _ _).mp ?_⟩
    rw [he]
    exact hproj
  choose a ha using h
  refine ⟨a, ha, fun b hb => funext fun j => ?_⟩
  have hproj := ((sourceOrbit_eq_iff T _ _).mpr (hb j).2).trans
    ((sourceOrbit_eq_iff T _ _).mpr (ha j).2).symm
  have he := (p (owner j)).edges_spec (ha j).1
  have hf := (p (owner j)).edges_spec (hb j).1
  obtain ⟨h₁,h₂⟩ := torusFirstTrees_orbitEndpoints_eq_of_blackFirst T hf.1 he.1 hf.2.1 he.2.1 hproj
  exact torusFirstStepSourceEdge_injective (Prod.ext (hi _ hf.2.2.1 he.2.2.1 h₁)
    (hi _ hf.2.2.2 he.2.2.2 h₂))

/-- The source coordinate moved by its relative image is the selected edge
moved by its endpoint's period. This is the incidence equation for the
source-rooted change of variables, including repeated and split marks. -/
theorem vacuumSourceLifts_incidence
    (T : RGTorusShape) {r m : ℕ} (e a : Fin (m+1) → CoefficientRgEdge)
    (owner : Fin (m+1) → Fin (r+1))
    (h : ∀ j, (a j).2 = (e j).2 ∧ (a j).1 - (e j).1 ∈ rgPeriodLattice T.basis) :
    let Γ := rgPeriodLattice T.basis
    let offset (j : Fin (m+1)) : Γ := ⟨(a j).1 - (e j).1, (h j).2⟩
    ∀ (u : VacuumSourceLifts Γ owner offset) (j : Fin (m+1)),
      ((e j).1 + (Fin.cons (α := fun _ => Γ) 0 u.val.2 j).val, (e j).2) =
        ((a j).1 + (u.val.1 (owner j)).val, (a j).2) := by
  intro Γ offset u j
  have hshift := congrArg Subtype.val (u.property j)
  change (Fin.cons (α := fun _ => Γ) 0 u.val.2 j).val - (u.val.1 (owner j)).val =
    (a j).1 - (e j).1 at hshift
  refine Prod.ext ?_ (h j).1.symm
  have hv := congrArg (· + (u.val.1 (owner j)).val) hshift
  rw [sub_add_cancel] at hv
  change (e j).1 + (Fin.cons (α := fun _ => Γ) 0 u.val.2 j).val =
    (a j).1 + (u.val.1 (owner j)).val
  rw [hv]
  abel

end TiltedIsing.Impl.RG.Packet3

