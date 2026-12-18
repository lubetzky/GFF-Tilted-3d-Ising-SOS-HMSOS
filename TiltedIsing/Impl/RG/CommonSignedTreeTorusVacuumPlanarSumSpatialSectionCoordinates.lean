-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterLabelledLog
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterMarkedAmbient
import Mathlib.Tactic

/-! # Compatible finite site and spatial jet indices with arbitrary enumeration -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

/-- A fixed physical window can be put on one finite site carrier,
including when the window is empty. -/
theorem vacuumPlanarSpatial_exists_windowSite (window : Finset HexVertex) :
    ∃ (n : ℕ) (s : Fin n → Pt) (loc : HexVertex → Fin n),
      ∀ x ∈ window, s (loc x) = torusFirstStepModeCoordinates x.1 := by
  classical
  let m := Fintype.card window
  let e : window ≃ Fin m := Fintype.equivFin _
  let s (j : Fin (m+1)) : Pt := if h : j.val < m then
    torusFirstStepModeCoordinates (e.symm ⟨j.val,h⟩).val.1 else 0
  let loc (x : HexVertex) : Fin (m+1) :=
    if hx : x ∈ window then (e ⟨x,hx⟩).castSucc else Fin.last m
  refine ⟨m+1,s,loc,fun x hx => ?_⟩
  simp only [s, loc, dite_eq_left hx, Fin.val_castSucc, dite_eq_left (e ⟨x,hx⟩).isLt]
  rw [e.symm_apply_apply]

/-- One prefix contains the chosen spatial section in both reflected
colours, and its numerical site indices also contain that section. -/
theorem vacuumPlanarSpatial_exists_compatiblePrefix (sites : ℕ ≃ HexCoord) (V : Finset Pt) :
    ∃ d, (∀ x : Fin 2 × V,
      vacuumPlanarSpatial_originalOccurrence V x ∈ firstTreeWindowSupport sites d) ∧
      ∀ x : V, sites.symm (-x.val) < d := by
  classical
  let occ := vacuumPlanarSpatial_originalOccurrence V
  let S := Finset.univ.image occ
  have hS : FirstTreePhysicalSupport S := by
    intro x hx
    obtain ⟨⟨a,y⟩,_,rfl⟩ := Finset.mem_image.mp hx
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  let d := firstTreeSupportWindowSize sites S
  refine ⟨d,fun x => firstTreePhysicalSupport_subset_window sites S hS
    (Finset.mem_image_of_mem occ (Finset.mem_univ x)),fun x => ?_⟩
  have h := Finset.le_sup (f := fun u : FieldOccurrence => sites.symm u.2+1)
    (Finset.mem_image_of_mem occ (Finset.mem_univ ((0 : Fin 2),x)))
  change sites.symm (-x.val)+1 ≤ d at h
  exact Nat.lt_of_succ_le h

/-- The actual outer prefix lift produces the physical zero-jet
coefficient matrices used in the absorbed site limit. -/
theorem vacuumPlanarSpatial_sectionLift_eq_physical
    {I : Type*} {n d m : ℕ} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData I C) (z : I) (s : Fin n → Pt)
    (sites : ℕ ≃ Pt) (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) (p : Fin 2 → ℝ × ℝ)
    (hV : ∀ x : V, sites.symm (-x.val) < d) :
    let site (j : Fin d) := -firstTreeWindowSite sites d j
    let B₀ (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ) * K.externalKernel z (s u - site j)
    let W₀ (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (site j - s u)
    let B (i : Fin n) (x : V) := (Real.sqrt C.scale : ℂ) * K.externalKernel z (s i-x.val)
    let W (i : Fin n) (x : V) := (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (x.val-s i)
    let project := (vacuumPlanarSpatial_outerSubstitution V p (vacuumPlanarSpatial_jetGenerator ix)).comp
      (initialEndpoint_windowGeneratorMap sites d)
    project.comp (firstStepGaussianLinearGeneratorMap B₀ W₀) =
      firstStepGaussianLinearGeneratorMap (vacuumPlanarSpatial_sectionLiftWeights V ix p 0 B)
        (vacuumPlanarSpatial_sectionLiftWeights V ix p 1 W) := by
  intro site B₀ W₀ B W project
  have hs (x : V) : site ⟨sites.symm (-x.val),hV x⟩ = x.val := by
    simp only [site, firstTreeWindowSite, sites.apply_symm_apply, neg_neg]
  exact vacuumPlanarSpatial_sectionLift_eq_generatorMap sites V ix p hV B W B₀ W₀
    (fun i x => congrArg (fun y => (Real.sqrt C.scale : ℂ) * K.externalKernel z (s i-y)) (hs x))
    (fun i x => congrArg (fun y => (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (y-s i)) (hs x))

end TiltedIsing.Impl.RG.Packet3

