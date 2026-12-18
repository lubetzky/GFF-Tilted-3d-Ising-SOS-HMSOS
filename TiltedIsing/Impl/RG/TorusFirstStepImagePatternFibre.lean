-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesLiftComparison
public import TiltedIsing.Impl.RG.TorusFirstStepImageRootedLift
import TiltedIsing.Impl.RG.BulkFirstStepTranslationCarrier
import TiltedIsing.Impl.Lozenge.SurfaceToPeriodicMatching
import Mathlib.Tactic

/-! # The period shifts of the regular planar input patterns -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped Classical

private theorem periodTranslate_edgeProjection (T : RGTorusShape)
    (d : rgPeriodLattice T.basis) (e : HexVertex × HexVertex) (hb : e.1.2 = true) :
    rgPlanarEdgeOrbit T (rgTranslatePlanarEdge d.val e) = rgPlanarEdgeOrbit T e := by
  have hb' : (rgTranslatePlanarEdge d.val e).1.2 = true := hb
  simp only [rgPlanarEdgeOrbit, hb, hb', ite_true]
  apply Prod.ext
  · apply Subtype.ext
    exact (quotientHex_eq_iff _ _ _).2
      ⟨by simpa [rgTranslatePlanarEdge, translateHex, add_sub_cancel_left] using d.property, rfl⟩
  · have h := edgeOrientation_gridTriangleTranslate 1 d.val e.1 e.2
    have htrans : gridTriangleTranslate 1 d.val = translateHex d.val := by
      funext x
      rcases x with ⟨p, b⟩
      change ((p.1 + (1 : ℤ) * d.val.1, p.2 + (1 : ℤ) * d.val.2), b) = (p + d.val, b)
      simp only [one_mul]
      rfl
    simpa only [rgTranslatePlanarEdge, htrans] using h

/-- Over an embedded pattern the planar lifts are in bijection with the
period subgroup. The same quotient pattern and every one of its lifts
occur exactly once in this parametrization. -/
noncomputable def torusFirstStep_planarPatternFibreEquiv
    (T : RGTorusShape) (P : RGPlanarPattern)
    (hinj : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord)) :
    rgPeriodLattice T.basis ≃ {Q : RGPlanarPattern //
      (rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T) =
        (rgPlanarPatternEdges Q).image (rgPlanarEdgeOrbit T)} := by
  classical
  let L := rgPeriodLattice T.basis
  let F := {Q : RGPlanarPattern //
    (rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T) =
      (rgPlanarPatternEdges Q).image (rgPlanarEdgeOrbit T)}
  let f (d : L) : F := ⟨firstBulkTranslatePattern (-d.val) P, by
    symm
    have he : rgPlanarPatternEdges (firstBulkTranslatePattern (-d.val) P) =
        (rgPlanarPatternEdges P).image (rgTranslatePlanarEdge (-d.val)) :=
      firstBulkTranslatePattern_edges _ _
    rw [he, Finset.image_image]
    apply Finset.image_congr
    intro e he
    exact periodTranslate_edgeProjection T (-d) e (P.blackFirst e (P.2.1.mem_toFinset.mp he))⟩
  have hex (Q : F) : ∃! d : L, P.1.1 = Set.image (rgTranslatePlanarEdge d.val) Q.val.1.1 :=
    torusFirstStep_planarPeriodTranslate_of_liftChart T P Q.val hinj Q.property
  choose g hf hg using hex
  have hshift (Q : F) : firstBulkTranslatePattern (g Q).val Q.val = P := by
    apply Subtype.ext
    apply Subtype.ext
    exact (firstBulkTranslatePattern_set _ _).trans (hf Q).symm
  refine ⟨f, g, ?_, ?_⟩
  · intro d
    symm
    apply hg (f d)
    have he : firstBulkTranslatePattern d.val (f d).val = P := by
      simpa only [f, neg_neg] using firstBulkTranslatePattern_inverse (-d.val) P
    exact (congrArg (fun Q : RGPlanarPattern => Q.1.1) he).symm.trans
      (firstBulkTranslatePattern_set _ _)
  · intro Q
    apply Subtype.ext
    change firstBulkTranslatePattern (-(g Q).val) P = Q.val
    exact (congrArg (firstBulkTranslatePattern (-(g Q).val)) (hshift Q).symm).trans
      (firstBulkTranslatePattern_inverse (g Q).val Q.val)

/-- Choosing one regular chart per input gives independent period shifts
on the full ordered tuple, with its vertex labels preserved. -/
noncomputable def torusFirstStep_planarTupleFibreEquiv
    (T : RGTorusShape) {r : ℕ} (P : Fin (r + 1) → RGPlanarPattern)
    (hinj : ∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (P v)) : Set HexCoord)) :
    (Fin (r + 1) → rgPeriodLattice T.basis) ≃
      ((v : Fin (r + 1)) → {Q : RGPlanarPattern //
        (rgPlanarPatternEdges (P v)).image (rgPlanarEdgeOrbit T) =
          (rgPlanarPatternEdges Q).image (rgPlanarEdgeOrbit T)}) :=
  Equiv.piCongrRight (fun v => torusFirstStep_planarPatternFibreEquiv T (P v) (hinj v))

/-- For a regular ordered tuple, the input and output lifts can be
replaced by independent tree-line and external-line shifts. The first
external position stays pinned, and each line can use either orientation. -/
noncomputable def torusFirstStep_patternJointImageEquiv
    (T : RGTorusShape) {r d : ℕ} (P : Fin (r + 1) → RGPlanarPattern)
    (hinj : ∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (P v)) : Set HexCoord))
    {parent : Fin r → Fin (r + 1)} (R : FirstTreeTopologicalRelabelling parent)
    (owner : Fin (d + 1) → Fin (r + 1))
    (treeForward : Fin r → Bool) (externalForward : Fin (d + 1) → Bool) :
    let Γ := rgPeriodLattice T.basis
    (((v : Fin (r + 1)) → {Q : RGPlanarPattern //
        (rgPlanarPatternEdges (P v)).image (rgPlanarEdgeOrbit T) =
          (rgPlanarPatternEdges Q).image (rgPlanarEdgeOrbit T)}) × (Fin d → Γ)) ≃
      ((Fin r → Γ) × (Fin (d + 1) → Γ)) := by
  intro Γ
  let reverse (b : Bool) : Γ ≃ Γ := if b then Equiv.refl _ else Equiv.neg _
  let e₁ := (torusFirstStep_planarTupleFibreEquiv T P hinj).symm
  -- The unique shift supplied by the fibre equivalence sends the lift
  -- back to the chosen representative. Negate it to lift the representative.
  let e₂ := e₁.trans (Equiv.piCongrRight fun _ => Equiv.neg Γ)
  let e₃ := torusFirstStep_rootedLineLiftEquiv (G := Γ) R owner
  let e₄ := (Equiv.piCongrRight fun i => reverse (treeForward i)).prodCongr
    (Equiv.piCongrRight fun i => reverse (externalForward i))
  exact ((e₂.prodCongr (Equiv.refl (Fin d → Γ))).trans e₃).trans e₄

/-- The tree projection uses the difference of the two actual physical
lifts in the indicated orientation. -/
theorem torusFirstStep_patternJointImageEquiv_treeApply
    (T : RGTorusShape) {r d : ℕ} (P : Fin (r + 1) → RGPlanarPattern)
    (hinj : ∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (P v)) : Set HexCoord))
    {parent : Fin r → Fin (r + 1)} (R : FirstTreeTopologicalRelabelling parent)
    (owner : Fin (d + 1) → Fin (r + 1))
    (treeForward : Fin r → Bool) (externalForward : Fin (d + 1) → Bool)
    (Q : (v : Fin (r + 1)) → {Q : RGPlanarPattern //
      (rgPlanarPatternEdges (P v)).image (rgPlanarEdgeOrbit T) =
        (rgPlanarPatternEdges Q).image (rgPlanarEdgeOrbit T)})
    (z : Fin d → rgPeriodLattice T.basis) (i : Fin r) :
    let shift (v : Fin (r + 1)) := -((torusFirstStep_planarTupleFibreEquiv T P hinj).symm Q v)
    (torusFirstStep_patternJointImageEquiv T P hinj R owner treeForward externalForward
      (Q, z)).1 i =
      if treeForward i then shift i.succ - shift (parent i) else shift (parent i) - shift i.succ := by
  intro shift
  unfold torusFirstStep_patternJointImageEquiv
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.piCongrRight_apply,
    Equiv.refl_apply, torusFirstStep_rootedLineLiftEquiv_apply]
  change (if treeForward i then Equiv.refl _ else Equiv.neg _)
    (shift i.succ - shift (parent i)) = _
  by_cases h : treeForward i = true
  · simp [h]
  · simp [h, neg_sub]

/-- The external projection uses the displacement from its owner to
the corresponding lifted output, reversed when the line is oriented
toward the owner. This also applies to the distinguished output at zero. -/
theorem torusFirstStep_patternJointImageEquiv_externalApply
    (T : RGTorusShape) {r d : ℕ} (P : Fin (r + 1) → RGPlanarPattern)
    (hinj : ∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (P v)) : Set HexCoord))
    {parent : Fin r → Fin (r + 1)} (R : FirstTreeTopologicalRelabelling parent)
    (owner : Fin (d + 1) → Fin (r + 1))
    (treeForward : Fin r → Bool) (externalForward : Fin (d + 1) → Bool)
    (Q : (v : Fin (r + 1)) → {Q : RGPlanarPattern //
      (rgPlanarPatternEdges (P v)).image (rgPlanarEdgeOrbit T) =
        (rgPlanarPatternEdges Q).image (rgPlanarEdgeOrbit T)})
    (z : Fin d → rgPeriodLattice T.basis) (i : Fin (d + 1)) :
    let shift (v : Fin (r + 1)) := -((torusFirstStep_planarTupleFibreEquiv T P hinj).symm Q v)
    let out := Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 z
    (torusFirstStep_patternJointImageEquiv T P hinj R owner treeForward externalForward
      (Q, z)).2 i =
      if externalForward i then out i - shift (owner i) else shift (owner i) - out i := by
  intro shift out
  unfold torusFirstStep_patternJointImageEquiv
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.piCongrRight_apply,
    Equiv.refl_apply, torusFirstStep_rootedLineLiftEquiv_apply]
  change (if externalForward i then Equiv.refl _ else Equiv.neg _)
    (out i - shift (owner i)) = _
  by_cases h : externalForward i = true
  · simp [h]
  · simp [h, neg_sub]

end TiltedIsing.Impl.RG
