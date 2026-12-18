-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarLiftCubes

/-! # Covariance of the planar relative coordinates under arbitrary translations

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (all coordinates of a group record are relative
to the site).  The period versions (`planarComponent_translate`, `planarRelativePattern_add_period`,
`planarRelativeCubeFinset_add_period`) move a footprint by a lattice vector, which fixes the footprint
in the quotient.  Here the footprint `S` of quotient triangles is translated by an arbitrary hexagonal
vector `z` (`qHexTranslate L z S`), and the planar component, planarity at the site, relative pattern,
relative sites and relative cubes are shown to be covariant: moving the site by `z` (and the reference
cube by `t` with `diagProj t = z`) does not change any offset.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Ising
open scoped Classical

noncomputable section

variable {L : AddSubgroup HexCoord}

/-- The translate of a set of quotient triangles by the hexagonal vector `z`. -/
def qHexTranslate (L : AddSubgroup HexCoord) (z : HexCoord) (S : Set (QuotientHexVertex L)) :
    Set (QuotientHexVertex L) :=
  {q | (q.1 - QuotientAddGroup.mk z, q.2) ∈ S}

theorem translateHex_mem_planarPreimage_iff (S : Set (QuotientHexVertex L)) (z : HexCoord)
    (v : HexVertex) :
    translateHex z v ∈ planarPreimage L (qHexTranslate L z S) ↔ v ∈ planarPreimage L S := by
  simp [planarPreimage, qHexTranslate, quotientHex, translateHex, QuotientAddGroup.mk_add]

theorem planarStep_translateHex_iff (S : Set (QuotientHexVertex L)) (z : HexCoord)
    (a b : HexVertex) :
    planarStep L (qHexTranslate L z S) (translateHex z a) (translateHex z b) ↔
      planarStep L S a b := by
  unfold planarStep
  rw [translateHex_mem_planarPreimage_iff, translateHex_mem_planarPreimage_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h => ?_, honeycomb_adj_translateHex z⟩)
  have := honeycomb_adj_translateHex (-z) h
  simpa only [translateHex_neg_translateHex] using this

theorem translateHex_mem_planarComponent_iff (S : Set (QuotientHexVertex L)) (z : HexCoord)
    (v₀ w : HexVertex) :
    translateHex z w ∈ planarComponent L (qHexTranslate L z S) (translateHex z v₀) ↔
      w ∈ planarComponent L S v₀ := by
  unfold planarComponent
  simp only [Set.mem_ofPred_eq]
  refine and_congr (translateHex_mem_planarPreimage_iff S z v₀) ⟨fun hw => ?_, fun hw => ?_⟩
  · have key : ∀ y, Relation.ReflTransGen (planarStep L (qHexTranslate L z S))
        (translateHex z v₀) y →
        Relation.ReflTransGen (planarStep L S) v₀ (translateHex (-z) y) := by
      intro y hy
      induction hy with
      | refl => rw [translateHex_neg_translateHex]
      | @tail y y' _ hstep ih =>
        refine ih.tail ?_
        have e1 : y = translateHex z (translateHex (-z) y) := (translateHex_translateHex_neg z y).symm
        have e2 : y' = translateHex z (translateHex (-z) y') :=
          (translateHex_translateHex_neg z y').symm
        rw [e1, e2] at hstep
        exact (planarStep_translateHex_iff S z _ _).1 hstep
    simpa [translateHex_neg_translateHex] using key _ hw
  · exact Relation.ReflTransGen.lift (translateHex z)
      (fun a b h => (planarStep_translateHex_iff S z a b).2 h) _ _ hw

theorem planarComponent_qHexTranslate (S : Set (QuotientHexVertex L)) (z : HexCoord)
    (v₀ : HexVertex) :
    planarComponent L (qHexTranslate L z S) (translateHex z v₀) =
      translateHex z '' planarComponent L S v₀ := by
  ext v
  constructor
  · intro hv
    refine ⟨translateHex (-z) v, ?_, translateHex_translateHex_neg z v⟩
    rw [← translateHex_mem_planarComponent_iff S z, translateHex_translateHex_neg]
    exact hv
  · rintro ⟨w, hw, rfl⟩
    exact (translateHex_mem_planarComponent_iff S z v₀ w).2 hw

theorem planarAt_qHexTranslate (S : Set (QuotientHexVertex L)) (z : HexCoord) (x : ℤ × ℤ) :
    PlanarAt L (qHexTranslate L z S) (x + z) ↔ PlanarAt L S x := by
  unfold PlanarAt
  rw [blackVertex_add_eq_translateHex, planarComponent_qHexTranslate]
  exact Set.finite_image_iff (interfaceTranslateHex_injective z).injOn

theorem planarRelativeSites_qHexTranslate (S : Set (QuotientHexVertex L)) (z : HexCoord)
    (x : ℤ × ℤ) :
    planarRelativeSites L (qHexTranslate L z S) (x + z) = planarRelativeSites L S x := by
  ext y
  unfold planarRelativeSites
  simp only [Set.mem_ofPred_eq]
  have e : x + z + y = (x + y) + z := by abel
  rw [e, blackVertex_add_eq_translateHex (x + y) z, blackVertex_add_eq_translateHex x z,
    translateHex_mem_planarComponent_iff]

theorem planarRelativePattern_qHexTranslate (S : Set (QuotientHexVertex L)) (z : HexCoord)
    (x : ℤ × ℤ) :
    planarRelativePattern L (qHexTranslate L z S) (x + z) = planarRelativePattern L S x := by
  unfold planarRelativePattern
  rw [planarRelativeSites_qHexTranslate]

theorem planarRelativeCubes_qHexTranslate (S : Set (QuotientHexVertex L)) (C : Set Cube)
    (t : Cube) (x : ℤ × ℤ) (ref : Cube) :
    planarRelativeCubes L (qHexTranslate L (diagProj t) S) {c | c - t ∈ C}
        (x + diagProj t) (ref + t) = planarRelativeCubes L S C x ref := by
  ext d
  simp only [planarRelativeCubes, Set.mem_ofPred_eq]
  have e : ref + t + d = (ref + d) + t := by abel
  rw [e, blackVertex_add_eq_translateHex, planarComponent_qHexTranslate, add_sub_cancel_right,
    cubeOver_translate_iff]

theorem planarRelativeCubeFinset_qHexTranslate (S : Set (QuotientHexVertex L)) (C : Set Cube)
    (t : Cube) (x : ℤ × ℤ) (ref : Cube) :
    planarRelativeCubeFinset L (qHexTranslate L (diagProj t) S) {c | c - t ∈ C}
        (x + diagProj t) (ref + t) = planarRelativeCubeFinset L S C x ref := by
  unfold planarRelativeCubeFinset
  rw [planarRelativeCubes_qHexTranslate]

/-- The footprint preimage is covariant: the site `x + z` meets the translated footprint exactly
when `x` meets the footprint. -/
theorem blackVertex_mem_planarPreimage_qHexTranslate_iff (S : Set (QuotientHexVertex L))
    (z : HexCoord) (x : ℤ × ℤ) :
    blackVertex (x + z) ∈ planarPreimage L (qHexTranslate L z S) ↔
      blackVertex x ∈ planarPreimage L S := by
  rw [blackVertex_add_eq_translateHex]
  exact translateHex_mem_planarPreimage_iff S z _

/-! ## Statement

Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (coordinates of a group record relative
to the site).
Lean: for `S : Set (QuotientHexVertex L)`, `z : HexCoord` and the translate `qHexTranslate L z S`:
`planarComponent_qHexTranslate` (`planarComponent L (qHexTranslate L z S) (translateHex z v₀)` is the
`translateHex z`-image of `planarComponent L S v₀`), `planarAt_qHexTranslate`,
`planarRelativePattern_qHexTranslate` (`... (x + z) = ... x`), and, for `t : Cube` with
`z = diagProj t`, `planarRelativeCubeFinset_qHexTranslate` (site `x + diagProj t`, reference cube
`ref + t`, cube set `{c | c - t ∈ C}`).  No premises on `L` (an arbitrary lattice of periods): the shift is
not required to lie in `L`.  No constants. -/

end

end TiltedIsing.Impl.Interface

end
