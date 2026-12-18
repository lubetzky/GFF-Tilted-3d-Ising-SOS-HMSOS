-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarLift

/-! # Changed cubes of a planar-lifted group, relative to the reference cube (encoder, step two)

Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]) and the carrier convention
of `Transfer/InterfaceJointCarrier.lean`: "cube coordinates of changed cubes are offsets from the
reference cube over `x`".  A periodic set `C` of cubes (the changed cubes of one stage of a group
on the physical torus) lies over the planar component `K` of the footprint when the six triangles
of its projected hexagon (`hexTri`) lie in `K` (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]: all changed cubes project into the
expanded footprint).  `planarRelativeCubes` records the cubes of `C` over `K` as offsets from a
reference cube `ref`; `planarRelativeCubes_add_period` is the covariance under a physical period
`t` (any cube translation whose diagonal projection lies in `L`) that moves the site by `diagProj t`
and the reference cube by `t`.  This is what makes the reindexing action of the joint carrier the
translation action.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Ising TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

variable {L : AddSubgroup HexCoord}

/-- A cube lies over a set of triangles when its six hexagon triangles do. -/
def CubeOver (K : Set HexVertex) (c : Cube) : Prop := ∀ k : Fin 6, hexTri c k ∈ K

theorem cubeOver_translate_iff (K : Set HexVertex) (c t : Cube) :
    CubeOver (translateHex (diagProj t) '' K) (c + t) ↔ CubeOver K c := by
  unfold CubeOver
  refine forall_congr' fun k => ?_
  rw [hexTri_translate]
  exact (interfaceTranslateHex_injective (diagProj t)).mem_set_image

/-- The cubes of a set `C` lying over the planar component through the black triangle over `x`,
as offsets from the reference cube `ref`. -/
def planarRelativeCubes (L : AddSubgroup HexCoord) (S : Set (QuotientHexVertex L))
    (C : Set Cube) (x : ℤ × ℤ) (ref : Cube) : Set Cube :=
  {d | ref + d ∈ C ∧ CubeOver (planarComponent L S (blackVertex x)) (ref + d)}

/-- The finite relative cube set (empty when infinite, i.e. when the group is not planar). -/
def planarRelativeCubeFinset (L : AddSubgroup HexCoord) (S : Set (QuotientHexVertex L))
    (C : Set Cube) (x : ℤ × ℤ) (ref : Cube) : Finset Cube :=
  if h : (planarRelativeCubes L S C x ref).Finite then h.toFinset else ∅

/-- Covariance of the relative cubes under a physical period `t` of the cube set `C`: moving the
site by `diagProj t` and the reference cube by `t` does not change the offsets. -/
theorem planarRelativeCubes_add_period (S : Set (QuotientHexVertex L)) (C : Set Cube)
    (t : Cube) (ht : diagProj t ∈ L) (hC : ∀ c, c + t ∈ C ↔ c ∈ C) (x : ℤ × ℤ) (ref : Cube) :
    planarRelativeCubes L S C (x + diagProj t) (ref + t) = planarRelativeCubes L S C x ref := by
  ext d
  simp only [planarRelativeCubes, Set.mem_ofPred_eq]
  have e : ref + t + d = (ref + d) + t := by abel
  rw [e, hC, blackVertex_add_eq_translateHex, planarComponent_translate S ht,
    cubeOver_translate_iff]

theorem planarRelativeCubeFinset_add_period (S : Set (QuotientHexVertex L)) (C : Set Cube)
    (t : Cube) (ht : diagProj t ∈ L) (hC : ∀ c, c + t ∈ C ↔ c ∈ C) (x : ℤ × ℤ) (ref : Cube) :
    planarRelativeCubeFinset L S C (x + diagProj t) (ref + t) =
      planarRelativeCubeFinset L S C x ref := by
  unfold planarRelativeCubeFinset
  rw [planarRelativeCubes_add_period S C t ht hC]

/-- Every hexagon triangle of a relative cube lies in the planar component. -/
theorem planarRelativeCubes_subset_of_cubeOver (S : Set (QuotientHexVertex L)) (C : Set Cube)
    (x : ℤ × ℤ) (ref : Cube) {d : Cube} (hd : d ∈ planarRelativeCubes L S C x ref) (k : Fin 6) :
    hexTri (ref + d) k ∈ planarComponent L S (blackVertex x) :=
  hd.2 k

end

end TiltedIsing.Impl.Interface
