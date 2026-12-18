-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedWindow
public import TiltedIsing.Impl.RG.TorusFirstTreesPlanarWordComparison
import Mathlib.Tactic

/-! # The original and outer connected endpoint words carry the same sign -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

private theorem vacuumPlanarSpatial_swapPairs {X M : Type*}
    [AddCommGroup M] [Module ℂ M] (l : List (X × X)) (V : X → M) :
    (l.map (fun e => ExteriorAlgebra.ι ℂ (V e.2) * ExteriorAlgebra.ι ℂ (V e.1))).prod =
      (-1 : ℂ)^l.length •
        (l.map (fun e => ExteriorAlgebra.ι ℂ (V e.1) * ExteriorAlgebra.ι ℂ (V e.2))).prod := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ, mul_comm _ (-1 : ℂ)]
    have hs : ExteriorAlgebra.ι ℂ (V e.2) * ExteriorAlgebra.ι ℂ (V e.1) =
        (-1 : ℂ) • (ExteriorAlgebra.ι ℂ (V e.1) * ExteriorAlgebra.ι ℂ (V e.2)) := by
      rw [neg_one_smul, eq_neg_iff_add_eq_zero]
      exact ExteriorAlgebra.ι_add_mul_swap _ _
    rw [hs, smul_mul_smul_comm]

/-- The exact outer input word on the original endpoints is the bare
site word with the endpoint exchange sign already used in the bare
amplitude. The identity applies to the smeared and lifted fields as
well as to the original site generators. -/
theorem vacuumPlanarSpatial_outerWord_eq_original
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L : ℕ+) (P : Dimers.PlaneHoneycombMatching) (d : FirstSourceCombinedInput) (V : HexVertex → M) :
    let word := (firstSourceCombinedWord L P d).map (fun i =>
      firstTreePatchVertexEquiv.symm
        (firstTreeOriginalSlotPosition (firstSourceCombinedData L P d).2.2 i))
    let e := (vacuumPlanarOriginalOuterInput d).edges
    (word.map (fun x => ExteriorAlgebra.ι ℂ (V x))).prod =
      (-1 : ℂ)^e.card •
        (((vacuumBarePlanarWords (fun _ : Fin 1 => vacuumPlanarOriginalOuterInput d) 0).map
          (fun x => ExteriorAlgebra.ι ℂ (V x))).prod) := by
  intro word e
  have hprod (l : List (HexVertex × HexVertex)) :
      ((l.flatMap (fun a => [a.1,a.2])).map (fun x => ExteriorAlgebra.ι ℂ (V x))).prod =
        (l.map (fun a => ExteriorAlgebra.ι ℂ (V a.1) * ExteriorAlgebra.ι ℂ (V a.2))).prod := by
    induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, ih, mul_assoc]
  have hw :
      (word.map (fun x => ExteriorAlgebra.ι ℂ (V x))).prod =
        (e.toList.map (fun a => ExteriorAlgebra.ι ℂ (V a.2) * ExteriorAlgebra.ι ℂ (V a.1))).prod := by
    unfold word
    rw [torusFirstTrees_combinedWord_map_positions]
    cases d with
    | inl Q =>
      exact torusFirstTrees_planarSourceProduct_eq_pairs Q.1 V
    | inr a =>
      simp [e, vacuumPlanarOriginalOuterInput, TorusFirstTreesPlanarInput.edges]
  rw [hw, vacuumPlanarSpatial_swapPairs, Finset.length_toList]
  unfold vacuumBarePlanarWords
  rw [hprod]

end TiltedIsing.Impl.RG.Packet3

