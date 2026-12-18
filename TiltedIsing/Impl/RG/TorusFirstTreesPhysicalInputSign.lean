-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesActualCombinedTuples
public import TiltedIsing.Impl.RG.TorusFirstTreesActualMarkedSeries
import TiltedIsing.Impl.RG.FirstTreesVertexWeights

/-! # The sign of the original paired input in patch coordinates

The covariance has white rows and black columns in patch coordinates.
The signed exchange from that representation to the original site
generators sends the patch column field to minus the original black
field. A complete original black–white pair therefore requires one
compensating sign in its scalar before applying that exchange.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG

open Grassmann Lozenge

/-- The scalar compensating the signed exchange of the fast field colours. -/
def torusFirstTreesPatchInputSign {T : RGTorusShape} (P : RGTorusPattern T) : ℂ :=
  (-1 : ℂ) ^ rgTorusPatternSize P

/-- Exchanging the two fields of every pair moves the full compensating
sign outside the input. The paired product keeps the order of the edges. -/
theorem torusFirstTrees_pairedProduct_reverse {E M : Type*}
    [AddCommGroup M] [Module ℂ M] (b w : E → M) (es : List E) :
    ((es.map fun e => ExteriorAlgebra.ι ℂ (w e) * ExteriorAlgebra.ι ℂ (b e)).prod) =
      (-1 : ℂ)^es.length •
        (es.map fun e => ExteriorAlgebra.ι ℂ (b e) * ExteriorAlgebra.ι ℂ (w e)).prod := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have h : ExteriorAlgebra.ι ℂ (w e) * ExteriorAlgebra.ι ℂ (b e) =
        -(ExteriorAlgebra.ι ℂ (b e) * ExteriorAlgebra.ι ℂ (w e)) := by
      rw [eq_neg_iff_add_eq_zero]
      exact ExteriorAlgebra.ι_add_mul_swap (R := ℂ) _ _
    simp only [List.map_cons, List.length_cons, List.prod_cons, ih, h, neg_mul,
      mul_smul_comm, pow_succ, mul_smul, neg_one_smul, smul_neg]

/-- Multiplying each input's scalar by its signed exchange factor leaves
every absolute connected coefficient unchanged. This applies before
summing either the source coefficients or the spatial weights. -/
theorem torusFirstTrees_patchInputSign_coordinate_norm {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} {d r : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T F) (base : TorusFirstTreesInput T F → ℂ)
    (U : Finset (Fin (2*d))) :
    ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out p
      (fun i => torusFirstTreesPatchInputSign (torusFirstTreesInputPattern i) * base i) U‖ =
    ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out p base U‖ := by
  unfold torusFirstTreesBaseSiteTupleCoefficient torusFirstTreesPhysicalSiteInput
  simp only [mul_smul, firstTreeCovarianceCumulant_smul_inputs, map_smul, smul_eq_mul,
    norm_mul, norm_prod, torusFirstTreesPatchInputSign, norm_pow, norm_neg, norm_one,
    one_pow, Finset.prod_const_one, one_mul]

/-- On an actual complete torus input the compensating sign cancels
exactly under any substitution which sends the patch column to minus
the original black field and sends the patch row to the original
white field. This keeps the original ordered pairs in the result. -/
theorem torusFirstTrees_signedSiteInput_map {T : RGTorusShape} {d : ℕ}
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : RGTorusPattern T) (z : ℂ)
    (J : (GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) ×
      GeneratorSpace d) →ₗ[ℂ] M)
    (B W : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → M)
    (hB : ∀ i, J (torusFirstTreesPhysicalSiteVector T cut y rB rW out (i,0)) = -B i)
    (hW : ∀ i, J (torusFirstTreesPhysicalSiteVector T cut y rB rW out (i,1)) = W i) :
    let ix := (rgBerezinCoordinateIndex T).symm
    ExteriorAlgebra.map J (torusFirstTreesPhysicalSiteInput cut y rB rW out P
      (torusFirstTreesPatchInputSign P * z)) =
      z • (P.val.toList.map fun e =>
        ExteriorAlgebra.ι ℂ (B (ix (rgBerezinBlackEndpoint e).1)) *
          ExteriorAlgebra.ι ℂ (W (ix (rgBerezinWhiteEndpoint e).1))).prod := by
  intro ix
  let f := torusFirstTreesPhysicalSiteVector T cut y rB rW out
  let term (e : RGTorusEdgeOrbit T) := ExteriorAlgebra.ι ℂ (B (ix (rgBerezinBlackEndpoint e).1)) *
    ExteriorAlgebra.ι ℂ (W (ix (rgBerezinWhiteEndpoint e).1))
  have h (L : List (RGTorusEdgeOrbit T)) :
      ((L.flatMap torusFirstTreesPatternEdgeWord).map (fun p => ExteriorAlgebra.ι ℂ (J (f p)))).prod =
        ((-1 : ℂ)^L.length) • (L.map term).prod := by
    induction L with
    | nil => simp
    | cons e L ih =>
      simp only [List.flatMap_cons,List.map_append,List.prod_append,torusFirstTreesPatternEdgeWord,
        List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,List.length_cons,f,hB,hW,
        map_neg,neg_mul,ih]
      rw [mul_smul_comm]
      simp [term,ix,pow_succ]
  unfold torusFirstTreesPhysicalSiteInput torusFirstTreesPatternWord
  rw [map_smul,map_list_prod]
  simp only [List.map_map,Function.comp_def,ExteriorAlgebra.map_apply_ι]
  rw [h,Finset.length_toList,smul_smul]
  have hs : torusFirstTreesPatchInputSign P * z * (-1 : ℂ)^P.val.card = z := by
    unfold torusFirstTreesPatchInputSign rgTorusPatternSize
    rw [mul_right_comm,← mul_pow]
    norm_num
  rw [hs]

end TiltedIsing.Impl.RG
