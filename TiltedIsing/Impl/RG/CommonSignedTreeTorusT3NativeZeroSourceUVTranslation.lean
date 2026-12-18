-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteInsertion
public import TiltedIsing.Impl.RG.CoefficientRgSectorTranslation
import all TiltedIsing.Impl.RG.CoefficientRgSectorTranslation
import all TiltedIsing.Impl.RG.PropFermionInput
import all TiltedIsing.Impl.RG.RGBerezin
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.Transfer.WitnessMovingSpatialCovariance
import Mathlib.Tactic

/-! # Translation of the zero-source native ultraviolet site input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

noncomputable section

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "n[" T "]" => Fintype.card Q[T]

/-- The common quotient translation of both ultraviolet site colours. -/
@[expose] def physicalT3NativeSiteTranslate (T : RGTorusShape) (d : Q[T]) :
    Fin n[T] ≃ Fin n[T] :=
  (rgBerezinCoordinateIndex T).trans ((Equiv.addRight d).trans (rgBerezinCoordinateIndex T).symm)

private def nativeSitePair {T : RGTorusShape} (e : RGTorusEdgeOrbit T) : Algebra n[T] :=
  let i := (rgBerezinCoordinateIndex T).symm
  ExteriorAlgebra.ι ℂ (whiteVector (i (rgBerezinBlackEndpoint e).1)) *
    ExteriorAlgebra.ι ℂ (blackVector (i (rgBerezinWhiteEndpoint e).1))

private theorem nativeSitePair_even {T : RGTorusShape} (e : RGTorusEdgeOrbit T) :
    GrassmannEven (nativeSitePair e) := by
  rw [grassmannEven_iff_parityMap]
  simp [nativeSitePair, parityMap, ExteriorAlgebra.map_apply_ι]

private theorem nativeSitePair_map_translate {T : RGTorusShape}
    (d : Q[T]) (e : RGTorusEdgeOrbit T) :
    ExteriorAlgebra.map (gaussianGeneratorMap (physicalT3NativeSiteTranslate T d)
      (physicalT3NativeSiteTranslate T d)) (nativeSitePair e) =
        nativeSitePair (rgTorusTranslateOrbit T d e) := by
  have hB : rgBerezinBlackEndpoint (rgTorusTranslateOrbit T d e) =
      rgTranslateTorusVertex _ d (rgBerezinBlackEndpoint e) := rfl
  have hW : rgBerezinWhiteEndpoint (rgTorusTranslateOrbit T d e) =
      rgTranslateTorusVertex _ d (rgBerezinWhiteEndpoint e) :=
    (rgTranslateTorusVertex_neighbor _ d (rgBerezinBlackEndpoint e) e.2).symm
  rw [nativeSitePair, map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι,
    gaussianGeneratorMap_black, gaussianGeneratorMap_white]
  simp [nativeSitePair, physicalT3NativeSiteTranslate, hB, hW, rgTranslateTorusVertex]

private theorem nativeSiteWord_eq_pairProduct {T : RGTorusShape} (P : RGTorusPattern T) :
    ((torusFirstTreesPatternWord P).map fun q =>
      ExteriorAlgebra.ι ℂ (if q.2 = 0 then whiteVector q.1 else blackVector q.1)).prod =
        (P.val.toList.map nativeSitePair).prod := by
  unfold torusFirstTreesPatternWord
  generalize P.val.toList = l
  induction l with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, ih]
    simp [torusFirstTreesPatternEdgeWord, nativeSitePair]

private theorem nativeSitePairProduct_map_translate {T : RGTorusShape}
    (d : Q[T]) (P : RGTorusPattern T) :
    ExteriorAlgebra.map (gaussianGeneratorMap (physicalT3NativeSiteTranslate T d)
      (physicalT3NativeSiteTranslate T d)) (P.val.toList.map nativeSitePair).prod =
        ((rgTorusTranslatePattern T d P).val.toList.map nativeSitePair).prod := by
  classical
  rw [map_list_prod, List.map_map]
  have hpair :
      (ExteriorAlgebra.map (gaussianGeneratorMap (physicalT3NativeSiteTranslate T d)
        (physicalT3NativeSiteTranslate T d)) ∘ nativeSitePair) =
          nativeSitePair ∘ rgTorusTranslateOrbit T d :=
    funext (nativeSitePair_map_translate d)
  rw [hpair]
  have h : (P.val.toList.map (rgTorusTranslateOrbit T d)).Perm
      (P.val.map (rgTorusTranslateOrbit T d).toEmbedding).toList := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact P.val.nodup_toList.map_on (fun _ _ _ _ he => (rgTorusTranslateOrbit T d).injective he)
    · exact Finset.nodup_toList _
    · ext x
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_toList, Finset.mem_map, Equiv.toEmbedding_apply]
  have ht : (rgTorusTranslatePattern T d P).val = P.val.map (rgTorusTranslateOrbit T d).toEmbedding :=
    rfl
  rw [ht, ← List.map_map]
  apply (h.map nativeSitePair).prod_eq'
  rw [List.pairwise_map]
  apply List.pairwise_of_forall
  intro a b
  exact (nativeSitePair_even a).commute _

/-- The original labelled site insertion at zero source is fixed by
simultaneous translation of both site colours. The original patch signs
are retained and edge ordering is handled by commutation of the
two-leg factors. -/
theorem physicalT3_nativeUVBareSiteInsertion_map_translation
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (d : Q[T]) :
    let p := physicalT3NativeSiteTranslate T d
    ExteriorAlgebra.map (gaussianGeneratorMap p p)
      (physicalTorusUVBareSiteInsertion F β ξ hT cut y ∅ 0) =
        physicalTorusUVBareSiteInsertion F β ξ hT cut y ∅ 0 := by
  classical
  intro p
  let f := rgTorusTranslatePattern T d
  let coeff (P : RGTorusPattern T) := torusFirstTreesPatchInputSign P *
    rgTorusLabelledCoefficient F β ξ hT cut.cutoff.weights y P
  have hcoeff (P : RGTorusPattern T) : coeff (f P) = coeff P := by
    have hTorus := F.torus_translation_invariant β hβ ξ hξ T hT P (f P)
      (rgTorusTranslatePattern_related d P)
    have hP : (f P).val = P.val.map (rgTorusTranslateOrbit T d).toEmbedding := rfl
    unfold coeff torusFirstTreesPatchInputSign rgTorusPatternSize rgTorusLabelledCoefficient
    rw [← hTorus, hP, Finset.card_map, Finset.prod_map]
    rfl
  have hx : physicalTorusUVBareSiteInsertion F β ξ hT cut y ∅ 0 =
      ∑ P : RGTorusPattern T, coeff P • (P.val.toList.map nativeSitePair).prod := by
    simp [physicalTorusUVBareSiteInsertion, TorusFirstTreesInput, Fintype.sum_sum_type,
      torusFirstTreesInputPattern, torusFirstTreesInputBaseScalar, torusFirstTreesInputSourceFactor,
      rgTorusPatternSourceMultiplier, coeff, nativeSiteWord_eq_pairProduct]
  rw [hx, map_sum]
  calc
    _ = ∑ P : RGTorusPattern T, coeff (f P) • ((f P).val.toList.map nativeSitePair).prod := by
      apply Finset.sum_congr rfl
      intro P _
      rw [map_smul, hcoeff P, nativeSitePairProduct_map_translate d P]
    _ = _ := f.sum_comp (fun P : RGTorusPattern T => coeff P • (P.val.toList.map nativeSitePair).prod)

end

end TiltedIsing.Impl.RG.Packet3
