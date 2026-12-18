-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusFinalGroupTranslation
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusInactiveTranslation
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusSmallTranslation
import TiltedIsing.Impl.RG.HmsosRgCovariance

/-! # Translation covariance of the revised interface torus coefficient -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}

private theorem liftFirst_onMatching_translate
    (hn : 3 ≤ (n : ℕ)) (v : HexCoord) (M : HoneycombTorusMatching (diagonalLattice n a b))
    (W : Finset (PeriodicTile n a b)) (hW : W ⊆ canonicalMatchingTiles M)
    (hc : ((honeycombTorus n a b).induce (periodicPatternSupport n a b W : Set _)).Connected)
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    auxiliaryLiftFirstCoefficientOnTorus U hn (auxiliaryLiftFirstTranslateTorusMatching v M)
      t β L hL R hR (canonicalPatternTranslation v W) =
      auxiliaryLiftFirstCoefficientOnTorus U hn M t β L hL R hR W := by
  let N := auxiliaryLiftFirstTranslateTorusMatching v M
  let S := interfaceMatchingSectorOf n a b hn M
  let S' := interfaceMatchingSectorOf n a b hn N
  let s := U.sectorEquiv.symm S
  let s' := U.sectorEquiv.symm S'
  by_cases ha : AuxiliarySectorVerticalActive (U.sectorEquiv s)
  · exact auxiliaryLiftFirstCoefficientOnTorus_translate_of_active U hn M v W hW hc ha t β L hL R hR
  · have ha' : ¬ AuxiliarySectorVerticalActive (U.sectorEquiv s') := by
      rw [U.sectorEquiv.apply_symm_apply S']
      rw [U.sectorEquiv.apply_symm_apply S] at ha
      change ¬ 0 < lozengeCount n a b N 2
      rw [auxiliaryLiftFirst_lozengeCount_translate hn]
      exact ha
    unfold auxiliaryLiftFirstCoefficientOnTorus
    dsimp only
    rw [ite_eq_right ha, ite_eq_right ha']
    exact auxiliaryLiftFirst_referenceCoefficientOnTorus_translate U hn v M t W

/-- The native torus reader is translation covariant at every represented
pattern, with zero on nonextendable patterns in both coordinates. -/
theorem interfaceRgTorusExtendableCoefficientLiftFirst_translation
    (hn : 3 ≤ (n : ℕ)) (t β : ℝ) (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
    (P Q : RGTorusPattern T) (h : rgTorusTranslationRelated T P Q) :
    interfaceRgTorusExtendableCoefficientLiftFirst U hn t β L hL R hR T hΛ P =
      interfaceRgTorusExtendableCoefficientLiftFirst U hn t β L hL R hR T hΛ Q := by
  let W := hmsosRgPattern T n a b hΛ P.val
  let W' := hmsosRgPattern T n a b hΛ Q.val
  obtain ⟨v, hv⟩ := hmsosRgPattern_translation T n a b hΛ P Q h
  have hW : W' = canonicalPatternTranslation v W := hv
  by_cases hM : ∃ M : HoneycombTorusMatching (diagonalLattice n a b), W ⊆ canonicalMatchingTiles M
  · obtain ⟨M, hm⟩ := hM
    let N := auxiliaryLiftFirstTranslateTorusMatching v M
    have hN : W' ⊆ canonicalMatchingTiles N := by
      rw [hW, auxiliaryLiftFirst_matchingTiles_translate hn]
      exact Finset.map_subset_map.mpr hm
    rw [interfaceRgTorusExtendableCoefficientLiftFirst_eq_on_matching U hn t β hβ L hL R hR T hΛ M P hm,
      interfaceRgTorusExtendableCoefficientLiftFirst_eq_on_matching U hn t β hβ L hL R hR T hΛ N Q hN]
    change auxiliaryLiftFirstCoefficientOnTorus U hn M t β L hL R hR W =
      auxiliaryLiftFirstCoefficientOnTorus U hn N t β L hL R hR W'
    rw [hW]
    exact (liftFirst_onMatching_translate U hn v M W hm (hmsosRgPattern_connected T n a b hΛ P)
      t β L hL R hR).symm
  · have hN : ¬ ∃ N : HoneycombTorusMatching (diagonalLattice n a b), W' ⊆ canonicalMatchingTiles N := by
      rw [hW, auxiliaryLiftFirst_torusExtendable_translate_iff hn]
      exact hM
    unfold interfaceRgTorusExtendableCoefficientLiftFirst
    dsimp only
    rw [dif_neg hM, dif_neg hN]

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- Every two translated rooted torus patterns have equal revised coefficients.
-- This includes the planar small-pattern branch and the mark-only sectors.
theorem interfaceRgTorusCoefficientLiftFirst_translation
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (hn : 1000 ≤ (n : ℕ))
    (t β : ℝ) (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
    (P Q : RGTorusPattern T) (h : rgTorusTranslationRelated T P Q) :
    interfaceRgTorusCoefficientLiftFirst U K hK hn t β hβ L hL R hR T hΛ P =
      interfaceRgTorusCoefficientLiftFirst U K hK hn t β hβ L hL R hR T hΛ Q := by
  let hn' : 3 ≤ (n : ℕ) := by omega
  let W := hmsosRgPattern T n a b hΛ P.val
  let W' := hmsosRgPattern T n a b hΛ Q.val
  obtain ⟨v, hv⟩ := hmsosRgPattern_translation T n a b hΛ P Q h
  have hW : W' = canonicalPatternTranslation v W := hv
  by_cases hs : IsSmallCanonicalPattern K hK W
  · exact interfaceRgTorusCoefficientLiftFirst_translation_of_small U K hK hn t β hβ L hL R hR T hΛ P Q h hs
  have hs' : ¬ IsSmallCanonicalPattern K hK W' := by
    rw [hW, isSmallCanonicalPattern_translation K hK W v]
    exact hs
  unfold interfaceRgTorusCoefficientLiftFirst
  dsimp only
  rw [dif_neg hs, dif_neg hs']
  exact interfaceRgTorusExtendableCoefficientLiftFirst_translation U hn' t β hβ L hL R hR T hΛ P Q h

end
end TiltedIsing.Impl.RG
