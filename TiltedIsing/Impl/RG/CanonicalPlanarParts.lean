-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalCoefficients

/-! # Reference independence and covariance of all planar coefficient parts

§4.1.1 [`sec:canonical-extension`]. The same family bijection preserves
full, thin and fat coefficients, since it preserves the good mass.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Reindex all three parts using the actual summand tests and weights.
Only the good mass of contributing families needs to agree. -/
theorem planarCoefficientParts_transport
    (φ ψ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P Q : Finset (HexVertex × HexVertex)) (e : Finset Square ≃ Finset Square)
    (hcard : P.card = Q.card)
    (htest : ∀ F, IsPlanarMixedSummand ψ β hR Q (e.finsetCongr F) ↔
      IsPlanarMixedSummand φ β hR P F)
    (hmass : ∀ F, IsPlanarMixedSummand φ β hR P F →
      mixedGoodMass ψ β (e.finsetCongr F) = mixedGoodMass φ β F)
    (hweight : ∀ F, IsPlanarMixedSummand φ β hR P F →
      (∏ D ∈ e.finsetCongr F, hmsosDefectActivity ψ β D) =
        ∏ D ∈ F, hmsosDefectActivity φ β D) :
    (mixedCoefficient ψ β hR Q, mixedThinCoefficient ψ β hR Q,
        mixedFatCoefficient ψ β hR Q) =
      (mixedCoefficient φ β hR P, mixedThinCoefficient φ β hR P,
        mixedFatCoefficient φ β hR P) := by
  have hf : mixedCoefficient ψ β hR Q = mixedCoefficient φ β hR P := by
    unfold mixedCoefficient
    rw [← e.finsetCongr.tsum_eq]
    apply tsum_congr
    intro F
    rw [htest]
    split_ifs with hF
    · exact hweight F hF
    · rfl
  have ht : mixedThinCoefficient ψ β hR Q = mixedThinCoefficient φ β hR P := by
    unfold mixedThinCoefficient
    rw [← e.finsetCongr.tsum_eq]
    apply tsum_congr
    intro F
    rw [htest]
    by_cases hF : IsPlanarMixedSummand φ β hR P F
    · rw [hmass F hF, ← hcard]
      simp only [hF, true_and]
      split_ifs
      · exact hweight F hF
      · rfl
    · simp only [hF, false_and, if_false]
  have hfat : mixedFatCoefficient ψ β hR Q = mixedFatCoefficient φ β hR P := by
    unfold mixedFatCoefficient
    rw [← e.finsetCongr.tsum_eq]
    apply tsum_congr
    intro F
    rw [htest]
    by_cases hF : IsPlanarMixedSummand φ β hR P F
    · rw [hmass F hF, ← hcard]
      simp only [hF, true_and]
      split_ifs
      · exact hweight F hF
      · rfl
    · simp only [hF, false_and, if_false]
  exact Prod.ext hf (Prod.ext ht hfat)

/-- All planar coefficient parts are independent of the containing
reference on a connected pattern, §4.1.1 [`sec:canonical-extension`]. -/
theorem planarCoefficientParts_locality
    (φ ψ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (HexVertex × HexVertex))
    (hφ : (P : Set _) ⊆ φ.tiling) (hψ : (P : Set _) ⊆ ψ.tiling)
    (hc : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected) :
    (mixedCoefficient ψ β hR P, mixedThinCoefficient ψ β hR P,
        mixedFatCoefficient ψ β hR P) =
      (mixedCoefficient φ β hR P, mixedThinCoefficient φ β hR P,
        mixedFatCoefficient φ β hR P) := by
  obtain ⟨k,hcand,hd⟩ := mixedCandidates_shift_iff φ ψ β hR P hφ hψ hc
  let e := diagonalSupportEquiv k
  have hsub (F : Finset (Finset Square)) :
      e.finsetCongr F ⊆ mixedCandidateSupports ψ β hR P ↔
        F ⊆ mixedCandidateSupports φ β hR P := by
    change F.map e.toEmbedding ⊆ _ ↔ _
    constructor
    · intro h D hD
      exact (hcand D).mp (h (Finset.mem_map.mpr ⟨D,hD,rfl⟩))
    · intro h D hD
      obtain ⟨E,hE,rfl⟩ := Finset.mem_map.mp hD
      exact (hcand E).mpr (h hE)
  apply planarCoefficientParts_transport φ ψ β hR P P e rfl
  · intro F
    by_cases hs : F ⊆ mixedCandidateSupports φ β hR P
    · exact mixedSummand_map_iff φ ψ β hR P k F (fun D hD => (hd D (hs hD)).1)
    · exact iff_of_false (fun h => hs ((hsub F).mp h.subset_candidates))
        (fun h => hs h.subset_candidates)
  · intro F hF
    unfold mixedGoodMass
    rw [Equiv.finsetCongr_apply, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro D hD
    change (if ((footprintStackPattern ψ.spin (diagonalShiftSupport k D)).card : ℝ) <
        historyBudget β * (diagonalShiftSupport k D).card then ((footprintStackPattern ψ.spin (diagonalShiftSupport k D)).card : ℝ) else 0) = _
    rw [(hd D (hF.subset_candidates hD)).2.1, diagonalShiftSupport_card]
  · intro F hF
    exact mixedFamilyWeight_map φ ψ β k F (fun D hD =>
      (hd D (hF.subset_candidates hD)).2.2)

/-- All three planar parts commute with a physical lattice translation,
§4.1.1 [`sec:canonical-extension`]. -/
theorem planarCoefficientParts_translation (v : Cube) (φ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex)) :
    (mixedCoefficient (latticeShiftReference v φ) β hR (translatedPattern (-diagProj v) P),
      mixedThinCoefficient (latticeShiftReference v φ) β hR (translatedPattern (-diagProj v) P),
      mixedFatCoefficient (latticeShiftReference v φ) β hR (translatedPattern (-diagProj v) P)) =
    (mixedCoefficient φ β hR P, mixedThinCoefficient φ β hR P,
      mixedFatCoefficient φ β hR P) := by
  let e := latticeSupportEquiv v
  have hd (D : Finset Square) : IsPlanarDefectSupport (e D) ↔ IsPlanarDefectSupport D := by
    constructor
    · intro hD
      have hi := isPlanarDefectSupport_latticeShift (-v) hD
      change IsPlanarDefectSupport (latticeShiftSupport (-v) (latticeShiftSupport v D)) at hi
      simpa only [latticeShiftSupport_inverse] using hi
    · exact isPlanarDefectSupport_latticeShift v
  apply planarCoefficientParts_transport φ (latticeShiftReference v φ) β hR P
    (translatedPattern (-diagProj v) P) e
  · simp [translatedPattern]
  · intro F
    exact mixedSummand_transport_iff φ (latticeShiftReference v φ) β hR P e
      (edgeTranslationEquiv (-diagProj v)) hd (footprintIncompatible_latticeShift v) F
      (fun D _ => enlargedPattern_latticeShift v φ β hR D)
  · intro F _
    unfold mixedGoodMass
    rw [Equiv.finsetCongr_apply, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro D _
    change (if ((footprintStackPattern (latticeShiftReference v φ).spin
        (latticeShiftSupport v D)).card : ℝ) < historyBudget β * (latticeShiftSupport v D).card
      then ((footprintStackPattern (latticeShiftReference v φ).spin
        (latticeShiftSupport v D)).card : ℝ) else 0) = _
    rw [footprintStackPattern_latticeShift]
    simp only [translatedPattern, Equiv.finsetCongr_apply, Finset.card_map, latticeShiftSupport_card]
  · intro F _
    rw [Equiv.finsetCongr_apply, Finset.prod_map]
    exact Finset.prod_congr rfl (fun D _ => hmsosDefectActivity_latticeShift v φ β D)

end
end TiltedIsing.Impl.RG
