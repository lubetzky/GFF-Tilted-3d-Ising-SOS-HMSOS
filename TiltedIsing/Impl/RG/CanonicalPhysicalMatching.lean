-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalFatGeometry

/-! # The physical matching in the canonical completion

§4.1.1 [`sec:canonical-extension`]. Every connected subpattern in the matching sum is a
pattern in the physical reference, so its canonical coefficient is the
actual periodic coefficient.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set
noncomputable section
attribute [local instance] Classical.propDecidable
local instance canonicalPhysicalMatchingTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance canonicalPhysicalMatchingVertexFintype {L : AddSubgroup HexCoord}
    [Finite (QuotientHexVertex L)] : Fintype (QuotientHexVertex L) := Fintype.ofFinite _

/-- Every tile code of the descended physical matching is the projection
of an actual reference face, §4.1.1 [`sec:canonical-extension`]. -/
theorem canonicalMatchingTiles_subset_reference {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    (canonicalMatchingTiles φ.matching.descend : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin := by
  classical
  intro p hp
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
  have hvb : v.2 = true := Finset.mem_filter.mp hv |>.2
  let a := quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) v
  let q := φ.faceAt a
  have hqa := φ.faceAt_incident a
  have ho := φ.orientation_of_face q a hqa
  have hadj := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2.1
    _ (show surfacePlaquetteEdge φ.spin q ∈ surfacePlaquetteImage φ.spin from ⟨q,rfl⟩)
  have hblack : (surfacePlaquetteEdge φ.spin q).1.2 = true := by
    rcases q with ⟨⟨c,i⟩,hq⟩
    change (plaquetteEdge c i).1.2 = true
    fin_cases i <;> rfl
  have haw : a.2 = true := by
    have hh := congrArg Prod.snd (quotientHexRepresentative_spec (diagonalLattice n Θ₁ Θ₂) v)
    exact hh.trans hvb
  have ha : a = (surfacePlaquetteEdge φ.spin q).1 := by
    rcases hqa with h | h
    · exact h
    · have hwhite : (surfacePlaquetteEdge φ.spin q).2.2 = false := by
        rcases q with ⟨⟨c,i⟩,hq⟩
        change (plaquetteEdge c i).2.2 = false
        fin_cases i <;> rfl
      have hh := congrArg Prod.snd h
      rw [haw,hwhite] at hh
      cases hh
  refine ⟨surfacePlaquetteEdge φ.spin q,⟨q,rfl⟩,?_⟩
  apply Prod.ext
  · simp only [projectPeriodicTile,hblack,ite_true]
    rw [← ha]
    exact quotientHexRepresentative_spec _ _
  · change edgeOrientation (surfacePlaquetteEdge φ.spin q).1 (surfacePlaquetteEdge φ.spin q).2 = _
    rw [φ.matching.descend_orientation_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)]
    have hh := (φ.matching_agreement _ ⟨q,rfl⟩).symm
    change edgeOrientation (surfacePlaquetteEdge φ.spin q).1 (surfacePlaquetteEdge φ.spin q).2 = φ.matching.val a
    rw [ha]
    exact hh

/-- The completion on a physical matching is precisely the finite
periodic-coefficient pattern sum, §4.1.1 [`sec:canonical-extension`]. This is the coefficient
substitution step, before the constrained-gas regrouping. -/
theorem canonicalCompletion_eq_periodicPatternSum
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (hslope : (((Θ₁ : ℕ) : ℝ)/(n : ℕ), ((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K)
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    canonicalCompletion K hK β hR φ.matching.descend =
      ∑ F ∈ canonicalCompletionCollections φ.matching.descend,
        ∏ P ∈ F, periodicHmsosCoefficient β φ
          (historyBudget β) (historyLength β) (historyRadius β) hR P := by
  classical
  apply Finset.sum_congr rfl
  intro F hF
  apply Finset.prod_congr rfl
  intro P hP
  have hPpat : P ∈ canonicalCompletionPatterns φ.matching.descend :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1 hP
  have hpat : P ⊆ canonicalMatchingTiles φ.matching.descend ∧
      ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected := by
    simpa only [canonicalCompletionPatterns,Finset.mem_filter,Finset.mem_powerset] using hPpat
  have hsub : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin :=
    fun _ hp => canonicalMatchingTiles_subset_reference φ (hpat.1 hp)
  exact congrArg Prod.fst (canonicalCoefficients_eq_periodic K hK hn hslope β hR φ P hsub hpat.2)

end
end TiltedIsing.Impl.RG
