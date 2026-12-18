-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedPlanarFootprints

/-! # Fixed classes for individual planar mixed supports

The proof of Proposition 3.12 [`prop:mixed-envelopes`] uses the same six orientation labels for every bad
support. Good supports contribute only to the remainder.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- One support's class data, before forming the simultaneous union
(the proof of Proposition 3.12 [`prop:mixed-envelopes`]). This is proof data, not a counted pattern label. -/
structure PlanarMixedClassPiece (φ : PlanarFootprintReference) (R : ℝ)
    (Q : Finset (HexVertex × HexVertex)) where
  centers : Fin 6 → Set GeometryPlane
  centers_finite : ∀ i, (centers i).Finite
  classes : Fin 6 → Finset (HexVertex × HexVertex)
  remainder : Finset (HexVertex × HexVertex)
  union_eq : Q = (Finset.univ.biUnion classes) ∪ remainder
  closure_eq : ∀ i, (classes i : Set _) =
    tilingClosure φ.tiling (diagonalEuclidean ⁻¹' ballUnion (centers i) R)

/-- Actual stack covers produce fixed-label data with budgets measured
by the original footprint, rather than by its larger witness. -/
theorem planarMixedClassPiece_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ (R L B : ℝ) (hR : 2 ≤ R),
      C * R ^ 2 ≤ L → C * L ≤ B →
      ∀ (φ : PlanarFootprintReference) (D : Finset Square), IsPlanarDefectSupport D →
      ∃ p : PlanarMixedClassPiece φ R (enlargedPatternAtScales φ B L R hR D),
        (p.remainder.card : ℝ) ≤
          (if ((footprintStackPattern φ.spin D).card : ℝ) < B * D.card
            then (footprintStackPattern φ.spin D).card else 0) +
          C * L / B * (footprintStackPattern φ.spin D).card ∧
        (∑ i, (((p.classes i).filter fun e =>
          edgeOrientation e.1 e.2 = (sixTubeClassPair i).2).card : ℝ)) ≤
          C * R ^ 2 / L * (footprintStackPattern φ.spin D).card := by
  obtain ⟨C,hC,hclasses⟩ := stackWitness_classExceptionalCount 75 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro R L B hR hL hB φ D hD
  have hRp : 0 < R := by linarith
  have hLp : 0 < L := (mul_pos hC (sq_pos_of_pos hRp)).trans_le hL
  have hBp : 0 < B := (mul_pos hC hLp).trans_le hB
  by_cases hg : ((footprintStackPattern φ.spin D).card : ℝ) < B * D.card
  · have heq : enlargedPatternAtScales φ B L R hR D = footprintStackPattern φ.spin D := by
      simp only [enlargedPatternAtScales, hg, ite_true]
    let p : PlanarMixedClassPiece φ R (enlargedPatternAtScales φ B L R hR D) :=
      { centers := fun _ => ∅
        centers_finite := fun _ => Set.finite_empty
        classes := fun _ => ∅
        remainder := footprintStackPattern φ.spin D
        union_eq := by simp [heq]
        closure_eq := fun i => by ext e; simp [ballUnion, tilingClosure, diagonalArea] }
    refine ⟨p,?_,?_⟩
    · change ((footprintStackPattern φ.spin D).card : ℝ) ≤ _
      rw [if_pos hg]
      exact le_add_of_nonneg_right (by positivity)
    · simp only [p, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, Finset.sum_const_zero]
      positivity
  · have hm : (1 : ℝ) ≤ D.card := by exact_mod_cast hD.1.card_pos
    have hpc : (Fintype.card (↥(footprintStackNeighborhood D) ⊕ ↥(footprintStackEdges D)) : ℝ) ≤
        75 * D.card := by exact_mod_cast footprintStackPieces_count D
    obtain ⟨p,hpφ,hpW,_,_,hpo,hrem,hexc,_⟩ :=
      hclasses R L B D.card hR hL hB hm
        (↥(footprintStackNeighborhood D) ⊕ ↥(footprintStackEdges D))
        φ.tiling φ.isPerfectMatching (footprintStackPattern φ.spin D)
        (footprintStackPieces φ.spin D)
        (footprintStackPattern_in_tiling φ.spin φ.monotone φ.ends D)
        (footprintStackPattern_connected φ.spin φ.monotone (φ.ends 2) D hD.1 hD.2)
        (footprintStackPieces_cover φ.spin D) hpc (by
          intro e he
          have h := footprintStackPieces_multiplicity φ.spin φ.monotone φ.ends D e
          have h' : ((Finset.univ.filter fun i => e ∈ pieceTiles (footprintStackPieces φ.spin D i)).card : ℝ) ≤ 1 := by
            exact_mod_cast h
          linarith) (le_of_not_gt hg)
    have hQ : enlargedPatternAtScales φ B L R hR D = p.tiles := by
      apply Finset.coe_injective
      simp only [enlargedPatternAtScales, hg, ite_false]
      exact (footprintStackWitness_coe φ.spin φ.monotone φ.ends D L R hR).trans hpW.symm
    refine ⟨{ centers := p.centers
              centers_finite := p.centers_finite
              classes := p.classes
              remainder := p.remainder
              union_eq := hQ.trans p.union_eq
              closure_eq := by simpa only [hpφ] using p.closure_eq },?_,?_⟩
    · simpa only [hg, ite_false, Nat.cast_zero, zero_add] using hrem
    · simpa only [hpo] using hexc

end
end TiltedIsing.Impl.Lozenge
