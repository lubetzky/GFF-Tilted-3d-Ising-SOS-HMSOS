-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylLayers
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylThirdStageHistory

/-! # Windows of the two lower stages

For a window `W` of face orbits of the cylinder of `P` and an intermediate surface `H` over the
reference `φ`, the replacement patch `W^H = (W ∩ H) ∪ (H \ φ)` has `|W^H| = |W| + E_1`, and the
carried footprint of an inner defect lies in `W` exactly when its inner footprint `Q_γ` lies in
`W^H` (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`] with `prop:sos-positive-expansion`, Step 1). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}

/-- The face orbits of a configuration on the cylinder of `P`. -/
def cylFaces (P : Λ →+ Cube) (σ : Cube → Bool) : Set (CylOrientedFace P) :=
  cylOrientedFace P '' orientedReferenceFaces σ

theorem cylOrientedFace_mem_cylFaces_iff {σ : Cube → Bool} (hper : CylPeriodic P σ)
    (r : OrientedReferenceFace) : cylOrientedFace P r ∈ cylFaces P σ ↔
      r ∈ orientedReferenceFaces σ := by
  constructor
  · rintro ⟨s, hs, hsr⟩
    rcases r with ⟨⟨c, j⟩, b⟩
    rcases s with ⟨⟨c', j'⟩, b'⟩
    have h1 : ((QuotientAddGroup.mk c' : Cube ⧸ P.range) = QuotientAddGroup.mk c ∧ j' = j) ∧
        b' = b := by
      simpa [cylOrientedFace] using hsr
    obtain ⟨⟨hmk, rfl⟩, rfl⟩ := h1
    obtain ⟨t, ht⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hmk.symm
    have hc : c = c' + P t := by rw [ht]; abel
    obtain ⟨hdis, hb⟩ := hs
    refine ⟨?_, ?_⟩
    · change σ c ≠ σ (c + TiltedIsing.unitVec j')
      have e1 : σ c = σ c' := by rw [hc]; exact hper t c'
      have e2 : σ (c + TiltedIsing.unitVec j') = σ (c' + TiltedIsing.unitVec j') := by
        rw [hc, add_right_comm]; exact hper t _
      rw [e1, e2]; exact hdis
    · change σ c = b'
      have e1 : σ c = σ c' := by rw [hc]; exact hper t c'
      rw [e1]; exact hb
  · intro hr
    exact ⟨r, hr, rfl⟩

/-- The replacement patch of an intermediate surface `H` over the reference `φ` for the window `W`. -/
def cylInnerWindow (P : Λ →+ Cube) (φ H : Cube → Bool) (W : Set (CylOrientedFace P)) :
    Set (CylOrientedFace P) :=
  (W ∩ cylFaces P H) ∪ (cylFaces P H \ cylFaces P φ)

theorem cylFaceEquiv_image_cylFaces (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P)
    (σ : Cube → Bool) :
    cylFaceEquiv hinj hfin '' cylFaces P σ = cylQuotientFaces hinj hfin σ := by
  unfold cylFaces cylQuotientFaces
  rw [Set.image_image]
  rfl

theorem cylInnerWindow_finite_card (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P)
    {φ H : Cube → Bool} (hperH : CylPeriodic P H) (hendsH : HasVerticalEnds H)
    (hperφ : CylPeriodic P φ) (hendsφ : HasVerticalEnds φ) (W : Set (CylOrientedFace P))
    (hWφ : W ⊆ cylFaces P φ) (hrem : cylFaces P φ \ cylFaces P H ⊆ W) :
    (cylInnerWindow P φ H W).Finite ∧
      ((cylInnerWindow P φ H W).ncard : ℝ) =
        W.ncard + ((cylEnergy P H : ℝ) - cylEnergy P φ) := by
  let e := cylFaceEquiv hinj hfin
  have himg : e '' cylInnerWindow P φ H W =
      cylReplacementPatch hinj hfin H φ (e '' W) := by
    unfold cylInnerWindow cylReplacementPatch
    rw [Set.image_union, Set.image_inter e.injective, Set.image_sdiff e.injective,
      cylFaceEquiv_image_cylFaces, cylFaceEquiv_image_cylFaces]
  obtain ⟨hfinite, hcard⟩ := cylReplacementPatch_finite_card (hinj := hinj) (hfin := hfin)
    hperH hendsH hperφ hendsφ (e '' W)
    (by rw [← cylFaceEquiv_image_cylFaces hinj hfin]; exact Set.image_mono hWφ)
    (by
      rw [← cylFaceEquiv_image_cylFaces hinj hfin, ← cylFaceEquiv_image_cylFaces hinj hfin,
        ← Set.image_sdiff e.injective]
      exact Set.image_mono hrem)
  rw [← himg] at hfinite hcard
  refine ⟨?_, ?_⟩
  · exact (Set.finite_image_iff e.injective.injOn).mp hfinite
  · rw [Set.ncard_image_of_injective _ e.injective, Set.ncard_image_of_injective _ e.injective]
      at hcard
    exact hcard

end
end TiltedIsing.Impl.Interface
end
