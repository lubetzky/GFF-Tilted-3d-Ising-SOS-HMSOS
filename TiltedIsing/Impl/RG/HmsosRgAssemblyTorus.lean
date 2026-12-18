-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgAssemblyData

/-! # Torus envelope fields on the generic RG carrier

§4 [`sec:model-grassmann`]; §6.2.3 [`sec:hmsos-rooting`]. Region and area transport includes
winding patterns. The correction is bounded by the very same constant
used for bounded shape, as required by `RGAdmissible`.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section

/-- Fatness transfer for any presentation of the standard physical shape. -/
theorem hmsosRgFatPattern_of_shape (n Θ₁ Θ₂ : ℕ+) (T : RGTorusShape)
    (hshape : T = hmsosRgTorusShape n Θ₁ Θ₂)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : RGTorusPattern T) (ε r : {x : ℝ // 0 < x})
    (hf : IsFatTorusPattern n Θ₁ Θ₂
      (periodicTilePattern n Θ₁ Θ₂ (hmsosRgPattern T n Θ₁ Θ₂ hL P.1) : Set _) ε r) :
    rgIsFatTorusPattern T P ε r := by
  subst T
  exact (hmsosRgPlaneEquiv_fatPattern n Θ₁ Θ₂ P ε r).mpr hf

namespace HmsosRgAssemblyData
variable {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K}

/-- R1 covariance on the generic edge-orbit carrier. -/
theorem torus_translation (D : HmsosRgVerifiedCore K hK) (β : ℝ) (ξ : Unit)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P Q : RGTorusPattern T)
    (h : rgTorusTranslationRelated T P Q) :
    torusCoefficient D β ξ T hT P = torusCoefficient D β ξ T hT Q := by
  let p := hmsosRgShapePeriods T hT
  have he := ((D.positive (temperature D β) (le_max_left _ _)).torus
    T p.1 p.2.1 p.2.2 (hmsosRgShapePeriods_spec T hT).1.1
    (hmsosRgShapePeriods_lattice T hT)).2.1 P Q h
  exact congrArg Prod.fst he

/-- The actual nonzero fat envelope has a nonzero ENNReal coefficient part. -/
theorem torusFat_nonzero (D : HmsosRgVerifiedCore K hK) (β : ℝ) (ξ : Unit)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T)
    (hf : torusFat D β ξ T hT P) :
    (hmsosRgCoefficientParts K hK (temperature D β) (D.radiusTwo _ (le_max_left _ _))
      T (hmsosRgShapePeriods T hT).1 (hmsosRgShapePeriods T hT).2.1
      (hmsosRgShapePeriods T hT).2.2 (hmsosRgShapePeriods_lattice T hT) P).2.2 ≠ 0 := by
  intro he
  exact hf (by simp [torusFatEnvelope,torusParts,hmsosRgRealParts,he])

/-- Size and fat geometry now use exactly the generic record's quotient convention. -/
theorem torus_fat_geometry (D : HmsosRgVerifiedCore K hK) (β : ℝ)
    (hβ : β ∈ betaRange D) (ξ : Unit) (T : RGTorusShape) (hT : T ∈ hmsosRgTori K)
    (P : RGTorusPattern T) (hf : torusFat D β ξ T hT P) :
    historyBudget β ≤ rgTorusPatternSize P ∧
      rgIsFatTorusPattern T P ⟨D.epsilon β,D.epsilon_pos β hβ⟩
        ⟨historyRadius β/2,D.radius_pos β hβ⟩ := by
  let p := hmsosRgShapePeriods T hT
  have ht : temperature D β = β := max_eq_right hβ
  have he := ((D.envelopes (temperature D β) (le_max_left _ _)).torus
    T p.1 p.2.1 p.2.2 (hmsosRgShapePeriods_spec T hT).1.1
    (hmsosRgShapePeriods_lattice T hT) P).2.2.2 (torusFat_nonzero D β ξ T hT P hf)
  simp only [ht] at he
  exact ⟨he.1,hmsosRgFatPattern_of_shape p.1 p.2.1 p.2.2 T
    (hmsosRgShapePeriods_spec T hT).2 (hmsosRgShapePeriods_lattice T hT) P _ _ he.2⟩

/-- The torus fat count has the required common `shapeConstant / scale` correction. -/
theorem torus_fat_count (D : HmsosRgVerifiedCore K hK) (β : ℝ)
    (hβ : β ∈ betaRange D) (ξ : Unit) (T : RGTorusShape) (hT : T ∈ hmsosRgTori K)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) :
    ((rgTorusRootedPatterns T root s (torusFat D β ξ T hT)).ncard : ℝ) ≤
      Real.exp ((D.epsilon β + shapeConstant D / ((T.scale : ℕ) : ℝ)) * (s : ℝ)) := by
  by_cases hs : s = 0
  · subst s
    have he : rgTorusRootedPatterns T root 0 (torusFat D β ξ T hT) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro P hP
      have hp : 0 < rgTorusPatternSize P := Finset.card_pos.mpr P.2.1
      have hz := hP.1
      omega
    simp [he]
  · let p := hmsosRgShapePeriods T hT
    have hg := (D.envelopes (temperature D β) (le_max_left _ _)).torusFatCount
      T p.1 p.2.1 p.2.2 (hmsosRgShapePeriods_spec T hT).1.1
      (hmsosRgShapePeriods_lattice T hT) root ⟨s,Nat.pos_of_ne_zero hs⟩
    have hb := Set.ncard_le_ncard (s := rgTorusRootedPatterns T root s (torusFat D β ξ T hT))
      (t := rgTorusRootedPatterns T root s (fun P =>
        (hmsosRgCoefficientParts K hK (temperature D β) (D.radiusTwo _ (le_max_left _ _))
          T p.1 p.2.1 p.2.2 (hmsosRgShapePeriods_lattice T hT) P).2.2 ≠ 0))
      (fun P hP => ⟨hP.1,torusFat_nonzero D β ξ T hT P hP.2.1,hP.2.2⟩) hg.1
    apply ((Nat.cast_le (α := ℝ)).mpr hb).trans
    apply hg.2.trans
    apply Real.exp_le_exp.mpr
    have ht : temperature D β = β := max_eq_right hβ
    simp only [ht]
    rw [← hmsosRgShapePeriods_scale T hT]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (le_max_left D.entropyCorrection (Classical.choose (hmsosRgTori_bounded K hK)))
      (show (0 : ℝ) ≤ (T.scale : ℕ) from Nat.cast_nonneg _))

end HmsosRgAssemblyData
end
end TiltedIsing.Impl.RG
