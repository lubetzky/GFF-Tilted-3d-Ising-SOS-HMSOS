-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgAssemblyData

/-! # A fixed, temperature-independent planar lift for the RG record

Remark 4.5 [`rem:rg-sources`]; §6.2.3 [`sec:hmsos-rooting`]. Choose an extendable lift when one
exists and otherwise a geometric lift. The same lift works at every
temperature, and zero nonextendable coefficients are included.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

/-- Choose the geometric source lift without any temperature argument. -/
def hmsosRgFixedSmallLift (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+) (hn : 1000 ≤ (n : ℕ))
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T)
    (hs : IsSmallCanonicalPattern K hK (hmsosRgPattern T n Θ₁ Θ₂ hL P.1)) :
    HmsosRgSmallLift (hmsosRgPattern T n Θ₁ Θ₂ hL P.1) :=
  if he : Nonempty (CanonicalPlanarExtension (hmsosRgPattern T n Θ₁ Θ₂ hL P.1)) then
    (Classical.choice he).rgSmallLift
  else Classical.choice (smallCanonicalPattern_geometricLift K hK hn _
    (hmsosRgPattern_black T n Θ₁ Θ₂ hL P.1)
    (hmsosRgPattern_matching T n Θ₁ Θ₂ hL P.1 P.2.2.1)
    (hmsosRgPattern_connected T n Θ₁ Θ₂ hL P) hs)

/-- The chosen fixed lift computes all three coefficient parts at every temperature. -/
theorem hmsosRgFixedSmallLift_parts (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+) (hn : 1000 ≤ (n : ℕ))
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T)
    (hs : IsSmallCanonicalPattern K hK (hmsosRgPattern T n Θ₁ Θ₂ hL P.1))
    (β : ℝ) (hR : 2 ≤ historyRadius β) :
    hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P =
      hmsosRgPlanarParts β hR (hmsosRgFixedSmallLift K hK T n Θ₁ Θ₂ hn hL P hs).pattern := by
  by_cases he : Nonempty (CanonicalPlanarExtension (hmsosRgPattern T n Θ₁ Θ₂ hL P.1))
  · rw [hmsosRgFixedSmallLift,dif_pos he,CanonicalPlanarExtension.rgSmallLift_parts]
    exact canonicalCoefficients_small_eq K hK hn β hR _ hs (Classical.choice he)
  · have hnon : ¬ HmsosRgPlanarExtendable
        (hmsosRgFixedSmallLift K hK T n Θ₁ Θ₂ hn hL P hs).pattern := by
      rintro ⟨φ,hφ⟩
      exact he ⟨(hmsosRgFixedSmallLift K hK T n Θ₁ Θ₂ hn hL P hs).extension φ hφ⟩
    change canonicalCoefficients K hK β hR _ = _
    rw [canonicalCoefficients_small_unextendable K hK β hR _ hs he]
    simp only [hmsosRgPlanarParts,dif_neg hnon]

namespace HmsosRgAssemblyData
variable {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K}

/-- The linear size cutoff implies the fixed small-diameter test. -/
theorem small_of_size (D : HmsosRgVerifiedCore K hK) (T : RGTorusShape)
    (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T)
    (hsmall : (rgTorusPatternSize P : ℝ) < D.cstar*((T.scale : ℕ) : ℝ)) :
    IsSmallCanonicalPattern K hK (hmsosRgPattern T (hmsosRgShapePeriods T hT).1
      (hmsosRgShapePeriods T hT).2.1 (hmsosRgShapePeriods T hT).2.2
      (hmsosRgShapePeriods_lattice T hT) P.1) := by
  by_contra hns
  have hh := D.exceptions T (hmsosRgShapePeriods T hT).1 (hmsosRgShapePeriods T hT).2.1
    (hmsosRgShapePeriods T hT).2.2 (hmsosRgShapePeriods_spec T hT).1.1
    (hmsosRgShapePeriods_lattice T hT) P hns
  rw [← hmsosRgShapePeriods_scale T hT] at hh
  exact (not_le_of_gt hsmall) hh

/-- The single lift used in the generic common-bulk field. -/
def smallLift (D : HmsosRgVerifiedCore K hK) (T : RGTorusShape)
    (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T)
    (hsmall : (rgTorusPatternSize P : ℝ) < D.cstar*((T.scale : ℕ) : ℝ)) :
    HmsosRgSmallLift (hmsosRgPattern T (hmsosRgShapePeriods T hT).1
      (hmsosRgShapePeriods T hT).2.1 (hmsosRgShapePeriods T hT).2.2
      (hmsosRgShapePeriods_lattice T hT) P.1) :=
  hmsosRgFixedSmallLift K hK T _ _ _ (hmsosRgShapePeriods_spec T hT).1.1
    (hmsosRgShapePeriods_lattice T hT) P (small_of_size D T hT P hsmall)

/-- The source planar lift, expressed in the generic physical diagonal chart. -/
def planarLift (D : HmsosRgVerifiedCore K hK) (T : RGTorusShape)
    (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T)
    (hsmall : (rgTorusPatternSize P : ℝ) < D.cstar*((T.scale : ℕ) : ℝ)) : RGPlanarPattern :=
  hmsosRgRotate (smallLift D T hT P hsmall).pattern

/-- Exact projection of the chosen generic lift. -/
theorem planarLift_projects (D : HmsosRgVerifiedCore K hK) (T : RGTorusShape)
    (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T)
    (hsmall : (rgTorusPatternSize P : ℝ) < D.cstar*((T.scale : ℕ) : ℝ)) :
    ∀ e, e ∈ P.1 ↔ ∃ f ∈ (planarLift D T hT P hsmall).1.1, e = rgPlanarEdgeOrbit T f :=
  (smallLift D T hT P hsmall).generic_projects T _ _ _ (hmsosRgShapePeriods_lattice T hT) P

/-- The chosen generic lift preserves the number of dimers. -/
theorem planarLift_size (D : HmsosRgVerifiedCore K hK) (T : RGTorusShape)
    (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T)
    (hsmall : (rgTorusPatternSize P : ℝ) < D.cstar*((T.scale : ℕ) : ℝ)) :
    rgTorusPatternSize P = rgPlanarPatternSize (planarLift D T hT P hsmall) := by
  rw [planarLift,hmsosRgRotate_size,(smallLift D T hT P hsmall).card,hmsosRgPattern_card]
  rfl

/-- The chosen lift has the same actual coefficient at every temperature. -/
theorem common_bulk_coefficients (D : HmsosRgVerifiedCore K hK) (β : ℝ) (ξ : Unit)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T)
    (hsmall : (rgTorusPatternSize P : ℝ) < D.cstar*((T.scale : ℕ) : ℝ)) :
    torusCoefficient D β ξ T hT P = planarCoefficient D β ξ (planarLift D T hT P hsmall) := by
  have hh := hmsosRgFixedSmallLift_parts K hK T _ _ _ (hmsosRgShapePeriods_spec T hT).1.1
    (hmsosRgShapePeriods_lattice T hT) P (small_of_size D T hT P hsmall)
    (temperature D β) (D.radiusTwo _ (le_max_left _ _))
  change (hmsosRgCoefficientParts K hK (temperature D β) _ T _ _ _ _ P).1.toReal =
    (hmsosRgPlanarParts (temperature D β) _
      (hmsosRgInverseRotate (hmsosRgRotate (smallLift D T hT P hsmall).pattern))).1.toReal
  rw [hmsosRgInverseRotate_rotate]
  exact congrArg (fun a : ENNReal × ENNReal × ENNReal => a.1.toReal) hh

end HmsosRgAssemblyData
end
end TiltedIsing.Impl.RG
