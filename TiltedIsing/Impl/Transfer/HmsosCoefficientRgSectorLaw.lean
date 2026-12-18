-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgWitness
public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgPeriods

/-! # The normalized exact-sector law, atom by atom

Theorem 5.1 [`thm:coefficient-rg`]; §6.2.3 [`sec:hmsos-rooting`]. Normalizing the RG completion on
orientation counts gives the reference marginal of the physical law.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open MeasureTheory
open scoped Classical ENNReal
noncomputable section

/-- For the HMSOS family every physical count sector in its range is attainable. -/
theorem hmsosCoefficientRgSector_nonempty
    (K : Set (ℝ × ℝ)) (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) :
    let p := hmsosRgShapePeriods T hT
    ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = physicalTorusOrientationCounts p.1 p.2.1 p.2.2 := by
  let p := hmsosRgShapePeriods T hT
  obtain ⟨M, hM⟩ := gammaCompatible_nonempty p.1 p.2.1 p.2.2 (1 / 2) (by
    intro z hz
    have hr : (z : ℝ) * 2 = 1 := by linarith
    have hi : z * 2 = 1 := by exact_mod_cast hr
    omega)
  let e := coefficientRgPhysicalSectorEquiv p.1 p.2.1 p.2.2 (hmsosRgShapePeriods_lattice T hT)
  exact ⟨(e ⟨M, hM⟩).1, (e ⟨M, hM⟩).2⟩

/-- The orientation-count sector PMF evaluated at the RG encoding of a
physical reference gives precisely its physical complete-fiber mass. -/
theorem hmsosCoefficientRgSectorLaw_apply_physical
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) {β : ℝ}
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K)
    (M : let p := hmsosRgShapePeriods T hT
      RootingVolumeTorusTiling p.1 p.2.1 p.2.2) :
    let p := hmsosRgShapePeriods T hT
    let e := coefficientRgPhysicalSectorEquiv p.1 p.2.1 p.2.2 (hmsosRgShapePeriods_lattice T hT)
    coefficientRgSectorLaw (hmsosRgAdmissible K hK) hβ (ξ := ()) trivial T hT
      (physicalTorusOrientationCounts p.1 p.2.1 p.2.2)
      (hmsosCoefficientRgSector_nonempty K T hT) (e M).1 =
        ENNReal.ofReal (physicalHmsosSectorMass β M) := by
  let p := hmsosRgShapePeriods T hT
  let k := physicalTorusOrientationCounts p.1 p.2.1 p.2.2
  let e := coefficientRgPhysicalSectorEquiv p.1 p.2.1 p.2.2 (hmsosRgShapePeriods_lattice T hT)
  let w (N : RGTorusPerfectEdgeMatching T) :=
    ENNReal.ofReal (rgTorusPatternCompletion
      ((hmsosRgAdmissible K hK).torusCoefficient β () T hT) N.1)
  let S : Set (RGTorusPerfectEdgeMatching T) := {N | rgTorusPerfectMatchingOrientationCounts N = k}
  have hw (N : RGTorusPerfectEdgeMatching T) :
      coefficientRgSectorWeight (hmsosRgAdmissible K hK) hβ (ξ := ()) trivial T hT k N =
        S.indicator w N := by
    classical
    unfold coefficientRgSectorWeight
    by_cases h : rgTorusPerfectMatchingOrientationCounts N = k
    · rw [Set.indicator_of_mem (show N ∈ S from h), if_pos h]
    · rw [Set.indicator_of_notMem (show N ∉ S from h), if_neg h]
  have hw' (M : RootingVolumeTorusTiling p.1 p.2.1 p.2.2) :
      w (e M).1 = ENNReal.ofReal (physicalHmsosCompleteFiberPartition β M) :=
    congrArg ENNReal.ofReal (hmsosCoefficientRgCompletion_eq_physical K hK hβ T hT () M)
  have hpos := (hmsosRgAdmissible K hK).beta_positive β hβ
  have hsum := physicalHmsos_completeFiberPartition_sum β hpos p.1 p.2.1 p.2.2
  have hZ : (∑' N : RGTorusPerfectEdgeMatching T, S.indicator w N) =
      ENNReal.ofReal (physicalHmsosDiagonalSectorPartition β p.1 p.2.1 p.2.2) := by
    rw [← tsum_subtype S w]
    let eS : RootingVolumeTorusTiling p.1 p.2.1 p.2.2 ≃ S := e
    rw [← eS.tsum_eq (fun N : S => w N.1)]
    change (∑' N, w (e N).1) = _
    simp_rw [hw']
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun N => (physicalHmsosCompleteFiberPartition_pos β hpos N).le) hsum.1, hsum.2]
  change coefficientRgSectorLaw (hmsosRgAdmissible K hK) hβ (ξ := ()) trivial T hT
    k _ (e M).1 = _
  unfold coefficientRgSectorLaw
  rw [PMF.normalize_apply]
  simp_rw [hw]
  rw [hZ, Set.indicator_of_mem (show (e M).1 ∈ S from (e M).2), hw']
  unfold physicalHmsosSectorMass
  rw [ENNReal.ofReal_div_of_pos (physicalHmsosDiagonalSectorPartition_pos β hpos _ _ _),
    div_eq_mul_inv]

/-- The conversion preserves the rooted periodic height. -/
theorem coefficientRgPhysicalMatching_rootedHeight
    {T : RGTorusShape} (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : RGTorusPerfectEdgeMatching T)
    (hi : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v)) :
    rgTorusPerfectMatchingRootedHeight M hi =
      matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂
        (coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL M)) := by
  unfold rgTorusPerfectMatchingRootedHeight rgTorusPerfectMatchingToPeriodic
  change matchingHeight ((rgTorusPerfectMatchingToHoneycomb M).lift_of_injective hi) =
    matchingHeight ((Equiv.cast (congrArg HoneycombTorusMatching hL)
      (rgTorusPerfectMatchingToHoneycomb M)).lift_of_injective
      (quotientNeighbor_injective_positive n Θ₁ Θ₂))
  generalize rgTorusPerfectMatchingToHoneycomb M = N
  generalize quotientNeighbor_injective_positive n Θ₁ Θ₂ = hphys
  revert hphys
  generalize diagonalLattice n Θ₁ Θ₂ = L at hL ⊢
  cases hL
  intro hphys
  rfl

end
end TiltedIsing.Impl.Transfer
end
