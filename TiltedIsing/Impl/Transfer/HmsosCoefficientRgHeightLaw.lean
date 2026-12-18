-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgReferenceMarginal
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatch

/-! # Height marginal of the HMSOS exact sector

Theorem 5.1 [`thm:coefficient-rg`]; §6.3.1 [`sec:hmsos-reconstruction`]. The local limit in K2 observes the
rooted height of the same complete-fiber reference marginal.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge
open MeasureTheory
open scoped Classical ENNReal
noncomputable section

/-- The source and physical count vectors are the same, retaining all three labels. -/
theorem coefficientRgDiagonalCounts_eq_physical (n Θ₁ Θ₂ : ℕ+) :
    coefficientRgDiagonalCounts n Θ₁ Θ₂ = physicalTorusOrientationCounts n Θ₁ Θ₂ := by
  funext i
  fin_cases i <;> rfl

private theorem coefficientSectorLaw_off
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori) (k : Fin 3 → ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = k)
    (N : RGTorusPerfectEdgeMatching T) (hN : rgTorusPerfectMatchingOrientationCounts N ≠ k) :
    coefficientRgSectorLaw F hβ hξ T hT k hk N = 0 := by
  unfold coefficientRgSectorLaw
  rw [PMF.normalize_apply]
  unfold coefficientRgSectorWeight
  rw [if_neg hN, zero_mul]

/-- At the extracted physical periods, K2's rooted-height PMF is
exactly the rooted-height observation of the unconditioned physical reference. -/
theorem hmsosCoefficientRgHeightMeasure_eq
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {β : ℝ} (hβ : β ∈ (hmsosCoefficientRgFamily K hK).betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ (hmsosCoefficientRgFamily K hK).parameterRange)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) :
    let p := hmsosRgShapePeriods T hT
    ∀ hk : ∃ N : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts N =
        coefficientRgDiagonalCounts p.1 p.2.1 p.2.2,
      coefficientRgDiagonalSectorHeightMeasure (hmsosCoefficientRgFamily K hK) hβ hξ
          p.1 p.2.1 p.2.2 T hT (hmsosRgShapePeriods_lattice T hT) hk =
        (hmsosPhysicalMatchingMeasure β p.1 p.2.1 p.2.2).map
          (fun M : PlaneHoneycombMatching => matchingHeight M) := by
  let p := hmsosRgShapePeriods T hT
  let hL := hmsosRgShapePeriods_lattice T hT
  let k := coefficientRgDiagonalCounts p.1 p.2.1 p.2.2
  let k' := physicalTorusOrientationCounts p.1 p.2.1 p.2.2
  have heq : k = k' := coefficientRgDiagonalCounts_eq_physical _ _ _
  let S : Set (RGTorusPerfectEdgeMatching T) := {N | rgTorusPerfectMatchingOrientationCounts N = k'}
  let e : RootingVolumeTorusTiling p.1 p.2.1 p.2.2 ≃ S :=
    coefficientRgPhysicalSectorEquiv _ _ _ hL
  have hi : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v) := by
    have hh := quotientNeighbor_injective_positive p.1 p.2.1 p.2.2
    rw [← hL] at hh
    exact hh
  let view (N : RGTorusPerfectEdgeMatching T) := rgTorusPerfectMatchingRootedHeight N hi
  let m (M : RootingVolumeTorusTiling p.1 p.2.1 p.2.2) :=
    hmsosMatchingForgetPeriods (physicalMatchingEquiv p.1 p.2.1 p.2.2 M.1)
  dsimp only
  intro hk
  let P := coefficientRgSectorLaw (hmsosCoefficientRgFamily K hK) hβ hξ T hT k hk
  have hP (N : RGTorusPerfectEdgeMatching T) (hN : N ∉ S) : P N = 0 :=
    coefficientSectorLaw_off _ hβ hξ T hT k hk N (by intro h; exact hN (h.trans heq))
  have hmass (M : RootingVolumeTorusTiling p.1 p.2.1 p.2.2) :
      P (e M).1 = ENNReal.ofReal (physicalHmsosSectorMass β M) := by
    let P' := coefficientRgSectorLaw (hmsosRgAdmissible K hK) hβ (ξ := ()) trivial T hT k'
      (hmsosCoefficientRgSector_nonempty K T hT)
    have he : P = P' := by
      have hw : coefficientRgSectorWeight (hmsosCoefficientRgFamily K hK) hβ hξ T hT k =
          coefficientRgSectorWeight (hmsosRgAdmissible K hK) hβ (ξ := ()) trivial T hT k' := by
        funext N
        unfold coefficientRgSectorWeight
        rw [heq]
        rfl
      ext N
      unfold P P' coefficientRgSectorLaw
      simp only [PMF.normalize_apply, hw]
    rw [he]
    exact hmsosCoefficientRgSectorLaw_apply_physical K hK hβ T hT M
  have hView (M : RootingVolumeTorusTiling p.1 p.2.1 p.2.2) :
      view (e M).1 = matchingHeight (m M) := by
    have hh : coefficientRgPhysicalMatchingEquiv p.1 p.2.1 p.2.2 hL (e M).1 = M.1 :=
      (coefficientRgPhysicalMatchingEquiv p.1 p.2.1 p.2.2 hL).apply_symm_apply M.1
    unfold view m
    rw [coefficientRgPhysicalMatching_rootedHeight _ _ _ hL, hh]
    rfl
  have hmeas : Measurable (fun M : PlaneHoneycombMatching => matchingHeight M) :=
    (continuous_pi fun z => hmsosMatchingHeight_continuous z).measurable
  ext E hE
  change (P.map view).toMeasure E = _
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hE, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply]
  have hterm (N : RGTorusPerfectEdgeMatching T) :
      (view ⁻¹' E).indicator P N = S.indicator ((view ⁻¹' E).indicator P) N := by
    by_cases hN : N ∈ S
    · rw [Set.indicator_of_mem hN]
    · rw [Set.indicator_of_notMem hN, Set.indicator_apply, hP N hN, ite_self]
  simp_rw [hterm]
  rw [← tsum_subtype S]
  rw [← e.tsum_eq (fun N : S => (view ⁻¹' E).indicator P N.1)]
  rw [hmsosPhysicalMatchingMeasure, Measure.map_sum hmeas.aemeasurable]
  simp only [Measure.map_smul _ hmeas.aemeasurable, Measure.map_dirac' hmeas,
    Measure.sum_apply _ hE, Measure.smul_apply, smul_eq_mul, Function.comp_apply]
  apply tsum_congr
  intro M
  rw [Measure.dirac_apply' _ hE, Set.indicator_apply, Set.indicator_apply, hmass]
  change (if view (e M).1 ∈ E then ENNReal.ofReal (physicalHmsosSectorMass β M) else 0) =
    ENNReal.ofReal (physicalHmsosSectorMass β M) * (if matchingHeight (m M) ∈ E then 1 else 0)
  rw [hView]
  split_ifs <;> simp

end
end TiltedIsing.Impl.Transfer
end
