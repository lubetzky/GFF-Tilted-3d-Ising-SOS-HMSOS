-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceSectorImageIdentification
public import TiltedIsing.Impl.RG.CoefficientRgStatementsLocalLimit
import Mathlib.Tactic

/-! # Height observation of the interface image in the exact sector -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Lozenge Interface Transfer
open scoped ENNReal Classical InterfaceDiscreteMeasurable

/-- The two quotient presentations give the same rooted height. Both
lifts read the orientation of the quotient vertex (Theorem 5.1 [`thm:coefficient-rg`]). -/
theorem coefficientRgPhysicalMatchingEquiv_rootedHeight
    {T : RGTorusShape} (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : RGTorusPerfectEdgeMatching T)
    (hi : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v)) :
    rgTorusPerfectMatchingRootedHeight M hi =
      matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂
        (coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL M)) := by
  change matchingHeight ((rgTorusPerfectMatchingToHoneycomb M).lift_of_injective hi) =
    matchingHeight ((Equiv.cast (congrArg HoneycombTorusMatching hL)
      (rgTorusPerfectMatchingToHoneycomb M)).lift_of_injective
      (quotientNeighbor_injective_positive n Θ₁ Θ₂))
  have liftHeight_eq {L L' : AddSubgroup HexCoord} (h : L = L')
      (m : HoneycombTorusMatching L)
      (h₁ : ∀ v, Function.Injective (quotientNeighbor L v))
      (h₂ : ∀ v, Function.Injective (quotientNeighbor L' v)) :
      matchingHeight (m.lift_of_injective h₁) =
        matchingHeight ((Equiv.cast (congrArg HoneycombTorusMatching h) m).lift_of_injective h₂) := by
    cases h
    rfl
  exact liftHeight_eq hL _ hi _

/-- When the signed completion equals the actual image mass, the sector
height law is the observation of that image law by the physical rooted
height (Theorem 5.1 [`thm:coefficient-rg`]; §6.5.1 [`sec:interface-rooting`]). -/
theorem interfaceSectorHeightMeasure_eq_of_completion
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (F : RGAdmissible (ℝ × ℝ))
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (T : RGTorusShape)
    (hT : T ∈ F.tori) (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (hk : ∃ N : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts N = coefficientRgDiagonalCounts n Θ₁ Θ₂)
    (hw : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      ENNReal.ofReal (rgTorusPatternCompletion (F.torusCoefficient β ξ T hT)
        (coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL M).1.1) = interfaceImageMass U β hn M) :
    coefficientRgDiagonalSectorHeightMeasure F hβ hξ n Θ₁ Θ₂ T hT hL hk =
      (interfaceImageMeasure U β hn).map
        (fun M : RootingVolumeTorusTiling n Θ₁ Θ₂ =>
          matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂ M.1)) := by
  classical
  have hc : coefficientRgDiagonalCounts n Θ₁ Θ₂ = physicalTorusOrientationCounts n Θ₁ Θ₂ := by
    funext i
    fin_cases i <;> rfl
  have hi : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v) := by
    rw [hL]
    exact quotientNeighbor_injective_positive n Θ₁ Θ₂
  let S : Set (RGTorusPerfectEdgeMatching T) :=
    {N | rgTorusPerfectMatchingOrientationCounts N = physicalTorusOrientationCounts n Θ₁ Θ₂}
  let e : RootingVolumeTorusTiling n Θ₁ Θ₂ ≃ S := coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL
  let o (N : RGTorusPerfectEdgeMatching T) := rgTorusPerfectMatchingRootedHeight N hi
  let o' (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :=
    matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂ M.1)
  let P := coefficientRgSectorLaw F hβ hξ T hT (physicalTorusOrientationCounts n Θ₁ Θ₂) (hc ▸ hk)
  let μ := interfaceImageMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn
  have hview (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : o (e M).1 = o' M := by
    change rgTorusPerfectMatchingRootedHeight (e M).1 hi = o' M
    rw [coefficientRgPhysicalMatchingEquiv_rootedHeight n Θ₁ Θ₂ hL]
    change matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂
      ((coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL)
        ((coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL).symm M.1))) = _
    rw [Equiv.apply_symm_apply]
  have hzero (N : RGTorusPerfectEdgeMatching T) (hN : N ∉ S) : P N = 0 := by
    unfold P coefficientRgSectorLaw
    rw [PMF.normalize_apply]
    simp [coefficientRgSectorWeight, show rgTorusPerfectMatchingOrientationCounts N ≠
      physicalTorusOrientationCounts n Θ₁ Θ₂ from hN]
  let : Finite (RootingVolumeTorusTiling n Θ₁ Θ₂) := Finite.of_injective e e.injective
  let : MeasurableSingletonClass (RootingVolumeTorusTiling n Θ₁ Θ₂) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hP : coefficientRgSectorLaw F hβ hξ T hT (coefficientRgDiagonalCounts n Θ₁ Θ₂) hk = P := by
    have sectorLaw_eq (k l : Fin 3 → ℕ) (he : k = l)
        (h₁ : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = k)
        (h₂ : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = l) :
        coefficientRgSectorLaw F hβ hξ T hT k h₁ =
          coefficientRgSectorLaw F hβ hξ T hT l h₂ := by
      subst l
      rfl
    exact sectorLaw_eq _ _ hc hk _
  change ((coefficientRgSectorLaw F hβ hξ T hT
    (coefficientRgDiagonalCounts n Θ₁ Θ₂) hk).map o).toMeasure = μ.map o'
  rw [hP]
  have ho' : Measurable o' := measurable_from_top
  ext E hE
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hE,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
  have hterm (N : RGTorusPerfectEdgeMatching T) :
      (o ⁻¹' E).indicator P N = S.indicator ((o ⁻¹' E).indicator P) N := by
    by_cases hN : N ∈ S
    · rw [Set.indicator_of_mem hN]
    · rw [Set.indicator_of_notMem hN, Set.indicator_apply, hzero N hN, ite_self]
  simp_rw [hterm]
  rw [← tsum_subtype S, ← e.tsum_eq (fun N : S => (o ⁻¹' E).indicator P N.1)]
  rw [Measure.map_apply ho' hE]
  conv_rhs => rw [← Measure.sum_smul_dirac μ]
  rw [Measure.sum_apply _ (ho' hE)]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (ho' hE)]
  apply tsum_congr
  intro M
  rw [Set.indicator_apply, Set.indicator_apply, Set.mem_preimage, hview,
    interfaceSectorLaw_apply_eq_image_of_completion U F hβ hξ hn T hT hL (hc ▸ hk) hw M]
  change (if o' M ∈ E then μ {M} else 0) = μ {M} * (if o' M ∈ E then 1 else 0)
  split_ifs <;> simp

/-! ## Statement

The diagonal period lattice and exact physical counts determine the
finite sector. The finite sector PMF normalizes the signed completion.
At each physical tiling, the completion equals the interface image mass
by the identified upstream coefficient input. Both sides push the
normalized law forward to the same rooted height via the quotient lift.
-/

end TiltedIsing.Impl.RG
