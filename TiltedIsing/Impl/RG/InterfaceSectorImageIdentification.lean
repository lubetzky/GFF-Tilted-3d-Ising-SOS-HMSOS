-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedConditionalLocalityStatement
public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMatching

/-! # Normalize the interface completion on the exact count sector -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Lozenge Interface Transfer
open scoped ENNReal Classical InterfaceDiscreteMeasurable

/-- Exact-sector normalization reindexes the complete image weights via the
diagonal sector equivalence. The weight equality is the coefficient
identification needed from the interface RG input (eq. (4.5) [`eq:interface-image-weight`]; §6.5.1 [`sec:interface-rooting`]). -/
theorem interfaceSectorLaw_apply_eq_image_of_completion
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (F : RGAdmissible (ℝ × ℝ))
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (T : RGTorusShape)
    (hT : T ∈ F.tori) (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (hk : ∃ N : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts N = physicalTorusOrientationCounts n Θ₁ Θ₂)
    (hw : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      ENNReal.ofReal (rgTorusPatternCompletion (F.torusCoefficient β ξ T hT)
        (coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL M).1.1) = interfaceImageMass U β hn M)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    coefficientRgSectorLaw F hβ hξ T hT (physicalTorusOrientationCounts n Θ₁ Θ₂) hk
      (coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL M).1 =
      interfaceImageMeasure U β hn {M} := by
  classical
  let S : Set (RGTorusPerfectEdgeMatching T) :=
    {N | rgTorusPerfectMatchingOrientationCounts N = physicalTorusOrientationCounts n Θ₁ Θ₂}
  let e : RootingVolumeTorusTiling n Θ₁ Θ₂ ≃ S := coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL
  let w (N : RGTorusPerfectEdgeMatching T) :=
    ENNReal.ofReal (rgTorusPatternCompletion (F.torusCoefficient β ξ T hT) N.1)
  have hweight : coefficientRgSectorWeight F hβ hξ T hT
      (physicalTorusOrientationCounts n Θ₁ Θ₂) = S.indicator w := by
    funext N
    by_cases hN : rgTorusPerfectMatchingOrientationCounts N = physicalTorusOrientationCounts n Θ₁ Θ₂
    · simp only [coefficientRgSectorWeight, ite_eq_left hN, Set.indicator_of_mem (show N ∈ S from hN), w]
    · simp only [coefficientRgSectorWeight, ite_eq_right hN, Set.indicator_of_notMem (show N ∉ S from hN)]
  have hsum : (∑' N : RGTorusPerfectEdgeMatching T, S.indicator w N) =
      ∑' N : RootingVolumeTorusTiling n Θ₁ Θ₂, interfaceImageMass U β hn N := by
    rw [← tsum_subtype S w, ← e.tsum_eq (fun N : S => w N.1)]
    exact tsum_congr hw
  unfold coefficientRgSectorLaw
  have hM : w (e M).1 = interfaceImageMass U β hn M := hw M
  rw [PMF.normalize_apply, hweight, hsum, Set.indicator_of_mem (e M).2, hM, mul_comm]
  rw [interfaceImageMeasure, Measure.smul_apply, Measure.sum_apply _ (MeasurableSpace.measurableSet_top)]
  simp only [smul_eq_mul]
  congr 1
  rw [tsum_eq_single M]
  · simp [Measure.smul_apply, Measure.dirac_apply' _ (MeasurableSpace.measurableSet_top)]
  · intro M' hM'
    simp [Measure.smul_apply, Measure.dirac_apply' _ (MeasurableSpace.measurableSet_top), hM'.symm]

/-- The image orientation measure is the observation of the count-sector
PMF. The physical observations are made in the same quotient-lift
convention as the finite-volume joint-law encoder. -/
theorem interfaceSectorOrientationMeasure_eq_of_completion
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (F : RGAdmissible (ℝ × ℝ))
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (T : RGTorusShape)
    (hT : T ∈ F.tori) (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (hk : ∃ N : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts N = physicalTorusOrientationCounts n Θ₁ Θ₂)
    (hw : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      ENNReal.ofReal (rgTorusPatternCompletion (F.torusCoefficient β ξ T hT)
        (coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL M).1.1) = interfaceImageMass U β hn M) :
    ((coefficientRgSectorLaw F hβ hξ T hT (physicalTorusOrientationCounts n Θ₁ Θ₂) hk).map
      (fun (N : RGTorusPerfectEdgeMatching T) (x : ℤ × ℤ) =>
        (physicalMatchingEquiv n Θ₁ Θ₂ (coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL N)).val
          (blackVertex x))).toMeasure =
      (interfaceImageMeasure U β hn).map
        (fun (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (x : ℤ × ℤ) =>
          (physicalMatchingEquiv n Θ₁ Θ₂ M.1).val (blackVertex x)) := by
  classical
  let S : Set (RGTorusPerfectEdgeMatching T) :=
    {N | rgTorusPerfectMatchingOrientationCounts N = physicalTorusOrientationCounts n Θ₁ Θ₂}
  let e : RootingVolumeTorusTiling n Θ₁ Θ₂ ≃ S := coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL
  let P := coefficientRgSectorLaw F hβ hξ T hT (physicalTorusOrientationCounts n Θ₁ Θ₂) hk
  let o (N : RGTorusPerfectEdgeMatching T) (x : ℤ × ℤ) :=
    (physicalMatchingEquiv n Θ₁ Θ₂ (coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL N)).val
      (blackVertex x)
  let o' (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (x : ℤ × ℤ) :=
    (physicalMatchingEquiv n Θ₁ Θ₂ M.1).val (blackVertex x)
  let μ := interfaceImageMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn
  have hview (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : o (e M).1 = o' M := by
    change (fun x => (physicalMatchingEquiv n Θ₁ Θ₂
      ((coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL)
        ((coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL).symm M.1))).val (blackVertex x)) = _
    rw [Equiv.apply_symm_apply]
  have hzero (N : RGTorusPerfectEdgeMatching T) (hN : N ∉ S) : P N = 0 := by
    unfold P coefficientRgSectorLaw
    rw [PMF.normalize_apply]
    simp [coefficientRgSectorWeight, show rgTorusPerfectMatchingOrientationCounts N ≠
      physicalTorusOrientationCounts n Θ₁ Θ₂ from hN]
  letI : Finite (RootingVolumeTorusTiling n Θ₁ Θ₂) := Finite.of_injective e e.injective
  letI : MeasurableSingletonClass (RootingVolumeTorusTiling n Θ₁ Θ₂) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have ho' : Measurable o' := measurable_from_top
  change (P.map o).toMeasure = μ.map o'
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
    interfaceSectorLaw_apply_eq_image_of_completion U F hβ hξ hn T hT hL hk hw M]
  change (if o' M ∈ E then μ {M} else 0) = μ {M} * (if o' M ∈ E then 1 else 0)
  split_ifs <;> simp

/-! ## Statement

The source takes the physical image weights from the three-stage completion
and restricts the RG completion to the count sector before dividing by its
partition function. The equivalence uses the actual diagonal period lattice
and the physical counts for all three orientations. The input `hw` is the
coefficient identification for each physical tiling. The helper proves the
normalization identity on that tiling's atom in the two laws. The map
identity sums those atoms with the physical black-site orientation readout.
-/

end TiltedIsing.Impl.RG
