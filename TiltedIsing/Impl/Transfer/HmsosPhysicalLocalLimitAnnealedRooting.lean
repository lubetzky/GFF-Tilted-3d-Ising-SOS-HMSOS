-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAnnealedTail
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitMomentsStatement
public import TiltedIsing.Impl.Transfer.PhysicalHmsosRgSampling
import TiltedIsing.Impl.Transfer.PhysicalPalmReference

/-! # Full fiber and physical root displacement on the same atom

§6.2.3 [`sec:hmsos-rooting`]; §6.3.1 [`sec:hmsos-reconstruction`]. The first sort commutes with the
one common change of lift, including horizontal rerooting.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open MeasureTheory
open scoped Classical ENNReal
noncomputable section

/-- The root displacement of an exact fiber atom after rerooting is the
difference of the original complete fiber heights at that square. -/
theorem hmsosPhysicalRootDisplacement_reroot_fiber
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (H : PhysicalHmsosReferenceFiber φ) (z : Square) :
    hmsosPhysicalRootDisplacement (physicalHmsosReroot z (physicalHmsosRootOfHeight H.1)) =
      hmsosCompleteFiberDisplacement (physicalHmsosReferenceFiberEquiv φ H) z := by
  let K := physicalHmsosRootOfHeight H.1
  have hK : K.1 = physicalHmsosTranslate (0,0,-H.1.1 0) H.1.1 := by
    funext x
    simp [K, physicalHmsosRootOfHeight, physicalHmsosTranslate, sub_eq_add_neg]
  have hKh := physicalPalm_reference_translate H.1 (0,0,-H.1.1 0)
  have hsort : rootingT1Height K.1 z = rootingT1Height H.1.1 z - H.1.1 0 := by
    rw [hK, hKh]
    simp [physicalHmsosTranslate, sub_eq_add_neg]
  unfold hmsosPhysicalRootDisplacement
  change (physicalHmsosReroot z K).1 0 - rootingT1Height (physicalHmsosReroot z K).1 0 = _
  have htrans : (physicalHmsosReroot z K).1 =
      physicalHmsosTranslate (-z.1,-z.2,-K.1 z) K.1 := rfl
  rw [htrans, physicalPalm_reference_translate (⟨K.1,K.2.1⟩ : PhysicalHmsosHeightClass n Θ₁ Θ₂)]
  have hfirst : TiltedIsing.columnHeight
      (physicalHmsosQuotientSpin (physicalHmsosReferenceFiberEquiv φ H).1) z = H.1.1 z :=
    congrArg (fun h : PhysicalHmsosReferenceFiber φ => h.1.1 z)
      ((physicalHmsosReferenceFiberEquiv φ).symm_apply_apply H)
  have href : TiltedIsing.columnHeight φ.spin z = rootingT1Height H.1.1 z := by
    exact congrArg (fun σ => TiltedIsing.columnHeight σ z) H.2.symm
  unfold hmsosCompleteFiberDisplacement
  rw [hfirst, href]
  have hsort' : rootingT1Height (fun x => H.1.1 x - H.1.1 0) z =
      rootingT1Height H.1.1 z - H.1.1 0 := hsort
  simp [physicalHmsosTranslate, K, physicalHmsosRootOfHeight, hsort']

private def displacementTailIndicator {n Θ₁ Θ₂ : ℕ+} (r : ℕ)
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) : ℝ :=
  if (r : ℤ) ≤ |hmsosPhysicalRootDisplacement H| then 1 else 0

private theorem indicator_nonneg {n Θ₁ Θ₂ : ℕ+} (r : ℕ)
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) : 0 ≤ displacementTailIndicator r H := by
  unfold displacementTailIndicator
  split <;> norm_num

private theorem indicator_bounded {n Θ₁ Θ₂ : ℕ+} (r : ℕ) :
    ∃ B : ℝ, ∀ H : PhysicalHmsosRoot n Θ₁ Θ₂, ‖displacementTailIndicator r H‖ ≤ B := by
  refine ⟨1, fun H => ?_⟩
  unfold displacementTailIndicator
  split <;> simp

private theorem rootMeasure_tail_eq_ofReal_expectation
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) (r : ℕ) :
    hmsosPhysicalRootDisplacementMeasure β n Θ₁ Θ₂ {x | (r : ℤ) ≤ |x|} =
      ENNReal.ofReal (physicalHmsosExpectation β (displacementTailIndicator (n := n) r :
        PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ)) := by
  unfold hmsosPhysicalRootDisplacementMeasure physicalHmsosExpectation
  rw [ENNReal.ofReal_div_of_pos (physicalHmsosAtomPartition_pos β hβ n Θ₁ Θ₂),
    ENNReal.ofReal_tsum_of_nonneg
      (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ => mul_nonneg
        (show 0 ≤ physicalHmsosAtomWeight β n Θ₁ Θ₂ H from (Real.exp_pos _).le)
        (indicator_nonneg r H))
      (physicalHmsosRootObservable_summable β hβ _ (indicator_bounded r))]
  rw [Measure.smul_apply, Measure.sum_apply _ MeasurableSet.of_discrete, div_eq_mul_inv, mul_comm]
  congr 1
  apply tsum_congr
  intro H
  rw [Measure.smul_apply, ENNReal.ofReal_mul
    (show 0 ≤ physicalHmsosAtomWeight β n Θ₁ Θ₂ H from (Real.exp_pos _).le)]
  by_cases h : (r : ℤ) ≤ |hmsosPhysicalRootDisplacement H|
  · simp [displacementTailIndicator, h, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  · simp [displacementTailIndicator, h, Measure.dirac_apply' _ MeasurableSet.of_discrete]

/-- The sole reindexing of a sampled fiber, keeping both the physical
root displacement event and the complete-fiber partition. -/
private theorem completeFiberTail_eq_weightedRootIndicators
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hβ : 0 < β)
    (hnorm : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (z : HmsosPhysicalBaseSquares n) (r : ℕ) :
    (hmsosCompleteFiberPMF β hnorm (physicalHmsosMatchingReference M)).toOuterMeasure
      {σ | r ≤ (hmsosCompleteFiberDisplacement σ (hmsosPhysicalBaseSquare z)).natAbs} =
      ∑' H : PhysicalHmsosReferenceFiber (physicalHmsosMatchingReference M),
        ENNReal.ofReal (physicalHmsosCompleteFiberMass β (⟨M,H⟩ :
          RootingVolumeExactPreimageSum n Θ₁ Θ₂)) *
        ENNReal.ofReal (displacementTailIndicator r
          (physicalHmsosReroot (hmsosPhysicalBaseSquare z) (physicalHmsosRootOfHeight H.1))) := by
  let φ := physicalHmsosMatchingReference M
  let e := physicalHmsosReferenceFiberEquiv φ
  rw [PMF.toOuterMeasure_apply]
  rw [← e.tsum_eq]
  apply tsum_congr
  intro H
  have hevent :
      r ≤ (hmsosCompleteFiberDisplacement (e H) (hmsosPhysicalBaseSquare z)).natAbs ↔
        (r : ℤ) ≤ |hmsosPhysicalRootDisplacement
          (physicalHmsosReroot (hmsosPhysicalBaseSquare z) (physicalHmsosRootOfHeight H.1))| := by
    rw [hmsosPhysicalRootDisplacement_reroot_fiber, ← Int.natCast_natAbs, Int.ofNat_le]
  have hmass : hmsosCompleteFiberPMF β hnorm φ (e H) =
      ENNReal.ofReal (physicalHmsosCompleteFiberMass β (⟨M,H⟩ :
        RootingVolumeExactPreimageSum n Θ₁ Θ₂)) := by
    unfold hmsosCompleteFiberPMF hmsosPeriodicCompleteFiberPMF_of_summable
    rw [PMF.normalize_apply]
    unfold hmsosPeriodicCompleteStateWeight
    rw [physicalHmsosReferenceFiber_weight]
    have hsum :
        (∑' s : HmsosPeriodicCompleteFiberState φ,
          ENNReal.ofReal (quotientFiberBoltzmannWeight β _ φ.quotientHeight s.1)) =
          ENNReal.ofReal (physicalHmsosCompleteFiberPartition β M) :=
      (physicalHmsosCompleteFiberPartition_eq_rgPartition β hβ M).symm
    rw [hsum]
    exact (ENNReal.ofReal_div_of_pos (physicalHmsosCompleteFiberPartition_pos β hβ M)).symm
  simp only [Set.indicator, Set.mem_setOf_eq]
  change (if r ≤ (hmsosCompleteFiberDisplacement (e H) (hmsosPhysicalBaseSquare z)).natAbs
    then hmsosCompleteFiberPMF β hnorm φ (e H) else 0) = _
  rw [hmass]
  by_cases h : r ≤ (hmsosCompleteFiberDisplacement (e H) (hmsosPhysicalBaseSquare z)).natAbs
  · simp [h, displacementTailIndicator, hevent.mp h]
  · have h' := mt hevent.mpr h
    rw [if_neg h, displacementTailIndicator, if_neg h', ENNReal.ofReal_zero, mul_zero]

local instance hmsosAnnealedRootingReferenceMeasurable (n Θ₁ Θ₂ : ℕ+) :
    MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂) := ⊤

/-- The complete reference/fiber sampler followed by a uniform physical
root gives the displacement event under the exact physical Gibbs law. -/
theorem hmsosAnnealedDisplacementMass_eq_rootMeasure
    (β : ℝ) (hβ : 0 < β) (hnorm : hmsosCompleteFiberNormalizationThreshold ≤ β)
    (n Θ₁ Θ₂ : ℕ+) (r : ℕ) :
    hmsosAnnealedDisplacementMass β hnorm
        (hmsosPhysicalFootprintReferenceMeasure β n Θ₁ Θ₂) r =
      hmsosPhysicalRootDisplacementMeasure β n Θ₁ Θ₂ {x | (r : ℤ) ≤ |x|} := by
  let Atom := RootingVolumeExactPreimageSum n Θ₁ Θ₂
  let f : PhysicalHmsosRoot n Θ₁ Θ₂ → ℝ := displacementTailIndicator r
  let g (p : Atom) (z : HmsosPhysicalBaseSquares n) : ℝ :=
    f (physicalHmsosReroot (hmsosPhysicalBaseSquare z) (physicalHmsosRootOfHeight p.2.1))
  let w (p : Atom) : ℝ := physicalHmsosHeightClassWeight β n Θ₁ Θ₂ p.2.1
  let Z := physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂
  have hZ : 0 < Z := physicalHmsosDiagonalSectorPartition_pos β hβ n Θ₁ Θ₂
  let a : ENNReal := ((n : ℕ)^2 : ENNReal)⁻¹
  let ar : ℝ := ((n : ℕ) : ℝ)⁻¹ ^ 2
  have ha : a = ENNReal.ofReal ar := by
    simp [a, ar, ENNReal.inv_pow]
  have gf (p : Atom) (z : HmsosPhysicalBaseSquares n) : 0 ≤ g p z := indicator_nonneg r _
  have hw (p : Atom) : 0 ≤ w p := (Real.exp_pos _).le
  have hsum :
      hmsosAnnealedDisplacementMass β hnorm
          (hmsosPhysicalFootprintReferenceMeasure β n Θ₁ Θ₂) r =
        a * ∑' p : Atom, ENNReal.ofReal (w p / Z) *
          ∑ z : HmsosPhysicalBaseSquares n, ENNReal.ofReal (g p z) := by
    unfold hmsosAnnealedDisplacementMass hmsosPhysicalFootprintReferenceMeasure
    simp only [lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul]
    have hmeas (u : PeriodicFootprintReference n Θ₁ Θ₂ → ENNReal) : Measurable u :=
      fun _ _ => trivial
    simp_rw [lintegral_dirac' _ (hmeas _), completeFiberTail_eq_weightedRootIndicators β hβ hnorm]
    congr 1
    rw [ENNReal.tsum_sigma']
    apply tsum_congr
    intro M
    simp_rw [Finset.mul_sum, ← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    apply tsum_congr
    intro H
    apply Finset.sum_congr rfl
    intro z _
    let p : Atom := ⟨M,H⟩
    have hfiber : 0 ≤ physicalHmsosCompleteFiberMass β p :=
      div_nonneg (hw p) (physicalHmsosCompleteFiberPartition_pos β hβ M).le
    rw [← mul_assoc, ← ENNReal.ofReal_mul' hfiber,
      (physicalHmsos_sectorFiber_mass β hβ p).2.2]
  have hf := (physicalHmsos_root_average β hβ n Θ₁ Θ₂).2.1 f (indicator_bounded r)
  rw [rootMeasure_tail_eq_ofReal_expectation β hβ, ← hf.2, hsum]
  unfold physicalHmsosDiagonalRootExpectation
  rw [ENNReal.ofReal_div_of_pos hZ, ENNReal.ofReal_tsum_of_nonneg _ hf.1]
  · rw [ha, div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro p
    have he : physicalHmsosRootAverage f (physicalHmsosRootOfHeight p.2.1) =
        ar * ∑ z : HmsosPhysicalBaseSquares n, g p z := rfl
    rw [he, ENNReal.ofReal_mul (hw p), ENNReal.ofReal_mul (by positivity : 0 ≤ ar),
      ENNReal.ofReal_sum_of_nonneg (fun z _ => gf p z), ENNReal.ofReal_div_of_pos hZ]
    simp only [div_eq_mul_inv]
    ac_rfl
  · intro p
    exact mul_nonneg (hw p) (by
      change 0 ≤ ar * ∑ z : HmsosPhysicalBaseSquares n, g p z
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => gf p z))

end
end TiltedIsing.Impl.Transfer
end
