-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3CompactStatement
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellArityBound
public import TiltedIsing.Impl.RG.ReferenceUVTorusNormalizedShell
import TiltedIsing.Impl.RG.ReferenceUVTorusDilationLog
import TiltedIsing.Impl.RG.ReferenceUVTorusBareEndpoint
import TiltedIsing.Impl.RG.ReferenceUVTorusBareQuarticEndpoint

/-! # Bare data immediately before the transported partial top shell -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- With unit upper dilation and lower scale equal to the upper scale,
both band covariances vanish. The two ordered measure constructions
therefore give the same coefficient before the partial top is integrated. -/
theorem nativeUVC3TopCoefficient_unit_emptyBand
    {q f : ℕ} (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (M r : ℕ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    nativeUVC3TopCoefficient L width hL hw ⟨1, by norm_num⟩ M M r χ α j =
      referenceUV_torusCoefficient (r := r) L hL (nativeUVTorusPotential L width hL hw) χ α M M 0 j := by
  classical
  let t : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let v := nativeUVTorusPotential L width hL hw
  have hband (ω : Bool) (x : ℝ × ℝ) : nativeUVC3TopSpatialBand L hL t M M ω x = 0 := by
    have hm (p : ℤ × ℤ) : nativeUVC3TopBandMultiplier L t M M ω p = 0 := by
      unfold nativeUVC3TopBandMultiplier
      rw [nativeUVC3TopCutoff_one]
      simp
    simp only [nativeUVC3TopSpatialBand, hm, zero_mul, Finset.sum_const_zero, mul_zero]
  have hcov {n : ℕ} (w w' : Fin n → Bool) (x y : Fin n → ℝ × ℝ) :
      nativeUVC3TopOccurrenceCovariance L hL t M M w w' x y =
        referenceUV_torusOccurrenceCovariance L hL M M 0 w w' x y := by
    ext i k
    simp only [nativeUVC3TopOccurrenceCovariance, referenceUV_torusOccurrenceCovariance,
      Matrix.of_apply, hband, referenceUV_spatialBand, Finset.range_zero, Finset.sum_empty]
  have hordered :
      nativeUVC3TopOrderedCoefficient (r := r) (f := f) (m := q) L hL v t M M =
      fun χ α j => referenceUV_torusOrderedCoefficient (r := r) L hL v χ α M M 0 j := by
    funext χ α j
    unfold nativeUVC3TopOrderedCoefficient referenceUV_torusOrderedCoefficient referenceUV_anchoredCoefficient
    refine congrArg (fun μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ =>
      (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) • μ) ?_
    apply Finset.sum_congr rfl
    intro s _
    let a := referenceUV_bareSelectedCoefficient L v χ s j
    have hD : (fun x => (monomialBasis a.probeSize).coord a.monomial
        (gaussianCovarianceJointCumulant
          (nativeUVC3TopOccurrenceCovariance L hL t M M a.blackChirality a.whiteChirality
            (a.blackPosition x) (a.whitePosition x))
          (a.occurrences.insertion (gaussianPhysicalSourceVectors id id (a.retainedProbes x))))) =
        a.logDensity L hL M M 0 := by
      funext x
      rw [ReferenceUVSelectedCoefficient.logDensity_eq_coord, hcov]
    change ((a.measure.withDensity _ (ContinuousLinearMap.mul ℝ ℂ)).map _) =
      a.anchoredLog L hL M M 0 j
    rw [hD, ReferenceUVSelectedCoefficient.anchoredLog]
  unfold nativeUVC3TopCoefficient referenceUV_torusCoefficient
  exact congrArg (fun K => referenceUV_symmetrizeCoefficient K χ α j) hordered

/-- The incoming source and quartic budgets at the empty top band are
the bare budgets, with no dependence on the cutoff value. -/
theorem nativeUVC3TopBareStart_budgets :
    ∃ Cs Cq : ℝ≥0, ∀ (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
      (κ : ℝ) (hκ : 0 ≤ κ) (M : ℕ),
      let v := nativeUVTorusPotential L width hL hw
      Continuous v → (∀ z, v (-z) = v z) →
      (∀ j : Fin 2 ⊕ Fin 1,
        nativeUVFamilyMass (referenceUV_torusSteinerWeight L κ)
          (fun χ α => nativeUVC3TopCoefficient L width hL hw ⟨1, by norm_num⟩ M M 0 χ α j) ≤ Cs) ∧
      (∀ j : Fin 4 ⊕ Fin 0,
        nativeUVFamilyMass (referenceUV_torusSteinerWeight L κ)
          (fun χ α => nativeUVC3TopCoefficient L width hL hw ⟨1, by norm_num⟩ M M 1 χ α j) ≤
        (Cq : ℝ≥0∞) * ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d *
          ‖v (referenceUV_toSquareTorus L (-d))‖ₑ ∂(volume.restrict (Metric.closedBall 0 (L/2)))) := by
  obtain ⟨Cs, hs⟩ := referenceUV_torusCoefficient_bareSource_summedNorm_uniform
  obtain ⟨Cq, hq⟩ := referenceUV_torusCoefficient_bareQuartic_summedNorm_le
  refine ⟨Cs, Cq, ?_⟩
  intro L width _ hL hw κ hκ M v hv hev
  constructor
  · intro j
    unfold nativeUVFamilyMass
    simp_rw [nativeUVC3TopCoefficient_unit_emptyBand]
    exact hs L hL κ v M M 0 j
  · intro j
    unfold nativeUVFamilyMass
    simp_rw [nativeUVC3TopCoefficient_unit_emptyBand]
    rw [Fintype.sum_eq_single (Fin.elim0 : Fin 0 → Bool) (fun χ hχ => (hχ (Subsingleton.elim _ _)).elim)]
    exact hq L hL κ hκ M M 0 (by simp) v hv hev j

/-- The irrelevant norm vanishes before the partial top shell. -/
theorem nativeUVC3TopBareStart_irrelevantMass_eq_zero
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (M : ℕ) (κ A : ℝ) (γ ζ : ℝ≥0∞)
    (hv : Continuous (nativeUVTorusPotential L width hL hw)) :
    referenceUV_uvIrrelevantJointMass γ ζ
      (nativeUVC3TopSteinerInputMass L width hL hw ⟨1, by norm_num⟩ M M κ A) = 0 := by
  classical
  have H (r q f : ℕ) : (if referenceUV_uvIrrelevantPair q f then
      nativeUVC3TopSteinerInputMass L width hL hw ⟨1, by norm_num⟩ M M κ A r q f else 0) = 0 := by
    split_ifs with hi
    swap
    · rfl
    unfold nativeUVC3TopSteinerInputMass
    split_ifs with hf
    swap
    · rfl
    have hzero (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
        nativeUVC3TopCoefficient L width hL hw ⟨1, by norm_num⟩ M M r χ α j = 0 := by
      rw [nativeUVC3TopCoefficient_unit_emptyBand]
      exact referenceUV_torusCoefficient_emptyBand_zero_of_irrelevant hf.1 hi.2.1 hi.2.2
        L hL _ hv χ α M M j
    simp only [hzero, VectorMeasure.variation_zero, lintegral_zero_measure, Finset.sum_const_zero, mul_zero]
  unfold referenceUV_uvIrrelevantJointMass referenceUV_uvJointMass
  simp only [H, mul_zero, tsum_zero]

end TiltedIsing.Impl.Reference
