-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteConnected
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingVacuum
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFatTransport
import TiltedIsing.Impl.RG.GaussianPartialProjection
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import Mathlib.Tactic

/-! # The normalized site vacuum coefficients in the moving tree series -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer
open scoped ENNReal

private theorem UVVacuumSiteOrder_eq_tuple
    {n : ℕ} {I : Type*} [Fintype I] (C : Matrix (Fin n) (Fin n) ℂ)
    (Y : I → Algebra n) (m : ℕ) :
    let L := referenceUV_externalSubstitution (0 : GeneratorSpace n →ₗ[ℂ] GeneratorSpace 0)
    firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) (∑ i, Y i)) m =
      ∑ p : Fin m → I, ((m.factorial : ℂ)⁻¹) *
        grassmannScalarPart 0 (gaussianCovarianceJointCumulant C (fun v => L (Y (p v)))) := by
  intro L
  let a : Algebra 0 →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  have ha (x : Algebra 0) : a x = grassmannScalarPart 0 x := by
    rw [grassmannScalarPart_eq_augmentation]
    rfl
  have h := congrArg a (firstSourceGaussianTupleCumulant_log_coefficient (m := m) C
    (fun i => L (Y i)))
  rw [firstSourceOrdinaryLogCoefficient_map, firstSourceExternalMomentSeries_map] at h
  rw [show (∑ i, L (Y i)) = L (∑ i, Y i) from (map_sum L Y _).symm] at h
  have hser : PowerSeries.mk (fun n' => ((n'.factorial : ℂ)⁻¹) •
      a (externalCovarianceFunctional C (L (∑ i, Y i) ^ n'))) =
      firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) (∑ i, Y i) := by
    ext n'
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, ← map_pow]
    congr 1
    rw [show externalCovarianceFunctional C (L ((∑ i, Y i) ^ n')) =
        gaussianCovarianceFunctional C ((∑ i, Y i) ^ n') • (1 : Algebra 0) from
      externalCovarianceFunctional_substitution_zero C _]
    simp [Algebra.smul_def, a]
  rw [hser] at h
  simpa only [map_sum, map_smul, smul_eq_mul, ha] using h.symm

/-- The probe-free signed vacuum series uses exactly the labelled
moving tuple, including repeated source factors and the original
connected factorial. The choice of slow multiplier and spatial chart
drops out of the empty outgoing word. -/
theorem physicalTorusUVBareSiteOrder_eq_movingTupleSum
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (J : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ)
    (fast slow : ℝ × ℝ → ℂ) (rB rW : ℝ) (m : ℕ) :
    let X := physicalTorusUVBareSiteInsertion D β ξ hT cut y J A
    let C := torusFirstTreesMovingSiteCovariance T y fast
    let base (p : TorusFirstTreesInput T J) := torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
      torusFirstTreesMovingInputActivity D β ξ hT p
    firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) X) m =
      ∑ p : Fin m → TorusFirstTreesInput T J,
        torusFirstTreesMovingSiteTupleCoefficient cut.cutoff.weights y fast slow rB rW
          (d := 0) Fin.elim0 p base A ∅ / (m.factorial : ℂ) := by
  intro X C base
  let I := TorusFirstTreesInput T J
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let Y (p : I) : Algebra n :=
    let P := torusFirstTreesInputPattern p
    let coef := torusFirstTreesPatchInputSign P *
      (torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y p *
        torusFirstTreesInputSourceFactor A p)
    coef • ((torusFirstTreesPatternWord P).map fun q =>
      ExteriorAlgebra.ι ℂ (if q.2 = 0 then whiteVector q.1 else blackVector q.1)).prod
  let L := referenceUV_externalSubstitution (0 : GeneratorSpace n →ₗ[ℂ] GeneratorSpace 0)
  have hL (p : I) : L (Y p) =
      torusFirstTreesMovingSiteInput cut.cutoff.weights y slow rB rW (d := 0) Fin.elim0
        (torusFirstTreesInputPattern p) (base p * torusFirstTreesInputSourceFactor A p) := by
    have hb := torusFirstTreesInputBaseScalar_eq_movingInputActivity D β ξ hT cut.cutoff.weights y p
    unfold Y
    rw [torusFirstTrees_movingSiteInput_eq_weightedWord, map_smul, map_list_prod]
    simp only [List.map_map, Function.comp_def, hb, base]
    congr 1
    · have hEdges : torusFirstTreesInputSourceEdges p = (torusFirstTreesInputPattern p).val := by
        cases p <;> rfl
      rw [Finset.prod_map_toList, hEdges]
      ac_rfl
    · apply congrArg List.prod
      apply List.map_congr_left
      intro q _
      rw [show L = ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace 0)) from by
        simp [L, referenceUV_externalSubstitution], ExteriorAlgebra.map_apply_ι]
      apply congrArg (ExteriorAlgebra.ι ℂ)
      apply Prod.ext
      · unfold torusFirstTreesMovingSiteVector
        by_cases hq : q.2 = 0 <;> simp only [LinearMap.inl_apply, hq, ite_true,
          ite_false, decide_true, decide_false, Bool.false_eq_true]
      · funext i
        exact Fin.elim0 i
  change firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
    (gaussianCovarianceFunctional C) (∑ i, Y i)) m = _
  rw [UVVacuumSiteOrder_eq_tuple]
  apply Finset.sum_congr rfl
  intro p _
  change ((m.factorial : ℂ)⁻¹) * grassmannScalarPart 0
    (gaussianCovarianceJointCumulant C (fun v => L (Y (p v)))) = _
  simp only [hL, torusFirstTreesMovingSiteTupleCoefficient, div_eq_mul_inv, grassmannScalarPart]
  exact mul_comm _ _

/-- A finite rooted-window majorant of the actual tuple rows controls
the norm sum of the vacuum log coefficients at the same source value. -/
theorem physicalTorusUVBareSiteOrder_summable_of_windowMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (J : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ)
    (fast slow : ℝ × ℝ → ℂ) (rB rW : ℝ)
    (activity : TorusFirstTreesInput T J → ℝ≥0∞)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) → QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (B : ℝ≥0∞) (hB : B ≠ ⊤) :
    let c := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      (gaussianCovarianceFunctional (torusFirstTreesMovingSiteCovariance T y fast))
      (physicalTorusUVBareSiteInsertion D β ξ hT cut y J A))
    let base (p : TorusFirstTreesInput T J) := torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
      torusFirstTreesMovingInputActivity D β ξ hT p
    (∀ (r : ℕ) (p : Fin (r+1) → TorusFirstTreesInput T J),
      ENNReal.ofReal ‖torusFirstTreesMovingSiteTupleCoefficient cut.cutoff.weights y fast slow rB rW
        (d := 0) Fin.elim0 p base A ∅‖ ≤
        firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p) →
    firstTreeWindowPatternSeries torusFirstTreesInputSupport activity k ≤ B →
    Summable (fun m => ‖c m‖) ∧ (∑' m, ‖c m‖) ≤ B.toReal := by
  intro c base htuple hwindow
  let f (p : FirstTreeInputTupleIndex (TorusFirstTreesInput T J)) :=
    torusFirstTreesMovingSiteTupleCoefficient cut.cutoff.weights y fast slow rB rW
      (d := 0) Fin.elim0 p.2 base A ∅
  have hsum :=
    (torusFirstTrees_absoluteConstantSeries_le_of_tupleBound torusFirstTreesInputSupport activity k f htuple).trans hwindow
  have hc (r : ℕ) : ENNReal.ofReal ‖c (r+1)‖ ≤
      ∑' p : Fin (r+1) → TorusFirstTreesInput T J,
        ENNReal.ofReal ‖f ⟨r, p⟩ / ((r+1).factorial : ℂ)‖ := by
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [show c (r+1) = _ from physicalTorusUVBareSiteOrder_eq_movingTupleSum D β ξ hT cut y J A fast slow rB rW (r+1)]
    exact norm_sum_le _ _
  have hzero : c 0 = 0 := by
    unfold c firstSourceOrdinaryLogCoefficient
    simp
  have hb : (∑' m, ENNReal.ofReal ‖c m‖) ≤ B := by
    rw [tsum_eq_zero_add' ENNReal.summable, hzero]
    simp only [norm_zero, ENNReal.ofReal_zero, zero_add]
    rw [ENNReal.tsum_sigma'] at hsum
    exact (ENNReal.tsum_le_tsum hc).trans hsum
  have hne := ne_top_of_le_ne_top hB hb
  have hs : Summable (fun m => ‖c m‖) := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hne
  refine ⟨hs, ?_⟩
  have hh := ENNReal.toReal_mono hB hb
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at hh
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hh

end TiltedIsing.Impl.RG.Packet3

