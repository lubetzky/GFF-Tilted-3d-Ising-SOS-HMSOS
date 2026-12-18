-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarCollision
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootComparison
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTorusReserve
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRoots
import TiltedIsing.Impl.Transfer.WitnessLastModeTorusVolume
import all TiltedIsing.Impl.Transfer.DeletedDeterminantComparison
import Mathlib.Tactic

/-! # The extensive ultraviolet scalar of the actual first integration -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical FirstSourceGaussianBanach

/-- A rootwise comparison at scale `N` yields a volume-independent
logarithmic error for the actual moving first integration. The bulk
density is its translated planar series at the origin (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletScalar_le_of_rootDifference
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    {T : RGTorusShape} (hT : T ∈ A.tori) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (cut : TorusFirstStepCutoff)
    (c : ℝ) {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (hcut : cut.cutoff.weights = D.weights) (member : ι)
    (a B : ℝ) (ha : 0 < a) (hB : 0 ≤ B) :
    let E : Finset (RGTorusEdgeOrbit T) := ∅
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T E)
    let q := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
    let G := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let input (p : TorusFirstTreesInput T E) := torusFirstTreesPhysicalSiteInput cut y
      (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) out
      (torusFirstTreesInputPattern p)
      (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        torusFirstTreesInputBaseScalar A β ξ hT D.weights y p * torusFirstTreesInputSourceFactor (fun _ => 0) p)
    let term (i : I) := grassmannScalarPart d (gaussianCovarianceJointCumulant G (fun j => input (i.2 j))) /
      ((i.1 + 1).factorial : ℂ) / ((witnessFirstStepVacuumCells i).card : ℂ)
    let vacuum (x : HexCoord) := ∑' i, lastMode_movingPlanarVacuumRootTerm Q L M D member x i
    let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional G)
      (witnessSpatialInteraction A β ξ hT cut y c out)
    (∀ U, Summable (fun r => ‖(monomialBasis d).coord U (firstSourceOrdinaryLogCoefficient moment r)‖)) →
    WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member cut y c out →
    (∀ x : HexCoord, ‖(∑' i : {i : I // q x ∈ witnessFirstStepVacuumCells i}, term i.val) - vacuum x‖ ≤
      B * Real.exp (-a * Real.sqrt (T.scale : ℝ))) →
    ‖grassmannScalarPart d (∑' r, firstSourceOrdinaryLogCoefficient moment r) -
        (rgTorusVolume T : ℂ) * vacuum 0‖ ≤ (12 * A.shapeConstant ^ 2 / a ^ 4) * B := by
  intro E I q G input term vacuum moment hlog htuple hroot
  let row (x : HexCoord ⧸ rgPeriodLattice T.basis) :=
    ∑' i : I, if x ∈ witnessFirstStepVacuumCells i then term i else 0
  have hread := (S.ultravioletVacuum_eq_rootedMovingTuples_of_tupleSummable β ξ hT cut c out hlog htuple).2
  have hread' : grassmannScalarPart d (∑' r, firstSourceOrdinaryLogCoefficient moment r) =
      ∑ x, row x := by simpa only [row, term, G, input, ← hcut] using hread
  have hrow (x : HexCoord ⧸ rgPeriodLattice T.basis) :
      ‖row x - vacuum 0‖ ≤ B * Real.exp (-a * Real.sqrt (T.scale : ℝ)) := by
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective x
    change q z = x at hz
    have hr := hroot z
    have hrow' : (∑' i : {i : I // q z ∈ witnessFirstStepVacuumCells i}, term i.val) = row x := by
      refine (tsum_subtype {i : I | q z ∈ witnessFirstStepVacuumCells i} term).trans ?_
      simp only [Set.indicator_apply, Set.mem_setOf_eq, hz, row]
    rw [hrow', show vacuum z = vacuum 0 from lastMode_movingPlanarVacuumDensity_eq_at_zero Q L M D member z] at hr
    exact hr
  have hbulk : (∑ _ : HexCoord ⧸ rgPeriodLattice T.basis, vacuum 0) =
      (rgTorusVolume T : ℂ) * vacuum 0 := by
    rw [Finset.sum_const, Finset.card_univ, witnessLastMode_card_siteQuotient, nsmul_eq_mul]
  rw [hread', ← hbulk, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun x _ => hrow x)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, witnessLastMode_card_siteQuotient, nsmul_eq_mul]
  let N : ℝ := T.scale
  have hN : 0 ≤ N := by positivity
  have hV := rgTorusVolume_le_of_shape T A.shapeConstant A.shapeConstant_pos (A.bounded_shape T hT)
  have hp := Real.pow_div_factorial_le_exp (a * Real.sqrt N) (show 0 ≤ a * Real.sqrt N by positivity) 4
  norm_num [mul_pow, show (Real.sqrt N) ^ 4 = N ^ 2 by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hN]] at hp
  have hN' : N ^ 2 ≤ (24 / a ^ 4) * Real.exp (a * Real.sqrt N) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos ha 4)).mpr
    have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).mp hp
    linarith only [h]
  calc
    _ ≤ (A.shapeConstant ^ 2 / 2 * N ^ 2) * (B * Real.exp (-a * Real.sqrt N)) :=
      mul_le_mul_of_nonneg_right hV (by positivity)
    _ ≤ (A.shapeConstant ^ 2 / 2 * ((24 / a ^ 4) * Real.exp (a * Real.sqrt N))) *
        (B * Real.exp (-a * Real.sqrt N)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN' (by positivity)) (by positivity)
    _ = _ := by
      rw [neg_mul a (Real.sqrt N), Real.exp_neg]
      field_simp [Real.exp_ne_zero, ha.ne']
      <;> ring

end TiltedIsing.Impl.Transfer
