-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingInitialLog
public import TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumRoots
public import TiltedIsing.Impl.Transfer.WitnessMovingInsertionTreeBound
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm

/-! # Input-cell roots for the actual moving ultraviolet vacuum -/

public section

namespace TiltedIsing.Impl.Transfer

open Classical RG Lozenge Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Root the constant of the actual moving first-step logarithm in the
input cells, using the same weights and factorial as its connected
series (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The Gaussian in every rooted term is the
matched moving fast covariance in the discarded-moment identity. -/
theorem LastModeMovingCoordinates.ultravioletVacuum_eq_rootedMovingTuples_of_tupleSummable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (c : ℝ)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) :
    let E : Finset (RGTorusEdgeOrbit T) := ∅
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T E)
    let G := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let X (p : TorusFirstTreesInput T E) := torusFirstTreesPhysicalSiteInput cut y
      (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) out
      (torusFirstTreesInputPattern p)
      (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y p *
        torusFirstTreesInputSourceFactor (fun _ => 0) p)
    let term (p : I) :=
      grassmannScalarPart d (gaussianCovarianceJointCumulant G (fun i => X (p.2 i))) /
        ((p.1 + 1).factorial : ℂ)
    let root (x : HexCoord ⧸ rgPeriodLattice T.basis) (p : I) :=
      if x ∈ witnessFirstStepVacuumCells p then term p / ((witnessFirstStepVacuumCells p).card : ℂ) else 0
    let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional G)
      (witnessSpatialInteraction D β ξ hT cut y c out)
    (∀ A, Summable (fun r => ‖(monomialBasis d).coord A
      (firstSourceOrdinaryLogCoefficient moment r)‖)) →
    WitnessMovingOrdinaryTupleSummable D β ξ hT S.family S.member cut y c out →
    (∀ x, Summable (fun p => ‖root x p‖)) ∧
      grassmannScalarPart d (∑' r, firstSourceOrdinaryLogCoefficient moment r) =
        ∑ x, ∑' p, root x p := by
  intro E I G X term root moment hs htuple
  let e : RGTorusPattern T ≃ TorusFirstTreesInput T E :=
    { toFun := Sum.inl
      invFun := torusFirstTreesInputPattern
      left_inv := fun _ => rfl
      right_inv := by
        intro p
        cases p with
        | inl P => rfl
        | inr edge => exact (Finset.notMem_empty edge.val edge.property).elim }
  let eqv : FirstTreeInputTupleIndex (RGTorusPattern T) ≃ I :=
    Equiv.sigmaCongrRight (fun _ => Equiv.piCongrRight (fun _ => e))
  have hterm : Summable (fun p => ‖term p‖) := by
    apply eqv.summable_iff.mp
    have hX (P : RGTorusPattern T) : X (.inl P) =
        witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y P • witnessPatternInput cut y c out P := by
      unfold X
      rw [torusFirstTreesPhysicalSiteInput_eq_smul]
      simp only [torusFirstTreesInputPattern, torusFirstTreesInputBaseScalar,
        torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier, Complex.exp_zero,
        Finset.prod_const_one, mul_one, witnessOrdinaryCoef, witnessPatternInput]
    have harg (p : FirstTreeInputTupleIndex (RGTorusPattern T)) :
        (fun v => X ((eqv p).2 v)) = fun v =>
          witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y (p.2 v) •
            witnessPatternInput cut y c out (p.2 v) := by
      funext v
      exact hX (p.2 v)
    apply (htuple ∅).congr
    intro p
    change _ = ‖grassmannScalarPart d
      (gaussianCovarianceJointCumulant G (fun v => X ((eqv p).2 v))) /
        ((p.1 + 1).factorial : ℂ)‖
    rw [harg p]
    rfl
  let L := firstSourceOrdinaryLogCoefficient moment
  have horder (r : ℕ) : grassmannScalarPart d (L (r + 1)) =
      ∑ p : Fin (r + 1) → TorusFirstTreesInput T E, term ⟨r, p⟩ := by
    have h := congrArg (grassmannScalarPart d)
      (firstSourceGaussianTupleCumulant_log_coefficient (m := r + 1) G X).symm
    change grassmannScalarPart d (L (r + 1)) = _ at h
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun p _ => by
      simp only [term, map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hL := (firstSourceExternal_norm_summable_of_coordinates L hs).of_norm
  let f := (grassmannScalarPart d).toContinuousLinearMap
  have hsc : HasSum (fun r => grassmannScalarPart d (L r))
      (grassmannScalarPart d (∑' r, L r)) := hL.hasSum.map f f.continuous
  have heq : grassmannScalarPart d (∑' r, L r) = ∑' p, term p := by
    have hz : L 0 = 0 := by simp [L, firstSourceOrdinaryLogCoefficient]
    have hprefix := hsc.summable.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, hz,
      map_zero, zero_add, hsc.tsum_eq] at hprefix
    rw [← hprefix, hterm.of_norm.tsum_sigma]
    simpa only [tsum_fintype] using tsum_congr horder
  have hpos (p : I) : 0 < (witnessFirstStepVacuumCells p).card := by
    apply Finset.card_pos.mpr
    have hp : (torusFirstTreesInputSupport (p.2 0)).Nonempty := by
      generalize p.2 0 = u
      cases u with
      | inl P =>
        obtain ⟨e, he⟩ := P.property.1
        exact ⟨e.1.val, Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_insert_self _ _⟩⟩
      | inr e => exact (Finset.notMem_empty e.val e.property).elim
    obtain ⟨x, hx⟩ := hp
    exact ⟨x.1, Finset.mem_image.mpr
      ⟨x, Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hx⟩, rfl⟩⟩
  have hroot (x : HexCoord ⧸ rgPeriodLattice T.basis) : Summable (fun p => ‖root x p‖) := by
    apply hterm.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    unfold root
    split_ifs
    · rw [norm_div, Complex.norm_natCast]
      exact div_le_self (norm_nonneg _) (by exact_mod_cast hpos p)
    · simpa only [norm_zero] using norm_nonneg (term p)
  refine ⟨hroot, ?_⟩
  rw [heq, ← Summable.tsum_finsetSum (fun x _ => (hroot x).of_norm)]
  apply tsum_congr
  intro p
  let B := witnessFirstStepVacuumCells p
  change term p = ∑ x, if x ∈ B then term p / (B.card : ℂ) else 0
  rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ B) = B by ext x; simp]
  have hb : (B.card : ℂ) ≠ 0 := by exact_mod_cast (hpos p).ne'
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [mul_comm]
  exact (div_mul_cancel₀ _ hb).symm

end TiltedIsing.Impl.Transfer
