-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSignedMeanRows
public import TiltedIsing.Impl.Transfer.WitnessGridChartBalance
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteGrouping
import Mathlib.Tactic

/-! # The reflected alternating chart of the actual moving first-step logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical ComplexConjugate ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The relative chart made from the signed support coefficients has
finite norm, is colour balanced, and reads out to the dual of the actual
moving logarithm. The chart uses the same averaged rows as the regular
ultraviolet comparison (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletSignedReflection_chart
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β : ℝ} (hβ : β ∈ A.betaRange) {ξ : Ξ} (hξ : ξ ∈ A.parameterRange)
    (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1)
    (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d m : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (order : ℕ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    let Γ := torusFirstStepModePeriodLattice T
    let y' (i : Fin 3) := conj (y i)
    let grid' := grid.trans (lastModeUltravioletGridReflection Γ)
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y')⁻¹
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let b j := !(out j).2
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let W := S.ultravioletSiteLog β ξ hT cut r out order
    let φ := lastModeSpatialGridMap y rB rW out grid p
    let coeff (U : Finset (Fin (2 * d))) :=
      (∏ j ∈ U, if b j then 1 else -torusFirstStepModeGauge y) *
        ((r : ℂ)⁻¹ ^ U.card * (monomialBasis d).coord U W)
    let K := lastMode_ultravioletGroupedSiteRows b x coeff
    let rows := lastModeUltravioletRelativeRows Γ τ (lastModeUltravioletMeanRows Γ K)
    ∃ hfin : finiteVolumeJetRowNorm Γ rows κ ρ s < ⊤,
      let U := finiteVolumeJetChartEncode Γ κ ρ s hρ hs rows hfin
      WitnessGridChartBalanced U ∧
        finiteVolumeBBFGridChartPolynomial Γ p τ grid' κ ρ s U =
          ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ)
            (W - grassmannScalarPart d W • 1) := by
  intro Γ y' grid' τ rB rW b x W φ coeff K rows
  let A₀ := lastModeUltravioletMeanRows Γ K
  have hb (U : Finset (Fin (2 * d))) (hU : coeff U ≠ 0) :
      (U.filter (fun i => b i = true)).card = (U.filter (fun i => b i = false)).card := by
    have hn : (monomialBasis d).coord U W ≠ 0 := by
      intro h
      exact hU (by simp only [coeff, h, mul_zero])
    have hb := S.ultravioletLogCoefficient_colourBalanced β ξ hT cut r out order U hn
    simpa only [b, Bool.not_eq_true_eq_eq_false, Bool.not_eq_false_eq_eq_true] using hb.symm
  have hbalance (n : ℕ) (a : Fin (n + 2) → JetLeg)
      (hn : ¬ InfraredBalancedLabels (fun i => (a i).1)) (z : Fin (n + 2) → HexCoord ⧸ Γ) :
      A₀ n a z = 0 := by
    simp only [A₀, K, lastModeUltravioletMeanRows,
      ultravioletGroupedSiteRows_eq_zero_of_unbalanced b x coeff hb n a hn,
      Finset.sum_const_zero, mul_zero]
  have hzero (n : ℕ) (hn : 2 * d ≤ n) (a : Fin (n + 2) → JetLeg)
      (z : Fin (n + 2) → HexCoord ⧸ Γ) : A₀ n a z = 0 := by
    have hz (U : Finset (Fin (2 * d))) : U.card ≠ n + 2 := by
      have hU : U.card ≤ 2 * d := by simpa using U.card_le_univ
      omega
    simp only [A₀, K, lastModeUltravioletMeanRows, lastMode_ultravioletGroupedSiteRows,
      dite_eq_right (hz _), Finset.sum_const_zero, mul_zero]
  have hfin : finiteVolumeJetRowNorm Γ rows κ ρ s < ⊤ := by
    unfold finiteVolumeJetRowNorm
    rw [tsum_eq_sum (s := Finset.range (2 * d))]
    · apply ENNReal.sum_lt_top.mpr
      intro k _
      simp only [tsum_fintype]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (by simp [Nat.factorial_pos])
          (ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)))
    · intro k hk
      have hr (a : Fin (k + 2) → JetLeg) (z : Fin (k + 1) → HexCoord ⧸ Γ) :
          rows k a z = 0 := by
        dsimp only [rows, lastModeUltravioletRelativeRows]
        rw [show lastModeUltravioletMeanRows Γ K k a (Fin.cons 0 z) = 0 from
          hzero k (Nat.le_of_not_lt (fun h => hk (Finset.mem_range.mpr h))) a _]
        simp
      simp [hr]
  refine ⟨hfin, ?_, ?_⟩
  · apply (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs _).mpr
    intro n a hn z
    rw [finiteVolumeJetChartDecode_encode]
    dsimp only [rows, lastModeUltravioletRelativeRows]
    rw [show lastModeUltravioletMeanRows Γ K n a (Fin.cons 0 z) = 0 from hbalance n a hn _]
    simp
  have hθ (z : ℤ × ℤ) : ‖(torusFirstStepOrientationCharacter y')⁻¹ z‖ = 1 := by
    rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  rw [lastModeUltravioletRelativeRows_polynomial Γ p _ hθ grid' A₀ hbalance
    (lastModeUltravioletMeanRows_add Γ K) κ ρ s hρ hs hfin,
    ← S.ultravioletSignedReflection_meanRows hβ hξ h₀ h₁ h₂ hT cut r out grid p order]
  have hm : m = 2 * d := by
    have ho := Nat.card_congr out
    have hg := Fintype.card_congr grid
    have he := Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv
    change Nat.card (Fin (2 * d)) =
      Nat.card ((HexCoord ⧸ rgPeriodLattice T.basis) × Bool) at ho
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool] at ho
    simp only [FiniteVolumeBBFGrid, Fintype.card_fin, Fintype.card_prod, AddChar.card_eq] at hg
    change m = 2 * Fintype.card (HexCoord ⧸ Γ) at hg
    change Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) =
      Fintype.card (HexCoord ⧸ Γ) at he
    omega
  let ψ (a : JetLeg) (z : HexCoord ⧸ Γ) :=
    finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid') a.1 a.2 z
  let term (k : ℕ) := ∑ a : Fin (k + 2) → JetLeg, ∑ z : Fin (k + 2) → HexCoord ⧸ Γ,
    A₀ k a z • ExteriorAlgebra.ιMulti ℂ (k + 2) (fun i => ψ (a i) (z i))
  calc
    _ = ∑ k ∈ Finset.range (2 * m), term k := by
      apply Finset.sum_congr rfl
      intro k _
      unfold term
      rw [← (Equiv.arrowProdEquivProdArrow (Fin (k + 2)) (fun _ => Fin 4)
        (fun _ => JetMultiIndex)).symm.sum_comp, Fintype.sum_prod_type]
      rfl
    _ = ∑ k ∈ Finset.range (2 * d), term k := by
      symm
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro k _ hk
        have hz := hzero k (Nat.le_of_not_lt (fun h => hk (Finset.mem_range.mpr h)))
        simp only [term, hz, zero_smul, Finset.sum_const_zero]
    _ = _ := rfl

end TiltedIsing.Impl.Transfer
