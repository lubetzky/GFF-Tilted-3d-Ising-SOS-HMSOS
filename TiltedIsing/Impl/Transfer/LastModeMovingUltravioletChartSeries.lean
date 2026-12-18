-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSupportSum
public import TiltedIsing.Impl.Transfer.WitnessGridChartBalance
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSumReadout
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedOrders
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFClassReadout
import Mathlib.Tactic

/-! # Summing the physical moving ultraviolet chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical ENNReal FirstSourceGaussianBanach InnerProductSpace

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_ultravioletGridReadout_tsum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    {m : ℕ} (grid : Fin m ≃ FiniteVolumeBBFGrid Γ)
    (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) (term : ℕ → FiniteVolumeJetChart Γ) (ht : Summable (fun r => ‖term r‖)) :
    finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s (∑' r, term r) =
      ∑' r, finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s (term r) := by
  let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
  let α : Fin 4 × AddChar ((ℤ × ℤ) ⧸ Γ) ℂ → Fin 4 := Prod.fst
  let q (v : Fin 4 × AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :=
    finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor v.1, v.2)
  let ψ (v : Fin 4 × AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) := finiteVolumeBBFGridField Γ grid v.1 v.2
  let w (k : ℕ) : ℂ := (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ) / ((k + 2).factorial : ℂ)
  let C (U : Finset (Fin (2 * m))) :=
    finiteVolumeJetChartCoefficientCLM Γ κ ρ s p α q ψ w LinearMap.id U
  have hC (U : Finset (Fin (2 * m))) (V : FiniteVolumeJetChart Γ) :
      C U V = (monomialBasis m).coord U (read V) := by
    change finiteVolumeJetChartCoefficientCLM Γ κ ρ s p α q ψ w LinearMap.id U V = _
    rw [finiteVolumeJetChartCoefficientCLM_apply, ExteriorAlgebra.map_id, AlgHom.id_apply]
    rfl
  have hread : Summable (fun r => read (term r)) := by
    refine (firstSourceExternal_norm_summable_of_coordinates _ ?_).of_norm
    intro U
    apply (ht.mul_left ‖C U‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro r
    rw [← hC U (term r)]
    exact (C U).le_opNorm (term r)
  apply (monomialBasis m).repr.injective
  ext U
  simp only [← Module.Basis.coord_apply]
  let coord : Algebra m →L[ℂ] ℂ := ⟨(monomialBasis m).coord U,
    LinearMap.continuous_of_finiteDimensional _⟩
  change (monomialBasis m).coord U (read (∑' r, term r)) = coord (∑' r, read (term r))
  rw [← hC, (C U).map_tsum ht.of_norm, coord.map_tsum hread]
  exact tsum_congr fun r => hC U (term r)

set_option backward.isDefEq.respectTransparency false in
/-- The original ultraviolet Taylor series has absolutely summable
positive-degree charts whenever the physical thin and fat node budgets
are subcritical. The norm estimate keeps the explicit node budget and
the single volume division. Each chart reads the actual moving
coefficient after removal of its scalar part (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletCharts_summable_of_rootedBudgets
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (c : ℝ) (hc : 0 < c)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hβ : β ∈ D.betaRange) (hξ : ξ ∈ D.parameterRange)
    (split : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (fatChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hdet : ∀ P, split.torusFatPart T hT P ≠ 0 →
      ((fatChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (hw : (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights)
    (p : Fin 2 → ℝ × ℝ) (κ ρ s ε : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hε : 0 ≤ ε)
    (hscale : 2 * ρ * Real.sqrt s ≤ c)
    {m : ℕ} (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (u G δ : ℝ) (hu : 0 < u) (hG : 0 ≤ G) (hδ : 0 ≤ δ) :
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let flavorTwist := finiteVolumeBBFFlavorTwist p τ
    let rB := c / Real.sqrt cut.cutoff.d.1
    let rW := c * Real.sqrt cut.cutoff.d.1
    let a := 2 * κ * Real.sqrt s
    let thinCoef P := torusFirstTreesPatchInputSign P *
      rgTorusLabelledThinCoefficient D β hβ ξ hξ hT split cut.cutoff.weights y P
    let fatCoef P := torusFirstTreesPatchInputSign P *
      rgTorusLabelledFatCoefficient D β hβ ξ hξ hT split cut.cutoff.weights y P
    let H := WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) × Lp ℂ 2 (witnessMovingGridMeasure T y))
    ∀ (W : HexCoord → H) (B : CorrectGramBlackForm → H),
      (∀ form u, witnessMovingCorrectedCovariance T y cut.cutoff.weights
        (sourceFastSetup S.family S.member) form u = ⟪W u, B form⟫_ℂ) →
    let activity (P : RGTorusPattern T) :=
      witnessMovingChartPlace cut y a ε c (fun u => ‖W u‖) (fun f => ‖B f‖)
          (TorusFirstTreesInputChart.ordinary P) (thinCoef P) +
        witnessMovingChartPlace cut y a ε c (fun u => ‖W u‖) (fun f => ‖B f‖)
          (fatChart P) (fatCoef P)
    let edge i j := 2 * torusFirstTreesStencilEdge Γ (2 * a)
      (witnessMovingFastQuotient S.family S.member y ∘ torusFirstStepModeQuotientEquiv T) i j
    (∀ x, (∑' z, edge x z) ≤ ENNReal.ofReal G) →
    (∀ x, (∑' P, if x ∈ rgTorusPatternSupport P then
      activity P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P)
      else 0) ≤ ENNReal.ofReal δ) →
    8 * G * δ ≤ u →
    ∃ terms : ℕ → FiniteVolumeJetChart Γm,
      (∀ r,
        let log := S.ultravioletSiteLog β ξ hT cut c out (r + 1)
        finiteVolumeBBFGridChartPolynomial Γm p flavorTwist grid κ ρ s (terms r) =
          ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p)
            (log - grassmannScalarPart d log • 1)) ∧
      Summable (fun r => ‖terms r‖) ∧ WitnessGridChartBalanced (∑' r, terms r) ∧
      (finiteVolumeBBFGridChartPolynomial Γm p flavorTwist grid κ ρ s (∑' r, terms r) =
        ∑' r, ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p)
          (S.ultravioletSiteLog β ξ hT cut c out (r + 1) -
            grassmannScalarPart d (S.ultravioletSiteLog β ξ hT cut c out (r + 1)) • 1)) ∧
      ‖∑' r, terms r‖ ≤ 4 * δ / s ^ 2 ∧
      (let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
        let volume : ℂ := Fintype.card (HexCoord ⧸ Γm)
        let fourier := lastModeFourierNormalization T
        let b j := (out j).2
        let x j := -torusFirstStepModeQuotientEquiv T (out j).1
        let scale j := if b j then volume * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
          else volume⁻¹ * (fourier⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
        let raw r U := (monomialBasis d).coord U (S.ultravioletSiteLog β ξ hT cut c out (r + 1))
        let coeff U := (∑' r, raw r U) *
          ∏ i, scale (U.orderEmbOfFin rfl i)
        (∀ U, Summable (fun r => raw r U)) →
        finiteVolumeJetChartDecode Γm κ ρ s (∑' r, terms r) =
          lastModeUltravioletRelativeRows Γm flavorTwist
            (lastModeUltravioletMeanRows Γm (lastMode_ultravioletGroupedSiteRows b x coeff))) := by
  intro Γ Γm τ flavorTwist rB rW a thinCoef fatCoef H W B hrep activity edge hrow hbudget hsmall
  choose finite hpoly using fun r : ℕ =>
    (S.ultravioletGridLogCoefficient_eq_meanRows hβ hξ hT cut c out grid p (r + 1)).2.2 κ ρ s hρ hs
  let volume : ℂ := Fintype.card (HexCoord ⧸ Γm)
  let nsite : ℂ := Fintype.card (HexCoord ⧸ Γ)
  let fourier := lastModeFourierNormalization T
  let b j := (out j).2
  let x j := -torusFirstStepModeQuotientEquiv T (out j).1
  let scale j := if b j then volume * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
    else volume⁻¹ * (fourier⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
  let coeff r U := (monomialBasis d).coord U (S.ultravioletSiteLog β ξ hT cut c out (r + 1)) *
    ∏ i, scale (U.orderEmbOfFin rfl i)
  let rows r := lastModeUltravioletRelativeRows Γm flavorTwist
    (lastModeUltravioletMeanRows Γm (lastMode_ultravioletGroupedSiteRows b x (coeff r)))
  let term r := finiteVolumeJetChartEncode Γm κ ρ s hρ hs (rows r) (finite r)
  have hterm (r : ℕ) :
      ENNReal.ofReal ‖term r‖ = finiteVolumeJetRowNorm Γm (rows r) κ ρ s := by
    rw [← finiteVolumeJetChartDecode_norm Γm κ ρ s hρ hs (term r)]
    rw [show term r = finiteVolumeJetChartEncode Γm κ ρ s hρ hs (rows r) (finite r) from rfl,
      finiteVolumeJetChartDecode_encode]
  have hsum : (∑' r, ENNReal.ofReal ‖term r‖) ≤ ENNReal.ofReal (4 * δ / s ^ 2) := by
    refine (ENNReal.tsum_le_tsum fun r => ?_).trans
      (lastMode_ultraviolet_rootedOrders_le activity edge u G δ s hu hG hδ hs hrow hbudget hsmall)
    rw [hterm]
    exact S.ultravioletChartMass_le_splitSupportSum_of_bareSymbol β ξ hT cut c hc out r
      hβ hξ split fatChart hdet hy0 hy1 hy2 hw p κ ρ s ε hκ hρ hs hε hscale W B hrep
  have hfin : (∑' r, ENNReal.ofReal ‖term r‖) ≠ ⊤ :=
    (hsum.trans_lt ENNReal.ofReal_lt_top).ne
  have hn := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hfin)
  have habs : Summable (fun r => ‖term r‖) := by
    simpa only [Function.comp_apply, ENNReal.coe_toNNReal_eq_toReal,
      ENNReal.toReal_ofReal (norm_nonneg _)] using hn
  have hbalance (r : ℕ) : WitnessGridChartBalanced (term r) := by
    apply (witnessGridChartBalanced_iff_decode Γm κ ρ s hρ hs (term r)).mpr
    change ∀ n α, ¬ InfraredBalancedLabels (fun i => (α i).1) → ∀ x₀,
      finiteVolumeJetChartDecode Γm κ ρ s
        (finiteVolumeJetChartEncode Γm κ ρ s hρ hs (rows r) (finite r)) n α x₀ = 0
    rw [finiteVolumeJetChartDecode_encode]
    intro n α hα x₀
    have hz := (S.ultravioletGridLogCoefficient_eq_meanRows hβ hξ hT cut c out grid p
      (r + 1)).2.1 n α hα (Fin.cons 0 x₀)
    change (lastModeUltravioletMeanRows Γm (lastMode_ultravioletGroupedSiteRows b x (coeff r)))
      n α (Fin.cons 0 x₀) = 0 at hz
    simp only [rows, lastModeUltravioletRelativeRows, hz, mul_zero, zero_div]
  have hsumBalance : WitnessGridChartBalanced (∑' r, term r) := by
    intro n α hα x₀
    let ev := lp.evalCLM ℂ (fun _ : FiniteVolumeJetIndex Γm => ℂ) 1 ⟨n, α, x₀⟩
    change ev (∑' r, term r) = 0
    rw [ev.map_tsum habs.of_norm]
    simp only [show ∀ r, ev (term r) = 0 from fun r => hbalance r n α hα x₀, tsum_zero]
  refine ⟨term, hpoly, habs, hsumBalance, ?_, (norm_tsum_le_tsum_norm habs).trans ?_, ?_⟩
  · exact (lastMode_ultravioletGridReadout_tsum Γm grid p flavorTwist κ ρ s term habs).trans
      (tsum_congr fun r => hpoly r)
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) habs] at hsum
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum
  · intro _ _ _ _ _ _ raw _ hraw
    have hcoeff (U : Finset (Fin (2 * d))) : Summable (fun r => coeff r U) :=
      (hraw U).mul_right _
    have hdecode r := finiteVolumeJetChartDecode_encode Γm κ ρ s hρ hs (rows r) (finite r)
    have hsum := lastMode_ultravioletChartDecode_tsum_of_supportCoefficients Γm flavorTwist
      κ ρ s b x coeff term hcoeff habs.of_norm hdecode
    simpa only [coeff, tsum_mul_right] using hsum

end TiltedIsing.Impl.Transfer
