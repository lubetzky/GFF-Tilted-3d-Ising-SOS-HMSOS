-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartNorm
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSignedChart
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartSeries
import Mathlib.Tactic

/-! # Readout of the summed reflected ultraviolet chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical ComplexConjugate FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The summed reflected chart in the finite-size comparison reads out to
the signed dual of the actual connected ultraviolet polynomial with its
scalar removed. Absolute convergence of the spatial coefficients
suffices because every term uses the same finite exterior support
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletSignedReflection_chart_tsum
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β : ℝ} (hβ : β ∈ A.betaRange) {ξ : Ξ} (hξ : ξ ∈ A.parameterRange)
    (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1)
    (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d m : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    let Γ := torusFirstStepModePeriodLattice T
    let y' (i : Fin 3) := conj (y i)
    let grid' := grid.trans (lastModeUltravioletGridReflection Γ)
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y')⁻¹
    let b j := !(out j).2
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let log := S.ultravioletSiteLog β ξ hT cut r out
    (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log j)‖)) →
    let W := ∑' j, log j
    let coeff (U : Finset (Fin (2 * d))) :=
      (∏ j ∈ U, if b j then 1 else -torusFirstStepModeGauge y) *
        ((r : ℂ)⁻¹ ^ U.card * (monomialBasis d).coord U W)
    let rows := lastModeUltravioletRelativeRows Γ τ
      (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b x coeff))
    let chart := finiteVolumeJetChartEncode Γ κ ρ s hρ hs rows
      (lastMode_ultravioletRelativeRows_finite Γ τ κ ρ s b x coeff)
    let φ := lastModeSpatialGridMap y (r / Real.sqrt cut.cutoff.d.1)
      (r * Real.sqrt cut.cutoff.d.1) out grid p
    WitnessGridChartBalanced chart ∧
      finiteVolumeBBFGridChartPolynomial Γ p τ grid' κ ρ s chart =
        ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ)
          (W - grassmannScalarPart d W • 1) := by
  intro Γ y' grid' τ b x log hlog W coeff rows chart φ
  let c (v : Algebra d) (U : Finset (Fin (2 * d))) :=
    (∏ j ∈ U, if b j then 1 else -torusFirstStepModeGauge y) *
      ((r : ℂ)⁻¹ ^ U.card * (monomialBasis d).coord U v)
  let K (v : Algebra d) := lastMode_ultravioletGroupedSiteRows b x (c v)
  let R (v : Algebra d) := lastModeUltravioletRelativeRows Γ τ
    (lastModeUltravioletMeanRows Γ (K v))
  let C (v : Algebra d) := finiteVolumeJetChartEncode Γ κ ρ s hρ hs (R v)
    (lastMode_ultravioletRelativeRows_finite Γ τ κ ρ s b x (c v))
  have hadd (u v : Algebra d) (n : ℕ) (a : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → HexCoord ⧸ Γ) :
      K (u + v) n a z = K u n a z + K v n a z := by
    unfold K lastMode_ultravioletGroupedSiteRows
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro U _
    split_ifs with h
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> simp [c, mul_add]
    · exact (zero_add 0).symm
  have hmul (t : ℂ) (v : Algebra d) (n : ℕ) (a : Fin (n + 2) → JetLeg)
      (z : Fin (n + 2) → HexCoord ⧸ Γ) : K (t • v) n a z = t * K v n a z := by
    unfold K lastMode_ultravioletGroupedSiteRows
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    split_ifs with h
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> simp [c, mul_left_comm]
    · exact (mul_zero t).symm
  let linear : Algebra d →ₗ[ℂ] FiniteVolumeJetChart Γ :=
    { toFun := C
      map_add' := by
        intro u v
        apply lp.ext
        funext i
        obtain ⟨n, a, z⟩ := i
        change _ * R (u + v) n a z = _ * R u n a z + _ * R v n a z
        simp only [R, lastModeUltravioletRelativeRows, lastModeUltravioletMeanRows, hadd,
          Finset.sum_add_distrib, mul_add, add_div]
      map_smul' := by
        intro t v
        apply lp.ext
        funext i
        obtain ⟨n, a, z⟩ := i
        change _ * R (t • v) n a z = t * (_ * R v n a z)
        simp only [R, lastModeUltravioletRelativeRows, lastModeUltravioletMeanRows, hmul,
          ← Finset.mul_sum, div_eq_mul_inv]
        ring }
  let L := linear.toContinuousLinearMap
  let term j := L (log j)
  have hsum := firstSourceExternal_norm_summable_of_coordinates log hlog
  have ht : Summable (fun j => ‖term j‖) :=
    (hsum.mul_left ‖L‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => L.le_opNorm (log j))
  have hchart : chart = ∑' j, term j := L.map_tsum hsum.of_norm
  let dual := ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ)
  let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid' κ ρ s
  have hterm (j : ℕ) : WitnessGridChartBalanced (term j) ∧
      read (term j) = dual (log j - grassmannScalarPart d (log j) • 1) := by
    obtain ⟨_, h⟩ := S.ultravioletSignedReflection_chart hβ hξ h₀ h₁ h₂ hT cut r out grid p
      j κ ρ s hρ hs
    exact h
  refine ⟨?_, ?_⟩
  · rw [hchart]
    intro n a ha z
    let ev := lp.evalCLM ℂ (fun _ : FiniteVolumeJetIndex Γ => ℂ) 1 ⟨n, a, z⟩
    change ev (∑' j, term j) = 0
    rw [ev.map_tsum ht.of_norm]
    simp only [show ∀ j, ev (term j) = 0 from fun j => (hterm j).1 n a ha z, tsum_zero]
  · change read chart = dual (W - grassmannScalarPart d W • 1)
    have hread : read (∑' j, term j) = ∑' j, read (term j) :=
      lastMode_ultravioletGridReadout_tsum Γ grid' p τ κ ρ s term ht
    rw [hchart, hread]
    let positive : Algebra d →L[ℂ] Algebra m :=
      (dual.toLinearMap.comp
        (LinearMap.id - (grassmannScalarPart d).smulRight (1 : Algebra d))).toContinuousLinearMap
    change (∑' j, read (term j)) = positive W
    rw [show positive W = ∑' j, positive (log j) from positive.map_tsum hsum.of_norm]
    exact tsum_congr fun j => (hterm j).2

end TiltedIsing.Impl.Transfer
