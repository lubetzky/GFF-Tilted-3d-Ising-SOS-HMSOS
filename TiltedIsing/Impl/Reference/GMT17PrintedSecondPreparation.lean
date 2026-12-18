-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopGermReadouts
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondReadout
public import TiltedIsing.Impl.Reference.GMT17NativeChartNormalization
public import TiltedIsing.Impl.Reference.GMT17NativeChartTwoStartLine
public import TiltedIsing.Impl.Reference.GMT17NativeChartPacketFourier
import all TiltedIsing.Impl.Reference.GMT17NativeChartQuarticReinsertion
import TiltedIsing.Impl.Reference.GMT17NativeChartMeasuredKineticGain
import TiltedIsing.Impl.Reference.GMT17NativeChartFirstRatio
import Mathlib.Tactic

/-! # Local second-shell preparation at the first measured ratio -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Filter Topology
open scoped BigOperators

/-- One physical start of the ordered quartic endpoint (6.47), p. 53,
evaluated in the checkerboard charge coordinates. -/
noncomputable def printedQuarticStart (w : ℝ) (x : Position) (q : Fin 4 → Momentum) : ℂ :=
  (w : ℂ) * (Matrix.of fun γ α : Fin 4 => chartNativeSlowWave q x γ α).det

/-- The two-site quartic reinsertion in the second preparation, including
the phase from the white sublattice in the ordered charge coordinates. -/
theorem printedQuartic_twoStarts_sub_centered (w : ℝ) (q : Fin 4 → Momentum)
    (hq : ∑ α, chartSignedPhysicalMomentum q α = 0) :
    printedQuarticStart w 0 q + printedQuarticStart w e₁ q -
      (jetLocalQuartic chartCellFermi ((w : ℂ) / 2)).symbol 3 id q =
    ((w : ℂ) / 2) *
      (Complex.exp ((((chartCellMomentum (q 1)).1 + (chartCellMomentum (q 3)).1 : ℝ) : ℂ) *
        Complex.I) - 1) := by
  have hx (x : Position) : printedQuarticStart w x q =
      ((w : ℂ) / 4) * Complex.exp
        ((((chartCellMomentum (q 1)).1 + (chartCellMomentum (q 3)).1 : ℝ) : ℂ) * Complex.I) := by
    let A := Matrix.of fun γ α : Fin 4 => chartMajoranaInverseEntry γ α
    let v (α : Fin 4) := positionCharacter (chartSignedPhysicalMomentum q α) (x - chartCellSite α 0)
    have hmat : (Matrix.of fun γ α : Fin 4 => chartNativeSlowWave q x γ α) =
        A * Matrix.diagonal v := by
      ext γ α
      rw [Matrix.mul_diagonal]
      rfl
    rw [printedQuarticStart, hmat, Matrix.det_mul, Matrix.det_diagonal,
      show A.det = 1 / 4 from chartMajoranaInverseEntry_det,
      show (∏ α, v α) = _ from chartNativeSlowWave_phase q x hq]
    ring
  rw [hx 0, hx e₁, jetLocalQuartic_symbol]
  ring

/-- Two physical starts at the measured scalar ratio give the full
relative insertion against the line in the old field units, using
the half of (6.43), p. 53. -/
theorem printedKinetic_twoStarts_mul_line {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (ω : Fin 2) (q : Momentum) :
    let p := -chartCellMomentum q
    chartCellMultiplier 1 z ω q * (1 + z)⁻¹ * (2 * chartCellKineticSymbol ω z q) =
      z * ((shellLift 1 p : ℂ) / (1 + z * (cutoffLift 1 p : ℂ))) := by
  intro p
  rw [mul_left_comm (_ * _) 2, chartCellMultiplier_oldUnits_mul_folded_kinetic
    (by norm_num : 1 ≤ 1) hz]
  change 2 * (z / 2 * _) = z * _
  ring

/-- At the calibrated unit the local kinetic difference retains its
quadratic momentum gain when both physical starts are included. -/
theorem printedKinetic_twoStarts_sub_centered_le (D : InfraredShellData)
    (z : ℂ) (ω : Fin 2) (q : Momentum) :
    ‖2 * chartCellKineticSymbol ω z q -
      ((chartTwoStartUnitCandidate D).kin 1 z).symbol 1
        (jetQuadraticLabels ω) (fun _ => q)‖ ≤
      8 * ‖z‖ * (|q.1| + |q.2|) ^ 2 := by
  have he :
      ((chartTwoStartUnitCandidate D).kin 1 z).symbol 1 (jetQuadraticLabels ω) (fun _ => q) =
        2 * ((chartCellCandidate D).kin 1 z).symbol 1 (jetQuadraticLabels ω) (fun _ => q) := by
    rw [chartCenteredKinetic_symbol_of_sine _ rfl, chartCenteredKinetic_symbol_of_sine _ rfl]
    change z * (2 * chartCellUnit ω 0) * (Real.sin q.1 : ℂ) +
      z * (2 * chartCellUnit ω 1) * (Real.sin q.2 : ℂ) =
      2 * (z * chartCellUnit ω 0 * (Real.sin q.1 : ℂ) +
        z * chartCellUnit ω 1 * (Real.sin q.2 : ℂ))
    ring
  rw [he, ← mul_sub, norm_mul, Complex.norm_ofNat]
  have h := chartFoldedKinetic_sub_centered_global_le D 1 ω z q
  rw [chartFoldedKinetic_symbol] at h
  convert mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> ring

/-- The ratio and normalized quartic measured by the actual first
step are the inputs to the second preparation. On a common punctured
interval the ratio is nonzero and belongs to the half disc. The
second signed tree sum uses this same input ratio, and the next
quartic increment uses the independently measured outgoing divisor. -/
theorem HasPrintedTrajectory.second_preparation_regression :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a : ℝ, 0 < |a| → |a| < r →
      ∀ w : ℕ → ℝ, HasPrintedTrajectory a w →
      ∃ (U₁ : Action 1) (U₂ : Action 2) (ell₁ z₁ ell₂ z₂ : ℝ),
        Step a 0 (fun _ => (bareCoordinate a, 0)) U₁ ∧
        Jets 1 U₁ ell₁ z₁ ∧
        (z₁ : ℂ) = planeRatio (planeFastContribution 0 (planeBare a)) ∧
        z₁ ≠ 0 ∧ ‖(z₁ : ℂ)‖ ≤ 1 / 2 ∧
        chartNativeFourierLine 1 (z₁ : ℂ) = dressedLine 1 z₁ ∧
        w 1 = ell₁ / (1 + z₁) ^ 2 ∧
        (let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w 1, z₁)]
         ∀ d q, ∃ t : ShellTree 1 → ℂ,
           (∀ τ, TreeValue a 1 s d (Sum.inr τ) q (t τ)) ∧
           HasSum t (U₂ d q - localQuartic 2 (w 1) d q)) ∧
        Jets 2 U₂ ell₂ z₂ ∧ 1 + z₂ ≠ 0 ∧
        w 2 - w 1 = ((ell₂ - w 1) - w 1 * (2 * z₂ + z₂ ^ 2)) / (1 + z₂) ^ 2 ∧
        (∀ (D : InfraredShellData) (ω : Fin 2) (q : Momentum),
          let z : ℂ := z₁
          let p := -chartCellMomentum q
          chartCellMultiplier 1 z ω q * (1 + z)⁻¹ * (2 * chartCellKineticSymbol ω z q) =
            z * ((shellLift 1 p : ℂ) / (1 + z * (cutoffLift 1 p : ℂ))) ∧
          ‖2 * chartCellKineticSymbol ω z q -
            ((chartTwoStartUnitCandidate D).kin 1 z).symbol 1
              (jetQuadraticLabels ω) (fun _ => q)‖ ≤
            C * |a| * (|q.1| + |q.2|) ^ 2) ∧
        (∀ q : Fin 4 → Momentum, ∑ α, chartSignedPhysicalMomentum q α = 0 →
          printedQuarticStart (w 1) 0 q + printedQuarticStart (w 1) e₁ q -
            (jetLocalQuartic chartCellFermi ((w 1 : ℂ) / 2)).symbol 3 id q =
          ((w 1 : ℂ) / 2) *
            (Complex.exp ((((chartCellMomentum (q 1)).1 + (chartCellMomentum (q 3)).1 : ℝ) : ℂ) *
              Complex.I) - 1)) := by
  obtain ⟨R, hR, hjets⟩ := printed_top_jets
  obtain ⟨r₁, B, hr₁, hB, hratio⟩ := chartFirstGeneratedRatio_norm_le
  obtain ⟨r₂, hr₂, hne⟩ := chartFirstGeneratedRatio_ne_zero
  have hc : Continuous (fun a : ℝ => |bareCoordinate a|) := by
    unfold bareCoordinate
    fun_prop
  have hb : ∀ᶠ a : ℝ in 𝓝 0, |bareCoordinate a| < R := by
    apply hc.continuousAt.eventually_lt continuousAt_const
    simpa [bareCoordinate] using hR
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨min (min r₁ r₂) (min δ (1 / (2 * B))), 8 * B,
    lt_min (lt_min hr₁ hr₂) (lt_min hδ (by positivity)), by positivity, ?_⟩
  intro a ha har w hw
  obtain ⟨U₁, U₂, ell₁, z₁, ell₂, z₂, hStep, hJets, hw₁, hStep₂, hJets₂, hz₂, hβ⟩ :=
    hw.second_readout
  have hsmall : |bareCoordinate a| ≤ R :=
    (hball (by simpa [Metric.mem_ball, Real.dist_eq] using
      har.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le
  obtain ⟨_, hz⟩ := hjets a hsmall hStep hJets
  have hnorm := hratio a ha (har.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hhalf : ‖(z₁ : ℂ)‖ ≤ 1 / 2 := by
    rw [hz]
    apply hnorm.trans
    have hh := har.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity : 0 < 2 * B)] at hh
    nlinarith only [hh]
  have hz' : z₁ ≠ 0 := by
    intro he
    apply hne a ha (har.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    simpa only [he, Complex.ofReal_zero] using hz.symm
  have hfold : chartNativeFourierLine 1 (z₁ : ℂ) = dressedLine 1 z₁ :=
    chartNativeFourierLine_eq_of_norm_lt_one 1 (hhalf.trans_lt (by norm_num))
  refine ⟨U₁, U₂, ell₁, z₁, ell₂, z₂, hStep, hJets, hz, hz', hhalf, hfold,
    hw₁, hStep₂, hJets₂, hz₂, hβ, ?_, fun q hq => printedQuartic_twoStarts_sub_centered (w 1) q hq⟩
  intro D ω q
  refine ⟨printedKinetic_twoStarts_mul_line hhalf ω q,
    (printedKinetic_twoStarts_sub_centered_le D z₁ ω q).trans ?_⟩
  rw [hz, mul_assoc (8 : ℝ) B |a|]
  gcongr

end TiltedIsing.Impl.Reference.GMT17Printed
