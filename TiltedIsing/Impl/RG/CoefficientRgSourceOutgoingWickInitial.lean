-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickSuccessor
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAnalytic
import Mathlib.Tactic

/-! # The first sourced field step on a common finite-support disc -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal NNReal

/-- The initial field coordinate has its actual source Taylor series
on the whole marked ball. The field word's ordering sign and Fermi
phase are fixed along this ball (Theorem 5.13 [`thm:bulk-first-step`]; §5.5.1 [`sec:bulk-sources`]). -/
theorem coefficientRgFirstStepSourceField_hasPowerSeriesOnBall_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (σ : NNReal) (hσ : 0 < σ)
    (h : firstBulkSourceMarkedNorm w a c σ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (E : Finset CoefficientRgEdge)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    ∃ P, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun t : CoefficientRgFiniteSource E =>
      coefficientRgFirstStepSourceField w p t n α x) P 0 (σ : ℝ≥0∞) := by
  letI : DecidableEq FieldOccurrence := LinearOrder.toDecidableEq
  by_cases hn : 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero
  · let labels := fun i => (α i).1
    let occ := initialEndpoint_originalTuple labels (fun i => -x i)
    let S := Finset.univ.image occ
    have hS : S.Nonempty := ⟨occ ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    obtain ⟨P, hP⟩ := coefficientRgFirstStepUltravioletSource_hasFPowerSeriesOnBall_of_weightedCoefficients
      (fun _ m => w S m) E (show (0 : ℝ) < σ by exact_mod_cast hσ)
      (coefficientRgFirstStepSourcePart_summable_of_markedNorm w a c σ h S hS E)
    let C := initialEndpoint_orderingSign occ * infraredFermiPhase p labels x
    refine ⟨C • P, ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    refine (hP.const_smul (c := C)).congr (fun t _ => ?_)
    simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_left hn,
      coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport,
      Pi.smul_apply, smul_eq_mul]
    have hUV : coefficientRgFirstStepUltravioletSource (fun _ m => w S m) E t =
        coefficientRgFirstStepSourcePart w t S := by
      unfold coefficientRgFirstStepUltravioletSource coefficientRgFirstStepSourcePart
      rfl
    rw [hUV]
    simp only [C, labels, occ, S]
    ac_rfl
  · have hc := (hasFPowerSeriesOnBall_const (𝕜 := ℂ) (e := (0 : CoefficientRgFiniteSource E))
      (c := (0 : ℂ))).mono (by exact_mod_cast hσ : (0 : ℝ≥0∞) < σ) le_top
    exact ⟨_, hc.congr fun t _ => by
      simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_right hn]⟩

/-- The actual first infrared field step is analytic on a finite-support
ball chosen before the chart and sampled member. The common input is
the marked first-step mass and its degree reserve, together with the
ordinary input bound and the shell's counted reserves. -/
theorem sourceRGSourceFieldDifference_one_hasPowerSeries_of_markedBudget
    [LinearOrder FieldOccurrence]
    {κ ρ s Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hgram : 0 < Cgram) (hline : 0 ≤ Cint)
    (a c : {x : ℝ // 0 < x}) (σ : NNReal) (hσ : 0 < σ)
    (hscale : κ * Real.sqrt s ≤ a.val)
    (Bmax : ℝ≥0∞) (hBmax : Bmax < ⊤)
    (hDegree : 2 * ρ * Real.sqrt s / min 1 c.val < 1)
    (E : Finset CoefficientRgEdge) :
    ∃ R : NNReal, 0 < R ∧ R ≤ σ ∧
      ∀ {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {F : RGAdmissible Ξ}
        {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
        (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
        {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
        (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
        (D : AdaptedInfraredCutoffData) (_hS : infraredScale D.shell 0 = s)
        (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p),
        JetKernelTreeShellControl (sourceRGPairing D g 0) κ
          (infraredScale D.shell 0) Cint Cgram →
        (∀ l b : JetLeg × (ℤ × ℤ),
          ‖(sourceRGPairing D g 0).value l b‖ *
            jetKernelOneStepLineWeight κ (infraredScale D.shell 0) (l.2 - b.2) ≤
            Cpoint * (infraredScale D.shell 0) ^ (1 + (l.1.2.order + b.1.2.order))) →
        let U := sourceRGSourceFreeInput D g H V 0
        let w := movingFirstStepBulkKernel Q Kf L M sites y
        U.FiniteAt κ ρ s →
        (Cint / Cgram) * (U.normAt κ ρ s).toReal ≤ 1 / 4 →
        firstBulkSourceMarkedNorm w a c σ ≤ Bmax →
        H.normalization 0 ≠ 0 →
        let A := 1 / Real.sqrt (2 * ‖H.normalization 0‖)
        let τ := Real.sqrt Cgram / ρ
        A + τ ≤ 4 / 5 → A + 4 * τ ≤ 1 →
        ∀ n α x, ∃ P, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun t : CoefficientRgFiniteSource E =>
          sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
            1 t n α x) P 0 R := by
  obtain ⟨r, hr, hrσ, hCount⟩ := sourceRGInitialOutgoingCountedMajorants_of_budgets
    (κ := κ) hρ hs c σ hσ Bmax hBmax E.card hDegree (div_nonneg hline hgram.le)
  let R : NNReal := ⟨r, hr.le⟩
  have hRreal : (R : ℝ) = r := rfl
  have hR : 0 < R := hr
  have hRσ : R ≤ σ := hrσ
  refine ⟨R, hR, hRσ, ?_⟩
  intro Ξ hΞ ι F β hβ ξ hξ Q Cf Kf L M sites y D hS g H V G hpoint
    U w hU hOrdinary hB hζ A τ hSelf hBranch
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  let B := firstBulkSourceMarkedNorm w a c σ
  have hB' : B < ⊤ := hB.trans_lt hBmax
  let markedMass (f m : ℕ) := sourceRGInitialMarkedChildBudget c σ B f m / (f.factorial : ℝ)
  have hMarkedMass (f m) : 0 ≤ markedMass f m := by
    dsimp only [markedMass, sourceRGInitialMarkedChildBudget]
    exact div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hMarked := sourceRGRunningMarkedChildMassBound_zero_of_markedNorm Q Kf L M sites y D g H V
    a c σ hσ G.kappa_nonneg (by rw [hS]; exact hscale) (hS.symm ▸ hs₁) hB'
  have hIn (E' : Finset CoefficientRgEdge) n α x :
      ∃ P, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun t : CoefficientRgFiniteSource E' =>
        coefficientRgFirstStepSourceField w D.shell.p t n α x) P 0 (σ : ℝ≥0∞) :=
    coefficientRgFirstStepSourceField_hasPowerSeriesOnBall_of_markedNorm w a c σ hσ hB'
      D.shell.p E' n α x
  have hAnalytic (E' : Finset CoefficientRgEdge) n α x :
      AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E' =>
        sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
          0 t n α x) 0 := by
    obtain ⟨P, hp⟩ := hIn E' n α x
    exact hp.analyticAt
  have hInR n α x : ∃ P, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun t : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        0 t n α x) P 0 (R : ℝ≥0∞) := by
    obtain ⟨P, hp⟩ := hIn E n α x
    exact ⟨P, hp.mono (by exact_mod_cast hR) (by exact_mod_cast hRσ)⟩
  obtain ⟨hSM, hBM⟩ := hCount hA hτ hSelf hBranch U B hB hU hOrdinary
  refine sourceRGSourceFieldDifference_hasPowerSeries_succ_of_sampledBudgets
    Q Kf L M sites y D g H V 0 hρ G hpoint (hS.symm ▸ hU) markedMass hMarkedMass hR
    hAnalytic hMarked hζ ?_ ?_ hInR
  · simpa only [hS, markedMass, hRreal, A, τ, U] using hSM
  · simpa only [hS, markedMass, hRreal, A, τ, U] using hBM

end TiltedIsing.Impl.RG

end
