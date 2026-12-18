-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYAllocatedTaylor
import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickCoordinateTaylor
import Mathlib.Tactic

/-! # Signed source allocation with the original sibling factorial -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun
open scoped NNReal

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- The signed allocation retains the scalar factor multiplying the actual
colour contraction. The same absolute Wick sum supplies its analytic germ. -/
theorem p8YNativeColorContraction_weightedTaylor_eq_allocate_of_wickMass
    (j : ℕ) {E : Finset CoefficientRgEdge} (l : SourceWord) (hl : ∀ e ∈ l, e ∈ E)
    {r : ℕ} (c : JetKernelOneStepColorDatum (r+1))
    (α : Fin c.external → JetLeg) (x : Fin c.external → Pt)
    {R : NNReal} (hR : 0 < R) (a : ℂ)
    (hAnalytic : ∀ n b y, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
        j A n b y) 0) :
    let e (t : Fin l.length) : E := ⟨l.get t, hl _ (List.get_mem l t)⟩
    let g := sourceRGPairing T.native T.shells j
    let V : SourceWord → Raw := fun l n b y => T.signedLatticeReadout j n b y l.get
    let K (u : CoefficientRgFiniteSource E) := fun _ : Fin (r+1) => T.runningSourceInput j E u
    let f (i : SourceRGOutgoingWickIndex c) (u : CoefficientRgFiniteSource E) :=
      sourceRGOutgoingWickTerm g c (K u) α x i
    (∀ i, AnalyticOnNhd ℂ (f i) (Metric.ball 0 (R : ℝ))) →
    (Summable fun v : SourceRGOutgoingWickIndex c × ℕ =>
      (∑ b : Fin v.2 → E, ‖coefficientRgSourceTaylorReadout (f v.1) b‖) * (R : ℝ) ^ v.2) →
    (∀ o : Fin l.length → Fin (r+1), Summable fun u =>
      ‖sourceRGOutgoingWickTerm g c (fun i => V (subword l o i)) α x u‖) →
    coefficientRgSourceTaylorReadout (fun u => a * sourceRGRawColorContraction g (r+1) c
      (K u) c.external α x) e =
      a * allocate l V (fun K' => sourceRGRawColorContraction g (r+1) c K' c.external α x) := by
  intro e g V K f hWick hBasis hRows
  let B (u : CoefficientRgFiniteSource E) := sourceRGRawColorContraction g (r+1) c (K u) c.external α x
  have hEq : coefficientRgSourceTaylorReadout B e =
      allocate l V (fun K' => sourceRGRawColorContraction g (r+1) c K' c.external α x) :=
    p8YNativeColorContraction_taylorReadout_eq_allocate_of_wickMass T j l hl c α x hR hAnalytic
      hWick hBasis hRows
  obtain ⟨p, hp, _⟩ := sourceRGRawColorContraction_hasPowerSeries_of_wickRows g c K α x hR hWick hBasis
  rw [← hEq]
  change coefficientRgSourceTaylorReadout (fun u => a • B u) e = a * coefficientRgSourceTaylorReadout B e
  unfold coefficientRgSourceTaylorReadout
  have hB : AnalyticAt ℂ B 0 := hp.analyticAt
  rw [iteratedFDeriv_const_smul_apply' hB.contDiffAt]
  simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul, mul_left_comm a, mul_assoc]

/-- The native counted Wick mass is sufficient for the weighted Taylor
allocation, with row summability on the same retained sector. -/
theorem p8YNativeColorContraction_weightedTaylor_eq_allocate_of_countedMass
    (j : ℕ) {E : Finset CoefficientRgEdge} (l : SourceWord) (hl : ∀ e ∈ l, e ∈ E)
    {r : ℕ} (c : JetKernelOneStepColorDatum (r+1))
    (α : Fin c.external → JetLeg) (x : Fin c.external → Pt)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) {ζ : ℂ} (hζ : ζ ≠ 0)
    {R : NNReal} (hR : 0 < R) (a : ℂ)
    (hAnalytic : ∀ n b y, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
        j A n b y) 0) :
    let e (t : Fin l.length) : E := ⟨l.get t, hl _ (List.get_mem l t)⟩
    let g := sourceRGPairing T.native T.shells j
    let V : SourceWord → Raw := fun l n b y => T.signedLatticeReadout j n b y l.get
    let K (u : CoefficientRgFiniteSource E) := fun _ : Fin (r+1) => T.runningSourceInput j E u
    let f (i : SourceRGOutgoingWickIndex c) (u : CoefficientRgFiniteSource E) :=
      sourceRGOutgoingWickTerm g c (K u) α x i
    (∀ i, AnalyticOnNhd ℂ (f i) (Metric.ball 0 (R : ℝ))) →
    (∀ m (b : Fin m → E), Summable fun i => ‖coefficientRgSourceTaylorReadout (f i) b‖) →
    Summable (sourceRGOutgoingWickBasisMass g c (T.runningSourceInput j E) α x ρ s ζ R) →
    (∀ o : Fin l.length → Fin (r+1), Summable fun u =>
      ‖sourceRGOutgoingWickTerm g c (fun i => V (subword l o i)) α x u‖) →
    coefficientRgSourceTaylorReadout (fun u => a * sourceRGRawColorContraction g (r+1) c
      (K u) c.external α x) e =
      a * allocate l V (fun K' => sourceRGRawColorContraction g (r+1) c K' c.external α x) := by
  intro e g V K f hWick hRows hMass hAlloc
  let B (u : CoefficientRgFiniteSource E) := sourceRGRawColorContraction g (r+1) c (K u) c.external α x
  obtain ⟨p, hp, _, hTaylor⟩ :=
    sourceRGRawColorContraction_hasPowerSeries_of_wickBasisMass g c
      (T.runningSourceInput j E) α x hρ hs hζ hR hWick hRows hMass
  have hEq : coefficientRgSourceTaylorReadout B e =
      allocate l V (fun K' => sourceRGRawColorContraction g (r+1) c K' c.external α x) := by
    rw [hTaylor, sourceRGRawColorContraction_allocate_eq_tsum_wickRows_of_summable g c l V α x hAlloc]
    exact tsum_congr fun u => p8YFieldWickTerm_taylorReadout_eq_allocate T j l hl hAnalytic c α x u
  rw [← hEq]
  change coefficientRgSourceTaylorReadout (fun u => a • B u) e = a * coefficientRgSourceTaylorReadout B e
  unfold coefficientRgSourceTaylorReadout
  have hB : AnalyticAt ℂ B 0 := hp.analyticAt
  rw [iteratedFDeriv_const_smul_apply' hB.contDiffAt]
  simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul, mul_left_comm a]

end TiltedIsing.Impl.RG
