-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridSeedTable
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledCertifiedVacuumMeasuredHistoryTable
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumTaylorEvaluation
import Mathlib.Tactic

/-! # The seed measured table from the seed coefficient lift

Seed version of `HmsosSampledVacuumMeasuredCoefficientLiftAt` and of the assembly
`HmsosFiniteSourceCertificate.vacuumMeasuredHistoryTableAt_of_coefficientLift`. In the
canonical assembly four analytic facts come from the certificate; here they are explicit
hypotheses of a conditional helper, so the native instance names exactly the reserves
it needs:

* `hAnalytic`, `hZero`, `hMass`: the running vacuum terms of the seed are analytic on a
  ball of radius `R > ‖A‖`, vanish at zero source, and have a summable weighted Taylor
  mass (canonical: `HmsosFiniteSourceCertificate.planarVacuumTaylorMassAt`);
* `hWord`: each word of `P` is analytic at zero source (canonical:
  `HmsosFiniteSourceCertificate.vacuumPlanarWordSeriesAt`);
* `hMeasured`: the diagonal Taylor series of each measured colour converges to its value
  at amplitude one (canonical: `HmsosFiniteSourceCertificate.vacuumMeasuredColourTaylorAt`);
* `hWind`: absolute summability in the Taylor order of both seed winding readouts of each
  colour (canonical: `HmsosFiniteSourceCertificate.vacuumWindingColourTaylorSummabilityAt`).
-/

public section

namespace TiltedIsing.Impl.RG

open Transfer Grassmann
open scoped Classical NNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The fixed labelled Taylor tuple on a retained complete vacuum colour, for an
arbitrary source seed. Same body as `HmsosSampledVacuumMeasuredCoefficientLiftAt`. -/
@[expose] def HmsosSampledSeedVacuumMeasuredCoefficientLiftAt
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j d : ℕ) (κ ρ cg : ℝ)
    (V : FiniteVolumeJetChart Γ) {E : Finset CoefficientRgEdge}
    (P : CoefficientRgFiniteSource E → HmsosSampledShellAbsoluteWord Γ d → ℂ) : Prop :=
  let s := infraredScale D.shell j
  let u := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cg * s)
  ∀ (r : ℕ) (p : HmsosSampledShellVacuumRetainedIndex d (r + 1)),
    let t := ((hmsosSampledShell_vacuumRetainedIndexEquiv (Nat.succ_pos r) d) p).val
    let native (z : HmsosSampledVacuumColourPositions t) (a : CoefficientRgFiniteSource E) :=
      sourceRGRunningVacuumTerm D g H V₀ (δ₀ E) j a ⟨r, t, z⟩
    ∀ (m : ℕ) (e : Fin (m + 1) → E),
      coefficientRgSourceTaylorReadout
          (hmsosSampledShell_measuredVacuumColour Γ τ p u κ ρ s cg V P) e =
        (∑' z, coefficientRgSourceTaylorReadout (native z) e) +
          hmsosSampledShell_seedWindingTaylorColour Γ D g H V₀ δ₀ τ j ρ cg .principal
            (Subtype.val ∘ e) t +
          hmsosSampledShell_seedWindingTaylorColour Γ D g H V₀ δ₀ τ j ρ cg .long
            (Subtype.val ∘ e) t

theorem HmsosSampledSeedVacuumMeasuredCoefficientLiftAt_firstStep
    [LinearOrder FieldOccurrence] (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j d : ℕ) (κ ρ cg : ℝ)
    (V : FiniteVolumeJetChart Γ) {E : Finset CoefficientRgEdge}
    (P : CoefficientRgFiniteSource E → HmsosSampledShellAbsoluteWord Γ d → ℂ) :
    HmsosSampledSeedVacuumMeasuredCoefficientLiftAt Γ D g H V₀ (sourceRGFirstStepSeed w D.shell.p)
        τ j d κ ρ cg V P ↔
      HmsosSampledVacuumMeasuredCoefficientLiftAt Γ D g H V₀ w τ j d κ ρ cg V P := Iff.rfl

private theorem seedMeasuredColour_analyticAt
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d r : ℕ}
    (p : HmsosSampledShellVacuumRetainedIndex d (r + 1))
    (u : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) (κ ρ s cg : ℝ)
    (V : FiniteVolumeJetChart Γ) {E : Finset CoefficientRgEdge}
    (P : CoefficientRgFiniteSource E → HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (hP : ∀ q, AnalyticAt ℂ (fun A => P A q) 0) :
    AnalyticAt ℂ (hmsosSampledShell_measuredVacuumColour Γ τ p u κ ρ s cg V P) 0 := by
  unfold hmsosSampledShell_measuredVacuumColour
  dsimp only
  apply Finset.univ.analyticAt_fun_sum
  intro M _
  apply Finset.univ.analyticAt_fun_sum
  intro y _
  unfold hmsosSampledShell_vacuumColourEngineering
  dsimp only
  split_ifs
  · apply analyticAt_const.fun_mul
    apply AnalyticAt.fun_mul _ analyticAt_const
    apply Finset.univ.analyticAt_fun_prod
    intro i _
    unfold hmsosSampledShell_vacuumColourChild
    dsimp only
    split_ifs
    · apply analyticAt_const.fun_mul
      unfold hmsosSampledShell_completeInputCoefficient
      dsimp only
      split_ifs
      · exact hP _
      · exact analyticAt_const
    · exact analyticAt_const
  · exact analyticAt_const

/-- **The seed measured table from the seed coefficient lift** (conditional helper;
the analytic inputs are the hypotheses listed in the module docstring). -/
theorem hmsosSampledShell_seedVacuumTable_of_coefficientLift
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j d : ℕ) (κ ρ cg : ℝ)
    (V : FiniteVolumeJetChart Γ) {E : Finset CoefficientRgEdge}
    (P : CoefficientRgFiniteSource E → HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (A : CoefficientRgFiniteSource E) (R : ℝ≥0) (hR : 0 < R) (hA : ‖A‖ < (R : ℝ))
    (hAnalytic : ∀ u : SourceRGRunningVacuumIndex, AnalyticOnNhd ℂ
      (fun a => sourceRGRunningVacuumTerm D g H V₀ (δ₀ E) j a u) (Metric.ball 0 (R : ℝ)))
    (hZero : ∀ u : SourceRGRunningVacuumIndex, sourceRGRunningVacuumTerm D g H V₀ (δ₀ E) j 0 u = 0)
    (hMass : Summable (fun z : SourceRGRunningVacuumIndex × ℕ =>
      (∑ e : Fin z.2 → E, ‖coefficientRgSourceTaylorReadout
        (fun a => sourceRGRunningVacuumTerm D g H V₀ (δ₀ E) j a z.1) e‖) * (R : ℝ) ^ z.2))
    (hWord : ∀ q, AnalyticAt ℂ (fun a => P a q) 0)
    (hMeasured : ∀ (r : ℕ) (p : HmsosSampledShellVacuumRetainedIndex d (r + 1)),
      let s := infraredScale D.shell j
      let u := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cg * s)
      let measured (a : ℂ) := hmsosSampledShell_measuredVacuumColour Γ τ p u κ ρ s cg V P (a • A)
      HasSum (hmsosSampledVacuum_diagonalTaylor measured) (measured 1))
    (hWind : ∀ (part : HmsosSampledShellWindingPart) (r : ℕ) (t : SourceRGVacuumColorDatum (r + 1)),
      Summable (fun m : ℕ => ‖∑ e : Fin (m + 1) → E, (∏ i, A (e i)) *
        hmsosSampledShell_seedWindingTaylorColour Γ D g H V₀ δ₀ τ j ρ cg part
          (Subtype.val ∘ e) t‖))
    (hLift : HmsosSampledSeedVacuumMeasuredCoefficientLiftAt Γ D g H V₀ δ₀ τ j d κ ρ cg V P) :
    HmsosSampledSeedVacuumMeasuredHistoryTableAt Γ D g H V₀ δ₀ τ j d κ ρ cg V P A := by
  unfold HmsosSampledSeedVacuumMeasuredHistoryTableAt
  intro s u coeff r p t native measured winding
  let f (z : SourceRGRunningVacuumIndex) (a : CoefficientRgFiniteSource E) :=
    sourceRGRunningVacuumTerm D g H V₀ (δ₀ E) j a z
  let embed (z : HmsosSampledVacuumColourPositions t) : SourceRGRunningVacuumIndex := ⟨r, t, z⟩
  have hEmbed : Function.Injective embed := by
    intro a b hh
    exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hh).2)).2
  obtain ⟨hAbs, hEval, hTaylor⟩ := hmsosSampledVacuum_colourTaylor_of_weightedBasis
    f embed hEmbed hR hAnalytic hZero hMass A hA
  refine ⟨by simpa only [native, one_smul, embed] using hAbs, hMeasured r p, hEval, ?_,
    hWind .principal r t, hWind .long r t⟩
  let measuredJoint := hmsosSampledShell_measuredVacuumColour Γ τ p u κ ρ s cg V P
  have hJoint : AnalyticAt ℂ measuredJoint 0 :=
    seedMeasuredColour_analyticAt Γ τ p u κ ρ s cg V P hWord
  have hLine : measured = fun a => measuredJoint (a • A) := rfl
  intro m
  rw [hLine, hmsosSampledVacuum_diagonalTaylor_eq_sourceTaylorSum hJoint, hTaylor m,
    coefficientRgSourceTaylorSum]
  let N (e : Fin (m + 1) → E) := ∑' z, coefficientRgSourceTaylorReadout (f (embed z)) e
  let W (part : HmsosSampledShellWindingPart) (e : Fin (m + 1) → E) :=
    hmsosSampledShell_seedWindingTaylorColour Γ D g H V₀ δ₀ τ j ρ cg part (Subtype.val ∘ e) t
  have hTerm (e : Fin (m + 1) → E) :
      coefficientRgSourceTaylorReadout measuredJoint e * (∏ i, A (e i)) =
        (∏ i, A (e i)) * N e +
          (∏ i, A (e i)) * W .principal e + (∏ i, A (e i)) * W .long e := by
    have he : coefficientRgSourceTaylorReadout measuredJoint e = N e + W .principal e + W .long e :=
      hLift r p m e
    rw [he, mul_comm, mul_add, mul_add]
  simp only [hTerm, Finset.sum_add_distrib]
  have hP : winding .principal m = ∑ e, (∏ i, A (e i)) * W .principal e := rfl
  have hL : winding .long m = ∑ e, (∏ i, A (e i)) * W .long e := rfl
  rw [hP, hL]
  show ((∑ e, (∏ i, A (e i)) * N e) + _ + _) -
    (∑ e, (∏ i, A (e i)) * N e) = _
  abel

end TiltedIsing.Impl.RG

