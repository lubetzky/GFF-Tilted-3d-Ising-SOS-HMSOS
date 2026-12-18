-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedPhysicalInitialJet
import TiltedIsing.Impl.RG.JetKernelReadoutChart
import Mathlib.Tactic

/-! # Certification of the compensated initial datum on the half chart -/

public section

namespace TiltedIsing.Impl.RG

/-- The localized quadratic constant in physical units is independent
of the scale used to record its dimensionless coefficient. The slopes
and quartic use the same units on both charts (§5.4.1 [`sec:infrared-scales`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem sourceRGRemainder_eq_of_nonzero_scales
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) {s t : ℝ}
    (hs : s ≠ 0) (ht : t ≠ 0) :
    sourceRGRemainder s K = sourceRGRemainder t K := by
  have hν (u : ℝ) (hu : u ≠ 0) (w : Fin 2) :
      (u : ℂ) * (K.localReadout u).nu w = K.symbol 1 (jetQuadraticLabels w) 0 := by
    change (u : ℂ) * (_ / (u : ℂ)) = _
    field_simp [Complex.ofReal_ne_zero.mpr hu]
  simp only [sourceRGRemainder, JetKernel.localize, hν s hs, hν t ht]
  rfl

/-- Applying the same Taylor subtraction to the initial remainder
leaves it unchanged. The readout round trip uses finiteness in the
localization scale (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem sourceRGRemainder_idempotent_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {U : JetKernel p} {κ ρ s : ℝ}
    (hU : U.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s) :
    sourceRGRemainder s (sourceRGRemainder s U) = sourceRGRemainder s U := by
  let L := U.localReadout s
  let Q := JetKernel.localize p s L
  have hQ : Q.FiniteAt κ ρ s := JetKernel.localize_finiteAt p κ ρ s L
  have hQa : Q.localReadout s = L := JetKernel.localReadout_localize p s hs.ne' L
  have hneg : ((Q.smul (-1)).localReadout s) =
      ⟨fun w => -(L.nu w), fun w a => -(L.slope w a), -L.quartic⟩ := by
    have h := Q.localReadout_smul (-1) s
    rw [hQa] at h
    refine (congrArg jetFlowLocalDecode h).trans ?_
    change JetLocalCoefficients.mk ((-1 : ℂ) • L.nu) ((-1 : ℂ) • L.slope)
      ((-1 : ℂ) * L.quartic) = _
    congr 1
    · funext w
      simp
    · funext w a
      simp
    · simp
  have hzero : (sourceRGRemainder s U).localReadout s = ⟨0, 0, 0⟩ := by
    change (U.add (Q.smul (-1))).localReadout s = _
    rw [hU.localReadout_add (hQ.smul (-1)) hκ hρ hs, hneg]
    change L.add _ = _
    simp [JetLocalCoefficients.add, Pi.zero_def]
  have hz : JetKernel.localize p s ⟨0, 0, 0⟩ = JetKernel.zero p := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.localize, JetKernel.finSum, JetKernel.add, JetKernel.zero,
      jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite]
  rw [sourceRGRemainder, hzero, hz]
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.add, JetKernel.smul, JetKernel.zero]

/-- Replacing the bare input with another kernel having the same
initial remainder leaves the prescribed-history causal beta unchanged.
The recursion uses the first remainder at its first integration and
then the same kernel at every successor (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem sourceCausalCriticalBeta_congr_initialRemainder
    (D : AdaptedInfraredCutoffData) (full reference : Fin 2 → (ℝ × ℝ) → ℂ)
    {U V : JetKernel D.shell.p}
    (h : sourceRGRemainder (infraredScale D.shell 0) U =
      sourceRGRemainder (infraredScale D.shell 0) V) :
    sourceCausalCriticalBeta D full reference U = sourceCausalCriticalBeta D full reference V := by
  funext H j
  let R := sourceCriticalNormalization D reference H.lambda
  let ζ := fun k => 1 + (R.z (k + 1) : ℂ)
  let g := criticalCausalShells D full R.z R.Z false
  let P := sourceCriticalPrescribedHistory H ζ
  have he (k : ℕ) : sourceRGIntegratedKernel D g P U (k + 1) =
      sourceRGIntegratedKernel D g P V (k + 1) := by
    induction k with
    | zero => simp only [sourceRGIntegratedKernel, h]
    | succ k ih =>
      change (sourceRGGaussianStep D g (k + 1)
          ((JetKernel.localize D.shell.p (infraredScale D.shell (k + 1))
            (P.localCoefficients (k + 1))).add
              (sourceRGRemainder _ (sourceRGIntegratedKernel D g P U (k + 1))))).normalize _ =
        (sourceRGGaussianStep D g (k + 1)
          ((JetKernel.localize D.shell.p (infraredScale D.shell (k + 1))
            (P.localCoefficients (k + 1))).add
              (sourceRGRemainder _ (sourceRGIntegratedKernel D g P V (k + 1))))).normalize _
      rw [ih]
  change sourceCausalCriticalBeta D full reference U H j =
    sourceCausalCriticalBeta D full reference V H j
  simp only [sourceCausalCriticalBeta, sourceRGCriticalBeta, sourceRGIntegratedAction, ← he j, g, P, ζ, R]

/-- The forward step from the moving critical datum on the half-chart
remainder is the same forward step for the compensated physical
interaction. This transfers the recursion at fixed chart parameter.
This equality is available before the quadratic matching step
(the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem sourceCriticalForwardStep_compensated_of_remainder
    (D : AdaptedInfraredCutoffData) (full reference : Fin 2 → (ℝ × ℝ) → ℂ)
    {U : JetKernel D.shell.p} {κ ρ s : ℝ} (hU : U.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hscale : infraredScale D.shell 0 = s / 2) (y : PhysicalChartParameter)
    {H : SourceCriticalHistory}
    (htuned : SourceCriticalForwardStep
      (sourceCausalCriticalBeta D full reference
        (sourceRGRemainder (infraredScale D.shell 0) U)) H) :
    SourceCriticalForwardStep
      (sourceCausalCriticalBeta D full reference (coefficientRgCompensatedInitialInteraction U s y)) H := by
  have hr : sourceRGRemainder (infraredScale D.shell 0)
        (coefficientRgCompensatedInitialInteraction U s y) =
      sourceRGRemainder (infraredScale D.shell 0)
        (sourceRGRemainder (infraredScale D.shell 0) U) := by
    rw [hscale]
    have hh : s / 2 ≠ 0 := by positivity
    calc
      _ = sourceRGRemainder s (coefficientRgCompensatedInitialInteraction U s y) :=
        sourceRGRemainder_eq_of_nonzero_scales _ hh hs.ne'
      _ = sourceRGRemainder s U :=
        coefficientRgCompensatedInitialInteraction_remainder hU hκ hρ hs y
      _ = sourceRGRemainder s (sourceRGRemainder s U) :=
        (sourceRGRemainder_idempotent_of_finiteAt hU hκ hρ hs).symm
      _ = sourceRGRemainder (s / 2) (sourceRGRemainder s U) :=
        sourceRGRemainder_eq_of_nonzero_scales _ hs.ne' hh
      _ = _ := by rw [sourceRGRemainder_eq_of_nonzero_scales U hs.ne' hh]
  rwa [sourceCausalCriticalBeta_congr_initialRemainder D full reference hr]

end TiltedIsing.Impl.RG
