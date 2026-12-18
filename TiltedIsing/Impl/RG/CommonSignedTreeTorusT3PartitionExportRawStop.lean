-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportEmptySupport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeTerminal

import all TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- Pass from the common raw stop identity to the finite-source estimate.
The empty-support estimate uses the based response. On each nonempty support,
the identity on the entire disc supplies the source and zero evaluations. -/
theorem physicalT3SourceAt_of_sharedRawStop_and_berezinDefect
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {ξ : ℝ × ℝ}
    (hβ : β ∈ F.betaRange) (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
    (D : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ) (Δ : ℂ)
    (response : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSource E → ℂ)
    (R Cm : Finset CoefficientRgEdge → ℝ) (N : Finset CoefficientRgEdge → ℕ) (H Cp : ℝ)
    (hCp : 0 ≤ Cp) (hR : ∀ E, 0 ≤ R E) (hCm : 0 ≤ Cm ∅)
    (hResp : ∀ X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge), response ∅ X = 0)
    (hStop : ∀ (E : Finset CoefficientRgEdge), E.Nonempty →
      ∀ (T : RGTorusShape) (hT : T ∈ F.tori), rgTorusShapeNorm T ≤ H →
      max (N ∅) (N E) ≤ (T.scale : ℕ) →
      ∀ (y : Fin 3 → ℂ) (hy : y 0 = 1), (∀ i, ‖y i‖ = 1) →
      ∃ (G : CoefficientRgSampledPhysicalGrid T) (frame : LastModeMovingCoordinates T G.twist)
        (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
        (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
        (selected : Fin 2 → Fin G.modes) (raw : ℂ),
      G.twist = y ∧
      let W X := physicalT3NativeStoppedPolynomial G (movingNativeChart O) u frame.J selected
        (physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut r G.sites E X)
      let aug := grassmannScalarPart 2 (W 0)
      aug ≠ 0 ∧ PhysicalT3NativePrefactorBound T D Δ (raw * aug) Cp ∧
      ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ R E →
        rgBerezin F β hβ ξ hξ T hT w y hy (torusFirstStepProjectSources T E X) =
          raw * berezin 2 (W X) ∧
        ‖berezin 2 (aug⁻¹ • W X - Complex.exp (response E X) • (aug⁻¹ • W 0))‖ ≤
          Cm E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ)) :
    PhysicalT3SourceAt hβ hξ w D Δ response R (fun E => Cp * Cm E) N H := by
  apply physicalT3SourceAt_of_nonempty hβ hξ w D Δ response R (fun E => Cp * Cm E) N H
    hResp (mul_nonneg hCp hCm)
  intro E hE T hT hShape hN X hX y hy hUnit
  obtain ⟨G, frame, O, cut, r, u, selected, raw, _, hAug, hPref, hRead⟩ :=
    hStop E hE T hT hShape hN y hy hUnit
  let W A := physicalT3NativeStoppedPolynomial G (movingNativeChart O) u frame.J selected
    (physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut r G.sites E A)
  let aug := grassmannScalarPart 2 (W 0)
  obtain ⟨hXread, hDefect⟩ := hRead X hX
  have hZ := (hRead 0 (by simpa only [norm_zero] using hR E)).1
  have hSourceZero : torusFirstStepProjectSources T E (0 : CoefficientRgFiniteSource E) = fun _ => 0 := by
    funext i
    simp [torusFirstStepProjectSources]
  rw [hSourceZero] at hZ
  rw [hXread, hZ]
  have hNorm : 0 ≤ hmsosCanonicalSourceNormalization T D Δ := by
    unfold hmsosCanonicalSourceNormalization
    positivity
  have hRaw (A : CoefficientRgFiniteSource E) :
      raw * berezin 2 (W A) = (raw * aug) * berezin 2 (aug⁻¹ • W A) := by
    rw [map_smul, smul_eq_mul, mul_assoc, ← mul_assoc aug, mul_inv_cancel₀ hAug, one_mul]
  change ‖raw * berezin 2 (W X) - Complex.exp (response E X) * (raw * berezin 2 (W 0))‖ ≤ _
  rw [hRaw X, hRaw 0]
  have hFactor (a b z p : ℂ) : p * a - z * (p * b) = p * (a - z * b) := by ring
  rw [hFactor, norm_mul]
  simp only [map_sub, map_smul, smul_eq_mul] at hDefect
  simp only [map_smul, smul_eq_mul]
  calc
    _ ≤ (Cp * hmsosCanonicalSourceNormalization T D Δ) *
        (Cm E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ)) :=
      mul_le_mul hPref hDefect (norm_nonneg _) (mul_nonneg hCp hNorm)
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3

end
