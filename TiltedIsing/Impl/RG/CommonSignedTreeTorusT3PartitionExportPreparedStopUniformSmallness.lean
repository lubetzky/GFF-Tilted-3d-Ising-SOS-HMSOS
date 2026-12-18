-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportRawStop
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8BerezinPrepared

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8BerezinUniformSmallness

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance preparedStopBerezinRingUniformSmallness : IsTopologicalRing (Algebra 2) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra 2) inferInstance

local instance preparedStopBerezinSMulUniformSmallness : ContinuousSMul ℂ (Algebra 2) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra 2).norm_smul_le).continuousSMul

local instance preparedStopBerezinNormUniformSmallness : Norm (Algebra 2 →L[ℂ] ℂ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

/-- Assemble the finite-source partition estimate from scalar and prepared
terminal rows on a shared raw stop. One ordinary smallness threshold
serves all source supports. -/
theorem physicalT3SourceAt_of_sharedRawStop_and_scalarAndPreparedRows_uniformSmallness
    (b' : ℕ) {d H lo I Gcap Cscalar c : ℝ} (hd : 0 < d) (hlo : 0 < lo)
    (hc : 0 < c) (hGcap : 0 ≤ Gcap) (hScalar : 0 ≤ Cscalar)
    (C : Finset CoefficientRgEdge → ℝ) (hC : ∀ E, 0 ≤ C E) :
    ∃ ε > (0 : ℝ), ∃ Dterm Ccmp : Finset CoefficientRgEdge → ℝ,
    (∀ E, 0 ≤ Dterm E) ∧ (∀ E, 0 ≤ Ccmp E) ∧
    ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {ξ : ℝ × ℝ}
    (hβ : β ∈ F.betaRange) (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
    (D : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ) (Δ : ℂ)
    (B : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSourceFunctional E)
    (R K : Finset CoefficientRgEdge → ℝ) (N : Finset CoefficientRgEdge → ℕ) (Cp C₀ Cbulk : ℝ),
    0 ≤ Cp → (∀ E, 0 ≤ R E) →
    (∀ X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge), (B ∅).limit X = 0) →
    (∀ (E : Finset CoefficientRgEdge), E.Nonempty →
      0 ≤ K E ∧ (E.card : ℝ) * K E * R E ≤ 1 / 2 ∧ (B E).tailConstant ≤ Cscalar ∧
      ∀ (T : RGTorusShape) (hT : T ∈ F.tori), rgTorusShapeNorm T ≤ H →
      max (N ∅) (N E) ≤ T.scale →
      ∀ (y : Fin 3 → ℂ) (hy : y 0 = 1), (∀ i, ‖y i‖ = 1) →
      ∃ (G : CoefficientRgSampledPhysicalGrid T) (frame : LastModeMovingCoordinates T G.twist)
        (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (rUV : ℝ)
        (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
        (selected : Fin 2 → Fin G.modes) (raw : ℂ) (m : ℕ) (act : Fin (m + 2) ↪ Fin G.modes),
      G.twist = y ∧
      let A := movingNativeChart O
      let J := frame.J
      let s := infraredScale (physicalNativeShellChart A).shell J
      let g i := physicalT3TerminalCovariance G A J (u J).1 selected i i
      let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut rUV G.sites E
      let a j X := grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV X) j)
      let V X := physicalT3NativeTerminalPrepared G A u J (UV X) act
      let W X := physicalT3NativeStoppedPolynomial G A u J selected (UV X)
      let b X := grassmannScalarPart 2 (W X)
      let conn X := finiteVolumeConnectedInteraction ((b X)⁻¹ • W X)
      let shell j X := physicalT3NativeSourceScalarIncrement (a j 0) (a j X) (a (j+1) 0) (a (j+1) X)
      let rate j := dyadicSourceTerm (1 / 2) c ((T.scale : ℝ) * A.shell.dStar.val) j
      d ≤ A.shell.dStar.val ∧ m ≤ b' ∧ ‖A.A.symm.toContinuousLinearMap‖ ≤ I ∧
      ‖KernelChart.z (u J).1‖ ≤ 1 / 4 ∧
      (∀ i, nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A (act i)) ≠ 0) ∧
      lo ≤ (T.scale : ℝ) * s ∧ (T.scale : ℝ) * s ≤ 2 * lo ∧
      act ∘ Fin.natAdd m = selected ∧
      (∀ i, i ∉ Set.range (act ∘ Fin.castAdd 2) → g i = 0) ∧
      (∀ i, ‖g (act (Fin.castAdd 2 i)) / (T.scale : ℂ)‖ ≤ Gcap) ∧
      PhysicalT3NativeTerminalPreparedRows G A u UV J b' (R E) (C E) ∧ ‖V 0‖ ≤ ε ∧
      Dterm E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) ≤ ε ∧
      Nonempty (HmsosSampledScalarTaylorRows E (R E) (K E)
        (Real.exp (-c * Real.sqrt ((T.scale : ℝ) * A.shell.dStar.val)))
        (fun X => Complex.log (a 0 X / a 0 0) - (B E).ultraviolet X)) ∧
      (∀ j < J, Nonempty (HmsosSampledScalarTaylorRows E (R E) (K E) (rate j)
        (fun X => shell j X - (B E).scaleTerm j X))) ∧
      PhysicalT3NativePrefactorBound T D Δ (raw * b 0) Cp ∧ ‖conn 0‖ ≤ C₀ ∧
      ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ R E →
        ‖X‖ ≤ (B E).smallerRadius ∧ GrassmannEven (UV X) ∧
        (∀ j ≤ J, a j X ≠ 0) ∧ ‖(B E).limit X‖ ≤ Cbulk ∧
        rgBerezin F β hβ ξ hξ T hT w y hy (torusFirstStepProjectSources T E X) =
          raw * berezin 2 (W X)) →
    PhysicalT3SourceAt hβ hξ w D Δ (fun E => (B E).limit) R
      (fun E => Cp * (Real.exp (Cbulk + C₀ + Ccmp E) * ‖(berezin 2).toContinuousLinearMap‖ * Ccmp E)) N H := by
  classical
  obtain ⟨ε, hε, hCompareAt⟩ :=
    s8Stopped_berezinComparison_of_scalarRows_and_preparedRows_uniformSmallness b' (H := H)
      (I := I) hd hlo hc hGcap hScalar
  have hEach E := hCompareAt (C E) (hC E)
  choose Dterm hDterm M hCompare using hEach
  let Ccmp E := max (M E) 0
  refine ⟨ε, hε, Dterm, Ccmp, hDterm, fun _ => le_max_right _ _, ?_⟩
  intro F β ξ hβ hξ w D Δ B R K N Cp C₀ Cbulk hCp hR hResp hStop
  apply physicalT3SourceAt_of_sharedRawStop_and_berezinDefect hβ hξ w D Δ
    (fun E => (B E).limit) R
    (fun E => Real.exp (Cbulk + C₀ + Ccmp E) * ‖(berezin 2).toContinuousLinearMap‖ * Ccmp E)
    N H Cp hCp hR (mul_nonneg (mul_nonneg (Real.exp_pos _).le (ContinuousLinearMap.opNorm_nonneg _)) (le_max_right _ _)) hResp
  intro E hE T hT hShape hN y hy hUnit
  obtain ⟨hK, hDisc, hTail, hMember⟩ := hStop E hE
  obtain ⟨G, frame, O, cut, rUV, u, selected, raw, m, act, hTwist,
    hFloor, hm, hInv, hz, hSupport, hLo, hHi, hAct, hCovSupport, hCov, hRows, hV, hSmall,
    ⟨hUV⟩, hShell, hPref, hConn, hRead⟩ := hMember T hT hShape hN y hy hUnit
  have hZero : ‖(0 : CoefficientRgFiniteSource E)‖ ≤ R E := by
    simpa only [norm_zero] using hR E
  obtain ⟨hZeroDisc, hEven₀, hAug₀, hBulk₀, _⟩ := hRead 0 hZero
  let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut rUV G.sites E
  have hAt X hX := hCompare E G (movingNativeChart O) u frame.J selected UV (B E)
    (R E) (K E) C₀ Cbulk act (hR E) hK hDisc hFloor hm hShape hInv hz hSupport hLo hHi
    hAct hCovSupport hCov hRows hV hSmall hUV (fun j hj => Classical.choice (hShell j hj)) X hX
  have hAug := (hAt 0 hZero hZeroDisc hEven₀ hEven₀ hAug₀ hAug₀ hTail hConn hBulk₀).1
  refine ⟨G, frame, O, cut, rUV, u, selected, raw, hTwist, hAug, hPref, ?_⟩
  intro X hX
  obtain ⟨hXDisc, hEvenX, hAugX, hBulkX, hRaw⟩ := hRead X hX
  refine ⟨hRaw, (hAt X hX hXDisc hEven₀ hEvenX hAug₀ hAugX hTail hConn hBulkX).2.2.trans ?_⟩
  have hMC : M E ≤ Ccmp E := le_max_left _ _
  have hExp : Real.exp (Cbulk + C₀ + M E) ≤ Real.exp (Cbulk + C₀ + Ccmp E) :=
    Real.exp_le_exp.mpr (add_le_add_right hMC _)
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact (mul_le_mul_of_nonneg_left hMC (mul_nonneg (Real.exp_pos _).le (ContinuousLinearMap.opNorm_nonneg _))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hExp (ContinuousLinearMap.opNorm_nonneg _)) (le_max_right _ _))

end

end TiltedIsing.Impl.RG.Packet3

end
