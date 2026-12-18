-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSource
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceGrid
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceScalar
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledStopAlignment
import TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import Mathlib.Tactic

/-! # Canonical and signed boundary consequences on the native zero-source frame -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Transfer Grassmann Packet3
open scoped FirstSourceGaussianBanach

noncomputable local instance nativeAssemblyExternalRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

/-- The per-torus assembly from the native scalar and action readouts.
Each twist uses the supplied native enumeration, one ordered selected
pair, and the bulk scalar of the given history. The determinant and
good-twist estimates refer to those same modes. -/
theorem physicalT3_nativeZeroSourceTorus_of_signedReadouts
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar) (Δ : ℂ)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart (P.O i z)) false) j)
    {T : RGTorusShape} (hT : T ∈ F.tori) (lo hi ρ Cdet A S g Cd cd Cr Cu Cq K : ℝ)
    (hCdet : 0 < Cdet) (hA : 0 ≤ A)
    (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu) (hCq : 0 ≤ Cq) (hCd : 0 ≤ Cd)
    (hRec : RgFourCharacterReconstruction T i.val) :
    let O := P.O i z
    let A₀ := movingNativeChart O
    let D := rgDressedFourierDispersion (sourceFastSetup (P.fast i) z)
    let p w := rgFourierProjection (A₀.shell.p w)
    let δ := coefficientRgMovingScale Cd cd β
    let e := Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)
    let B := rgKasteleynModeBasis T.basis
    let k := max A K
    let L := Cdet * (2 * Cr * ((k + 1) ^ 2 + 1) + (2 * k + 2) * (Cu + Cq))
    (∀ q, D q = 0 ↔ q = p 0 ∨ q = p 1) →
    Cr * δ ≤ min ρ 1 → Cu * δ ≤ min S 1 →
    (∀ (G : CoefficientRgSampledPhysicalGrid T) (hy : IsUnitTwist G.twist),
      ∃ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i)
        (selected : Fin 2 → Fin G.modes) (r : ℝ) (rem : ℂ),
        hf ▸ frame.member = z ∧ r ≠ 0 ∧
        let J := frame.J
        let mode w := rgFourierProjection (A₀.shell.p w + physicalT3NativeMomentum G A₀ (selected w))
        let det := deletedDeterminant B (rgKasteleynModeShift T G.twist) D (mode 0) (mode 1)
        let scale := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure D)
        let Z := criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) J
        let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O (P.cut i) r G.sites
          (∅ : Finset CoefficientRgEdge) 0
        let W₀ := physicalT3NativeStoppedPolynomial G A₀ u J selected UV
        let aug := grassmannScalarPart 2 W₀
        let bare w := (T.scale : ℂ) *
          (physicalT3TerminalDenominator G A₀ J (u J).1 (selected w) /
            (1 + KernelChart.z (u J).1))
        let phase := (torusFirstStepConvolutionFourierJacobian T G.twist)⁻¹
        let Pθ := phase * Complex.exp ((rgTorusVolume T : ℂ) * Δ) *
          (Z ^ 2)⁻¹ * (Z / (T.scale : ℂ)) ^ 2 * det * Complex.exp rem
        PhysicalT3TerminalGeometry G A₀ u selected J lo hi ∧ mode 0 ≠ mode 1 ∧
        Z ≠ 0 ∧ frame.scale = ((T.scale : ℂ) / Z) ^ (1 / 2 : ℂ) ∧ aug ≠ 0 ∧
        ‖rem‖ ≤ Cr * δ ∧ Cdet⁻¹ * scale ≤ ‖det‖ ∧ ‖det‖ ≤ Cdet * scale ∧
        rgBerezin F β hβ ξ hξ T hT i.val G.twist hy.1 (fun _ => 0) = Pθ * berezin 2 (aug⁻¹ • W₀) ∧
        (∀ w : Fin 2, ‖bare w - (T.scale : ℂ) * D (mode w)‖ ≤ Cq * e ∧
          ‖(T.scale : ℂ) * D (mode w)‖ ≤ K ∧ ‖bare w‖ ≤ A ∧
          (Real.pi / (2 * F.shapeConstant * T.scale) ≤ dist (mode w) (p w) → g ≤ ‖bare w‖)) ∧
        ∃ up um v : ℂ,
          aug⁻¹ • W₀ = NormedSpace.exp ((bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
            v • (pair 0 0 * pair 1 1)) ∧ ‖up‖ + ‖um‖ + ‖v‖ ≤ Cu * δ) →
    PhysicalT3NativeZeroSourceTorus hβ hξ P i z Δ u hT lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L := by
  intro O A₀ D p δ e B k L hZero hCrδ hCuδ hReadout
  have hδ : 0 ≤ δ := mul_nonneg hCd (Real.exp_pos _).le
  have hp : A₀.shell.p = physicalDispersionPointCoordinates (sourceFastSetup (P.fast i) z) :=
    (P.chart i z).2.1
  have hPlus : p 0 = rgFourierProjection (physicalDispersionPlusCenter (sourceFastSetup (P.fast i) z)) := by
    change rgFourierProjection (A₀.shell.p 0) = _
    rw [hp]
    rfl
  have hMinus : p 1 = rgFourierProjection (physicalDispersionMinusCenter (sourceFastSetup (P.fast i) z)) := by
    change rgFourierProjection (A₀.shell.p 1) = _
    rw [hp]
    rfl
  have hGrid (G : CoefficientRgSampledPhysicalGrid T) (hy : IsUnitTwist G.twist) := hReadout G hy
  unfold PhysicalT3NativeZeroSourceTorus
  dsimp only
  refine ⟨hRec, ?_, ?_⟩
  · refine ⟨p 0, p 1, fun y hy => ?_⟩
    obtain ⟨G, rfl⟩ := physicalT3_exists_grid_of_twist T y
    obtain ⟨frame, hf, selected, r, rem, hMember, hr, hGeo, hMode, hZ, hFrame, hAug,
      hRem, hLo, hHi, hPart, hBare, up, um, v, hExp, hSmall⟩ := hGrid G hy
    let J := frame.J
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O (P.cut i) r G.sites
      (∅ : Finset CoefficientRgEdge) 0
    let bare w := (T.scale : ℂ) * (physicalT3TerminalDenominator G A₀ J (u J).1 (selected w) /
      (1 + KernelChart.z (u J).1))
    let act : Algebra 2 := (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 + v • (pair 0 0 * pair 1 1)
    obtain ⟨data, hP₀, hP₁, hM₀, hM₁, _, hAct⟩ := physicalT3_nativeLastModeWitness_of_terminalReadouts
      G A₀ u selected J lo hi ρ hGeo D Δ _ _ rem UV act ⟨_, _, _, rfl⟩ hZero hMode hZ rfl
      (hRem.trans (hCrδ.trans (min_le_left _ _))) hExp hPart
    refine ⟨data, hP₀, hP₁, ?_, bare 0, bare 1, up, um, v, hAct, (hBare 0).2.2.1,
      (hBare 1).2.2.1, hSmall.trans (hCuδ.trans (min_le_left _ _)), ?_, ?_⟩
    · rw [hM₀, hM₁]
      exact ⟨hLo, hHi⟩
    · rw [hM₀]
      exact (hBare 0).2.2.2
    · rw [hM₁]
      exact (hBare 1).2.2.2
  · intro G hy
    obtain ⟨frame, hf, selected, r, rem, hMember, hr, hGeo, hMode, hZ, hFrame, hAug,
      hRem, hLo, hHi, hPart, hBare, up, um, v, hExp, hSmall⟩ := hGrid G hy
    let J := frame.J
    let phase := (torusFirstStepConvolutionFourierJacobian T G.twist)⁻¹
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O (P.cut i) r G.sites
      (∅ : Finset CoefficientRgEdge) 0
    let bare w := (T.scale : ℂ) * (physicalT3TerminalDenominator G A₀ J (u J).1 (selected w) /
      (1 + KernelChart.z (u J).1))
    let act : Algebra 2 := (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 + v • (pair 0 0 * pair 1 1)
    have hRemρ := hRem.trans (hCrδ.trans (min_le_left _ _))
    obtain ⟨data, hP₀, hP₁, hM₀, hM₁, hPref, hAct⟩ := physicalT3_nativeLastModeWitness_of_terminalReadouts
      G A₀ u selected J lo hi ρ hGeo D Δ _ phase rem UV act ⟨_, _, _, rfl⟩ hZero hMode hZ rfl
      hRemρ hExp hPart
    refine ⟨frame, hf, selected, r, phase, rem, hMember, hr, hGeo, hZ, hFrame, hAug,
      physicalT3_nativeFieldJacobian_cancel_of_nonzero hZ, rfl, hRem, hRemρ, hPart,
      data, hP₀.trans hPlus, hP₁.trans hMinus, hM₀, hM₁, hPref, ?_, ⟨hLo, hHi⟩, ?_, ?_, ?_, ?_⟩
    · exact hExp.trans (congrArg NormedSpace.exp hAct.symm)
    · have hh := physicalT3_nativePrefactorBound_of_witness data hCdet
      rw [hM₀, hM₁] at hh
      have hBound := hh hLo hHi
      rw [hPref] at hBound
      exact hBound
    · exact fun w => ⟨(hBare w).1, (hBare w).2.1⟩
    · exact ⟨up, um, v, hAct, (hBare 0).2.2.1, (hBare 1).2.2.1,
        hSmall.trans (hCuδ.trans (min_le_left _ _)), hSmall,
        fun h => (hBare 0).2.2.2 (hPlus.symm ▸ h), fun h => (hBare 1).2.2.2 (hMinus.symm ▸ h)⟩
    · rw [hmsosCanonicalSourceNormalization_eq_sampled T D rfl]
      apply physicalT3_nativeFullProductError_of_terminalReadout data _ phase rem
        (bare 0) (bare 1) up um v k Cr Cu Cq Cdet δ hZ rfl (hA.trans (le_max_left _ _))
        hCr hCu hCq hCdet.le hδ hRem (hCrδ.trans (min_le_right _ _))
        hSmall (hCuδ.trans (min_le_right _ _)) ((hBare 0).2.2.1.trans (le_max_left _ _))
        ((hBare 1).2.2.1.trans (le_max_left _ _)) hAct
      · rwa [hM₀, hM₁]
      · rw [hM₀, hM₁]
        exact hHi
      · rw [hM₁]
        exact (hBare 1).2.1.trans (le_max_right _ _)
      · rw [hM₀]
        exact (hBare 0).1
      · rw [hM₁]
        exact (hBare 1).1

/-- The native provider on the full shape range supplies a positive tuned
canonical denominator and the signed boundary comparison at its own
bulk exponent and zero-source size threshold. -/
theorem physicalT3_tunedZeroSource_of_nativeProvider
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar) (Δ : ℂ)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart (P.O i z)) false) j)
    (H lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L : ℝ) (N₀ : ℕ)
    (hShape : F.shapeConstant ≤ H) (hCdet : 0 < Cdet) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hg : 0 < g) (hSmall : S ≤ min (g / 2) (g ^ 2 / 8))
    (hNative : PhysicalT3NativeZeroSourceAt hβ hξ P i z Δ u H lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L N₀) :
    let setup := sourceFastSetup (P.fast i) z
    let p := hmsosTunedDressedPressure setup + Δ.re
    let B := Cdet * Real.exp ρ
    let c := B⁻¹ * (g ^ 2 / 8)
    let C := 4 * (B * ((A + S) ^ 2 + S) + 1)
    0 < c ∧ HmsosTunedBulkNormalizationAt hβ hξ i.val N₀ c C p ∧
      HmsosTunedBoundaryProductAt hβ hξ i.val setup N₀ L Cd cd Δ p := by
  intro setup p B c C
  have hAt (T : RGTorusShape) (hT : T ∈ F.tori) (hN : N₀ ≤ (T.scale : ℕ)) :=
    hNative T hT ((F.bounded_shape T hT).trans hShape) hN
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [c, B]
    positivity
  · exact physicalT3_tunedCanonicalNormalization_of_lastMode hβ hξ i.val setup Δ N₀ ρ Cdet A S g
      hCdet hA hS hg hSmall (fun T hT hN => ⟨(hAt T hT hN).1, (hAt T hT hN).2.1⟩) |>.2
  · apply physicalT3_tunedBoundaryProduct_of_nativeFourier hβ hξ i.val setup N₀ L Cd cd Δ
    intro T hT hN y hy
    obtain ⟨G, rfl⟩ := physicalT3_exists_grid_of_twist T y
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hError⟩ :=
      (hAt T hT hN).2.2 G hy
    simpa only [hmsosCanonicalSourceNormalization_eq_sampled T _ (Δ' := Δ) rfl] using hError

end TiltedIsing.Impl.RG.Weak51
