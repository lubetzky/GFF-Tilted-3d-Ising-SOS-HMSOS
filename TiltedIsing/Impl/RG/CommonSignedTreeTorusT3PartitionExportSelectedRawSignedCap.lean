-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8Trajectory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8PrefactorBound
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceWitness
import TiltedIsing.Impl.Transfer.LastModeFourierPhase

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach ENNReal

local instance selectedRawFieldOrderWithCaps : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The selected amplitude-independent raw factor and normalized prefactor
use the same deleted determinant and the same stopped polynomial. -/
theorem s8Stopped_rawAndPrefactor_of_signedScaleCap_and_vacuumOrders
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W) :
    let cap := (physicalT3_rgBerezin_source_eq_signedNativeStop_on_member_of_quarticBound
      S.support.val S.support.property).choose
    ∃ e₀ : ℝ, 0 < e₀ ∧
    (S.s.val ≤ cap →
    ∀ {β : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (critical : SourceCriticalCoordinates) (rUV : ℝ) (_hrUV : rUV ≠ 0)
      (selected : Fin 2 → Fin p.G.modes) (lo hi : ℝ)
      (E : Finset CoefficientRgEdge) (Δ : ℂ) (Cdet η e : ℝ)
      (_hCdet : 0 < Cdet) (_he : 0 ≤ e) (_he₀ : e ≤ e₀),
    let T := p.toNativeTrajectory hm critical
    let O := S.P.O p.i p.y
    let A := movingNativeChart O
    let V := T.compensated
    let u := PhysicalT2BulkHistory.state A V
    let J := p.frame.J
    let D := rgDressedFourierDispersion (sourceFastSetup (S.P.fast p.i) p.y)
    let mode w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum p.G A (selected w))
    let det := deletedDeterminant (rgKasteleynModeBasis p.T.basis) (rgKasteleynModeShift p.T p.G.twist)
      D (mode 0) (mode 1)
    let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT p.G p.frame
      O (S.P.cut p.i) rUV p.G.sites E
    let stopped X := physicalT3NativeStoppedPolynomial p.G A u J selected (UV X)
    let z j := KernelChart.z (u j).1
    let Z := criticalComplexCumulativeNormalization z
    let kinetic := (∑ j ∈ Finset.range J, ∑ i, physicalT3NativeGridKineticLog p.G A z Z j i) -
      physicalT3NativeSelectedKineticResidual p.G A z Z J selected
    let uv k := physicalTorusUVSiteLogOrder (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
      (S.P.cut p.i) rUV p.G.sites (0 : CoefficientRgFiniteSource E) 0 k
    let reg j k := physicalT3NativeRegularVacuumOrder p.G A u (UV 0) j k
    let term k := physicalT3NativeTerminalVacuumOrder p.G A u J selected (UV 0) k
    let rem := (∑ i, Complex.log (physicalTorusUVJetFactor p.G p.frame O 0 i)) +
      ((∑' k, uv k) + (∑ j ∈ Finset.range J, ∑' k, reg j k) + ∑' k, term k) +
      kinetic - (rgTorusVolume p.T : ℂ) * Δ
    let size := (p.T.scale : ℝ)^2 * Real.exp (rgTorusVolume p.T * dispersionPressure D)
    (∀ k, D k = 0 ↔ k = rgFourierProjection (A.shell.p 0) ∨ k = rgFourierProjection (A.shell.p 1)) →
    PhysicalT3ReferenceHistory A V u →
    (∀ j, ‖((u j).1 (Fin.last j)).1.2.2‖ ≤ e) →
    PhysicalT3TerminalGeometry p.G A u selected J lo hi →
    (∀ i, physicalTorusUVJetFactor p.G p.frame O 0 i ≠ 0) →
    Summable (fun k => ‖uv k‖) → (∀ j < J, Summable (fun k => ‖reg j k‖)) →
    Summable (fun k => ‖term k‖) →
    ‖rem‖ ≤ η → Cdet⁻¹ * size ≤ ‖det‖ → ‖det‖ ≤ Cdet * size →
    ∃ raw : ℂ, grassmannScalarPart 2 (stopped 0) ≠ 0 ∧
      PhysicalT3NativePrefactorBound p.T D Δ (raw * grassmannScalarPart 2 (stopped 0))
        (Cdet * Real.exp η) ∧
      ∀ X : CoefficientRgFiniteSource E,
        rgBerezin (F.D.slice β) β p.hβ p.ξ.val
          (coefficientRgSlopeMemSlice F.range p.ξ.property β) p.T p.hT p.i.val p.G.twist p.unit.1
          (torusFirstStepProjectSources p.T E X) = raw * berezin 2 (stopped X)) := by
  let signed := physicalT3_rgBerezin_source_eq_signedNativeStop_on_member_of_quarticBound
    S.support.val S.support.property
  obtain ⟨e₀, _, he₀, hMember⟩ := signed.choose_spec
  refine ⟨e₀, he₀, ?_⟩
  intro hs β Nseed p hm critical rUV hrUV selected lo hi E Δ Cdet η e hCdet he heSmall
    T O A V u J D mode det UV stopped z Z kinetic uv reg term rem size
    hZero hHist hQuartic hGeo hJet hUV hReg hTerm hRem hLow hHigh
  let phase := (torusFirstStepConvolutionFourierJacobian p.T p.G.twist)⁻¹
  have hPhase : ‖phase‖ = 1 := by
    dsimp only [phase]
    rw [norm_inv, lastMode_fourierJacobian_norm, inv_one]
  have hSize : 0 < size := by dsimp only [size]; positivity
  have hDet : det ≠ 0 := norm_pos_iff.mp ((mul_pos (inv_pos.mpr hCdet) hSize).trans_le hLow)
  have hSetup : sourceFastSetup p.frame.family p.frame.member = sourceFastSetup (S.P.fast p.i) p.y := by
    let FrameMember := Σ f : DressedDispersionSourceFastFamily, DressedSourceParameter f.s₀.val f.bStar
    have hFrame : (⟨p.frame.family, p.frame.member⟩ : FrameMember) = ⟨S.P.fast p.i, p.y⟩ := by
      apply Sigma.ext p.hf
      have hRec := eqRec_heq
        (φ := fun f => DressedSourceParameter f.s₀.val f.bStar) p.hf p.frame.member
      change HEq (p.hf ▸ p.frame.member :
        DressedSourceParameter (S.P.fast p.i).s₀.val (S.P.fast p.i).bStar) p.frame.member at hRec
      exact hRec.symm.trans (heq_of_eq p.member_eq)
    exact congrArg (fun m : FrameMember => sourceFastSetup m.1 m.2) hFrame
  obtain ⟨_, hCancel, hRaw⟩ := hMember W S.s S.b S.P hs p.i p.y hZero V u hHist e he heSmall hQuartic
    S.H.val S.H.property (F.D.slice β) β p.hβ p.ξ.val
    (coefficientRgSlopeMemSlice F.range p.ξ.property β) p.hT p.shape p.G p.unit p.frame
    rUV selected J lo hi hSetup hrUV hGeo hDet
  obtain ⟨hAug, hPref⟩ := physicalT3_sourceStoppedPrefactorBound_of_zeroAmplitudeOrders_and_signedRemainder
    p.hT p.G p.frame O (S.P.cut p.i) rUV u selected phase kinetic Δ D E hCdet hPhase hJet
      hUV hReg hTerm hRem hLow hHigh
  refine ⟨phase * ((p.T.scale : ℂ)^2)⁻¹ * det * Complex.exp kinetic, hAug, hPref, ?_⟩
  intro X
  have hX := hRaw E X
  let ZJ := criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) J
  change _ = phase * (ZJ^2)⁻¹ * (ZJ / (p.T.scale : ℂ))^2 * det *
    Complex.exp kinetic * berezin 2 (stopped X) at hX
  rw [mul_assoc phase, hCancel] at hX
  exact hX

end TiltedIsing.Impl.RG.Packet3

end
