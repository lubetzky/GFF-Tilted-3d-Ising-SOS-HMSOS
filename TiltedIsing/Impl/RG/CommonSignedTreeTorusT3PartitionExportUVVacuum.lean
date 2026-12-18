-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8Trajectory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVVacuumMember
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVScalarDisc
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportZeroAmplitude

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open Filter

/-- The cutoff-zero contribution to the ordinary vacuum comparison at the
selected grid and cutoff, including absolute order convergence and the
signed scalar identity at zero amplitude for every support. -/
theorem s8Stopped_uvVacuumRemainder_of_memberCap
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    {lo : ℝ} (hlo : 0 < lo)
    (hScale : S.s.val ≤ (physicalT3_nativeUVVacuum_on_member F.D hL hP W
      S.support.property S.H.property hlo).choose) :
    ∃ B > (0 : ℝ), ∀ᶠ β : ℝ in atTop, ∀ _ : β ∈ (F.D.slice β).betaRange, ∃ N : ℕ,
    ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β), N ≤ p.T.scale →
      ∀ (rUV : ℝ), rUV ≠ 0 → ∀ E : Finset CoefficientRgEdge,
    let O := S.P.O p.i p.y
    let setup := sourceFastSetup (S.P.fast p.i) p.y
    let bulk := physicalT3NativeUVPlanarOrder (F.D.slice β) β p.ξ.val p.i.val
      (physicalVacuumNativeLatticeRow (S.P.fast p.i) p.y O 0)
    let Δuv := physicalT3NativeUVJetDensity O setup + ∑' k, bulk k
    let ord k := physicalTorusUVSiteLogOrder (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
      (S.P.cut p.i) rUV p.G.sites (0 : CoefficientRgFiniteSource E) 0 k
    let uv := (∑ j, Complex.log (physicalTorusUVJetFactor p.G p.frame O 0 j)) + ∑' k, ord k
    let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
      (S.P.cut p.i) rUV p.G.sites E 0
    ‖uv - (rgTorusVolume p.T : ℂ) * Δuv‖ ≤ B * coefficientRgMovingScale S.Cd S.cd β ∧
    Summable (fun k => ‖ord k‖) ∧ grassmannScalarPart p.G.modes UV = Complex.exp uv := by
  obtain ⟨B, hB, hRows⟩ := (physicalT3_nativeUVVacuum_on_member F.D hL hP W
    S.support.property S.H.property hlo).choose_spec.2 S.P hScale
  refine ⟨B, hB, hRows.mono ?_⟩
  intro β hRows hβ
  have hd : 0 < coefficientRgMovingScale S.Cd S.cd β := mul_pos S.Cd.property (Real.exp_pos _)
  obtain ⟨N, hRows⟩ := hRows hβ _ hd
  refine ⟨N, ?_⟩
  intro Nseed p hN rUV hrUV E O setup bulk Δuv ord uv UV
  obtain ⟨hBulk, hDiff, _, hExp, hRem⟩ := hRows p.ξ.val _ p.cert p.i p.y p.hT hN p.shape p.G p.unit
    p.frame p.hf p.member_eq rUV hrUV
  have hOrd (k : ℕ) := physicalTorusUVSiteLogOrder_zero_eq_empty
    (F.D.slice β) β p.ξ.val p.hT p.G p.frame O (S.P.cut p.i) rUV E 0 k
  have hUV := physicalTorusCompensatedUVPolynomial_zero_eq_empty
    (F.D.slice β) β p.ξ.val p.hT p.G p.frame O (S.P.cut p.i) rUV E
  have hScaled : Summable (fun k => ‖(rgTorusVolume p.T : ℂ) * bulk k‖) := by
    simpa only [norm_mul] using hBulk.mul_left ‖(rgTorusVolume p.T : ℂ)‖
  have hOrder : Summable (fun k => ‖ord k -
      (rgTorusVolume p.T : ℂ) * bulk k‖) := by
    simpa only [ord, hOrd] using hDiff
  refine ⟨?_, (hOrder.add hScaled).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_), ?_⟩
  · simpa only [uv, ord, hOrd] using hRem
  · simpa only [sub_add_cancel] using norm_add_le
      (ord k - (rgTorusVolume p.T : ℂ) * bulk k) ((rgTorusVolume p.T : ℂ) * bulk k)
  · simpa only [UV, uv, ord, hUV, hOrd] using hExp

end TiltedIsing.Impl.RG.Packet3

end
