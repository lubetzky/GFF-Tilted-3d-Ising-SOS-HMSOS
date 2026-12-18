-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalUnits
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceQuarticBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceKineticUniform
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSignedMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVJetUniform
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPlanarOrder
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVScalar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import Mathlib.Tactic

/-! # Signed native vacuum and terminal readout on one packet member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance nativeVacuumMemberRing (d : ℕ) : IsTopologicalRing (Algebra d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra d) inferInstance

/-- Assemble the complex vacuum correction and the balanced terminal
action on the same supplied packet and history. The comparisons of the source-free UV site orders, the regular vacuum
against the planar series, and the chart of the prepared regular
input at the stopping index are not included. The terminal chart is obtained from that
same normalized input. The Fourier phase and both running field
factors are exact (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem physicalT3_nativeSignedVacuum_on_member_of_orderAndChartBounds
    (support H lo hi : ℝ)
    (hsupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi) :
    ∃ cap > 0,
    ∀ (κ ρ M Buv Breg Bterm : ℝ)
      (hκ : 0 < κ) (hρ : 2 ≤ ρ) (hM : 0 ≤ M) (hBuv : 0 ≤ Buv)
      (hBreg : 0 ≤ Breg) (hBterm : 0 ≤ Bterm),
    ∃ δ₀ > 0, ∃ Cterm > 0,
    ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∃ Cr > 0, ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
      let O := P.O i y
      let A := movingNativeChart O
      let D := physicalNativeShellChart A
      let setup := sourceFastSetup (P.fast i) y
      let dispersion := rgDressedFourierDispersion setup
      (∀ k, dispersion k = 0 ↔ k = rgFourierProjection (A.shell.p 0) ∨
          k = rgFourierProjection (A.shell.p 1)) →
      ∀ (V : JetKernel A.shell.p)
        (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
      PhysicalT3ReferenceHistory A V u →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ →
      let input := PhysicalT2BulkHistory.input A V
      let radius := infraredScale D.shell
      (∀ j, (input j).FiniteAt κ ρ (radius j)) →
      (∀ j, ((input j).normAt κ ρ (radius j)).toReal ≤ M * δ) →
      ∀ (uvBulk : ℕ → ℂ) (cGram : ℝ), Summable (fun k => ‖uvBulk k‖) →
      let z j := KernelChart.z (u j).1
      let Z := criticalComplexCumulativeNormalization z
      let Δuv := physicalT3NativeUVJetDensity O setup + ∑' k, uvBulk k
      let Δkin := ((2 * Real.pi)^2 : ℝ)⁻¹ * ∑' j, physicalT3NativeKineticDensity A z Z j
      let Δreg := ∑' j, ∑' k, witnessLastModePlanarVacuumOrder D
        (PhysicalT2BulkHistory.shells A V j) ρ (radius j) cGram k (input j)
      let Δ := Δuv + Δreg + Δkin
      ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hβ : β ∈ F.betaRange)
        {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) {T : RGTorusShape} (hT : T ∈ F.tori),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) → (T.scale : ℝ)⁻¹ ≤ δ →
      ∀ (G : CoefficientRgSampledPhysicalGrid T) (hy : IsUnitTwist G.twist)
        (frame : LastModeMovingCoordinates T G.twist) (r : ℝ)
        (selected : Fin 2 → Fin G.modes),
      sourceFastSetup frame.family frame.member = setup → r ≠ 0 →
      let J := frame.J
      PhysicalT3TerminalGeometry G A u selected J lo hi →
      2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) <
        dist (rgFourierProjection (A.shell.p 0)) (rgFourierProjection (A.shell.p 1)) →
      let mode w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))
      let det := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
        dispersion (mode 0) (mode 1)
      det ≠ 0 →
      let volume : ℂ := rgTorusVolume T
      let uvOrder := physicalTorusUVSiteLogOrder F β ξ hT G frame O (P.cut i) r G.sites
        (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0
      Summable (fun k => ‖uvOrder k - volume * uvBulk k‖) →
      (∑' k, ‖uvOrder k - volume * uvBulk k‖) ≤ Buv * δ →
      let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O (P.cut i) r G.sites
        (∅ : Finset CoefficientRgEdge) 0
      let regOrder := physicalT3NativeRegularVacuumOrder G A u UV
      (∀ j < J, Summable (fun k => ‖regOrder j k‖)) →
      ‖(∑ j ∈ Finset.range J, ∑' k, regOrder j k) - volume * Δreg‖ ≤ Breg * δ →
      ∀ (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)),
      WitnessGridChartBalanced U → ‖U‖ ≤ Bterm * δ →
      let proj := ExteriorAlgebra.map (G.projection D J)
      proj (physicalT3NativeRegularPrepared G A u UV J) = proj (G.read D κ ρ J U) →
      let W₀ := physicalT3NativeStoppedPolynomial G A u J selected UV
      let aug := grassmannScalarPart 2 W₀
      let bare w := (T.scale : ℂ) *
        (physicalT3TerminalDenominator G A J (u J).1 (selected w) / (1 + z J))
      let ZJ := criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) J
      let phase := (torusFirstStepConvolutionFourierJacobian T G.twist)⁻¹
      let uv := (∑ i, Complex.log (physicalTorusUVJetFactor G frame O 0 i)) + ∑' k, uvOrder k
      let kinetic := (∑ j ∈ Finset.range J, ∑ i, physicalT3NativeGridKineticLog G A z Z j i) -
        physicalT3NativeSelectedKineticResidual G A z Z J selected
      let terminal := ∑' k, physicalT3NativeTerminalVacuumOrder G A u J selected UV k
      let rem := uv + (∑ j ∈ Finset.range J, ∑' k, regOrder j k) + kinetic + terminal - volume * Δ
      ZJ ≠ 0 ∧ (ZJ ^ 2)⁻¹ * (ZJ / (T.scale : ℂ)) ^ 2 = ((T.scale : ℂ)^2)⁻¹ ∧
      aug ≠ 0 ∧ ‖rem‖ ≤ Cr * δ ∧
      rgBerezin F β hβ ξ hξ T hT i.val G.twist hy.1 (fun _ => 0) =
        phase * Complex.exp (volume * Δ) * (ZJ ^ 2)⁻¹ * (ZJ / (T.scale : ℂ)) ^ 2 *
          det * Complex.exp rem * berezin 2 (aug⁻¹ • W₀) ∧
      ∃ up um v : ℂ,
        aug⁻¹ • W₀ = NormedSpace.exp ((bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
          v • (pair 0 0 * pair 1 1)) ∧ ‖up‖ + ‖um‖ + ‖v‖ ≤ Cterm * δ := by
  obtain ⟨capUv, hcapUv, hUv⟩ := physicalT3_nativeUVJetGridError_uniform_on_member support H hsupport hH
  obtain ⟨capKin, eKin, Ckin, hcapKin, heKin, hCkin, hKin⟩ :=
    physicalT3_nativeKineticRemainder_uniform_on_member_of_quarticBound support H lo hi hsupport hH hlo
  obtain ⟨capRaw, eRaw, hcapRaw, heRaw, hRaw⟩ :=
    physicalT3_rgBerezin_zero_eq_signedNativeStop_on_member_of_quarticBound support hsupport
  obtain ⟨capT, eT, η, Ct, hcapT, heT, hη, hCt, hTerm⟩ :=
    physicalT3_nativeTerminalReadout_on_member_of_chart support H lo hi hsupport hH hlo hhi
  obtain ⟨capR, eR, _, hcapR, heR, _, hRatio⟩ :=
    physicalT3_nativeReferenceRatio_le_of_quarticBound support hsupport
  refine ⟨min capUv (min capKin (min capRaw (min capT capR))),
    lt_min hcapUv (lt_min hcapKin (lt_min hcapRaw (lt_min hcapT hcapR))), ?_⟩
  intro κ ρ M Buv Breg Bterm hκ hρ hM hBuv hBreg hBterm
  have hρpos : 0 < ρ := by linarith
  let a := 24 * M / ρ^4
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  let E := min eKin (min eRaw (min eT eR))
  have hE : 0 < E := lt_min heKin (lt_min heRaw (lt_min heT heR))
  let δ₀ := min 1 (min (E / (a + 1)) (η / (Bterm + 1)))
  have ha₁ : 0 < a + 1 := by linarith
  have hBt : 0 < Bterm + 1 := by linarith
  have hδ₀ : 0 < δ₀ := lt_min one_pos (lt_min (div_pos hE ha₁) (div_pos hη hBt))
  let Ct' := Ct * (Bterm + 1)
  refine ⟨δ₀, hδ₀, Ct', mul_pos hCt hBt, ?_⟩
  intro W s b P hs
  have hsUv := hs.trans (min_le_left _ _)
  have hsKin := (hs.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hsRaw := (hs.trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsT := (hs.trans (min_le_right _ _)).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsR := (hs.trans (min_le_right _ _)).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Cuv, hCuv, hUv⟩ := hUv W s b P hsUv
  let C := Cuv + Buv + Breg + Ckin * a^2 + Ct'
  refine ⟨C, by dsimp only [C, Ct']; positivity, ?_⟩
  intro i y O A D setup dispersion hZero V u hHist δ hδ hδlim input radius hFinite hMass
    uvBulk cGram hBulk z Z Δuv Δkin Δreg Δ F β hβ ξ hξ T hT hShape hSize hMesh
    G hy frame r selected hSetup hr J hGeo hSep mode det hDet volume uvOrder hDiff hDiffBound
    UV regOrder hReg hRegBound U hBalanced hU proj hProj W₀ aug bare ZJ phase uv kinetic terminal rem
  let e := a * δ
  obtain ⟨he, hAct⟩ := hHist.quartic_le_of_inputNorm hκ hρpos hM hδ hFinite hMass
  have heE : e ≤ E := by
    have hb := (le_div_iff₀ ha₁).mp (hδlim.trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ).trans_eq
      (mul_comm (a + 1) δ)).trans hb
  have hUη : ‖U‖ ≤ η := by
    have hb := (le_div_iff₀ hBt).mp (hδlim.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact hU.trans (((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ).trans_eq
      (mul_comm (Bterm + 1) δ)).trans hb)
  have hz (j : ℕ) : ‖z j‖ ≤ 1/4 :=
    ((hRatio W s b P hsR i y V u hHist e he
      (heE.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      hAct j).2.trans (by norm_num)).le
  obtain ⟨hFac, hUVGrid⟩ := hUv i y hShape hSize G frame hSetup
  have hUVGrid' : ‖(∑ i, Complex.log (physicalTorusUVJetFactor G frame O 0 i)) -
      volume * physicalT3NativeUVJetDensity O setup‖ ≤ Cuv * δ :=
    hUVGrid.trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hMesh hCuv.le)
  obtain ⟨_, hUV, hUvBound⟩ := physicalT3_nativeUVVacuum_of_orderComparison F β ξ hT G frame
    O (P.cut i) r uvBulk (physicalT3NativeUVJetDensity O setup) (Cuv * δ) (Buv * δ)
    hFac hUVGrid' hBulk hDiff hDiffBound
  have hEven : GrassmannEven UV :=
    physicalTorusCompensatedUVPolynomial_even F β ξ hT G frame O (P.cut i) r G.sites ∅ 0
  have hμ := (physicalT3_nativeRegularVacuum_of_summableOrders G A u UV hEven J uv hUV hReg J le_rfl).2
  obtain ⟨U', hBal', hU', hProj'⟩ :=
    physicalT3_nativeTerminalChart_of_regularPrepared G A u UV J (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hGeo.1)
      κ ρ hρ (hz J) U hBalanced hProj
  obtain ⟨_, hSumTerm, _, hTermBound, up, um, v, hExp, hSmall⟩ := hTerm W s b P hsT i y V u hHist
    e he (heE.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hAct
    hβ hξ hT G frame r selected J hGeo hShape hSep hμ κ (ρ/2) hκ.le ((le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr (by simpa using hρ)) U'
    hBal' (hU'.trans hUη) hProj'
  have hTermNorm : Ct * ‖U'‖ ≤ Ct' * δ := by
    have hb : Bterm * δ ≤ (Bterm + 1) * δ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ
    exact (mul_le_mul_of_nonneg_left (hU'.trans (hU.trans hb)) hCt.le).trans_eq
      (mul_assoc Ct (Bterm + 1) δ).symm
  have hKinBound := (hKin W s b P hsKin i y V u hHist e he
    (heE.trans (min_le_left _ _)) hAct hShape hSize G selected J hGeo).1
  have hδ₁ : δ ≤ 1 := hδlim.trans (min_le_left _ _)
  have heSq : e^2 ≤ a^2 * δ := by
    dsimp only [e]
    rw [mul_pow, pow_two δ]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ hδ₁) (sq_nonneg a)
  obtain ⟨hZ, hCancel, hBareRaw⟩ := hRaw W s b P hsRaw i y hZero V u hHist e he
    (heE.trans ((min_le_right _ _).trans (min_le_left _ _))) hAct H hH F β hβ ξ hξ hT
    hShape G hy frame r selected J lo hi hSetup hr hGeo hDet
  obtain ⟨hAug, hSigned⟩ := physicalT3_nativeSignedVacuumFactor_of_summableOrders_and_rawBerezin
    G A u UV J selected uv kinetic Δ det _ hEven hUV hReg hSumTerm hBareRaw
  refine ⟨hZ, hCancel, hAug, ?_, hSigned, up, um, v, hExp, hSmall.trans hTermNorm⟩
  have hDecomp : rem = (uv - volume * Δuv) +
      ((∑ j ∈ Finset.range J, ∑' k, regOrder j k) - volume * Δreg) +
      (kinetic - volume * Δkin) + terminal := by
    dsimp only [rem, Δ]
    ring
  rw [hDecomp]
  refine ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
  have hKinBound' := hKinBound.trans (mul_le_mul_of_nonneg_left heSq hCkin.le)
  exact (add_le_add (add_le_add (add_le_add hUvBound hRegBound) hKinBound')
    (hTermBound.trans hTermNorm)).trans_eq (by dsimp only [C]; ring)

end

end TiltedIsing.Impl.RG.Packet3
