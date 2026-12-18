-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartImageProduction
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedBudgets
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneSelectedRoots
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneRootImages

/-! # Shell-zero production readout with the selected correction masses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal Topology

/-- The selected outer caps give both correction-root masses in the
shell-zero production readout. The bare-history series is taken on the
same ordered word, relative source image and exterior coordinate. -/
theorem physicalT3_uvBulkSource_eq_bareImage_of_outerCaps_and_bareMass
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist)
    {C : FirstStepFamilyConstants} (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
    (hF : S.family.source.chart = kasteleynFamilyChart K.weights)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ C.scale)
    (hboundary : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hsep : 6 * C.scale < ‖liquidRootPlus K.weights - liquidRootMinus K.weights‖)
    (hprofile : ∀ k, K.externalMultiplier S.member k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k)
    (hfast : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (heven : ∀ x, K.externalKernel S.member (-x) = K.externalKernel S.member x)
    (M₀ : ℝ) (hM₀ : 0 ≤ M₀) (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M₀)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {m : ℕ} (marks : Fin (m+1) → CoefficientRgEdge)
    (I : Finset (Fin (2*G.modes))) (hI : 2 ≤ I.card) (hEven : Even I.card)
    {κ s Ci Cg Cp : ℝ}
    {u : ℝ} (white : HexCoord → CorrectGramSpace) (black : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C.ordinaryMass) u white black)
    (Lbare : ℕ+) (Mbare : Dimers.PlaneHoneycombMatching) (mBare aBare : ℝ)
    (hmBare : 0 ≤ mBare) (haBare : 0 < aBare)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch Lbare Mbare c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ j w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ j w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ mBare)
    (hRootBare : ∀ j x, firstTreePatternSeries TorusFirstTreesPlanarInput.support
      (fun P => 2 * ∑ c, vacuumPlanarSplitActivity Q K.weights Lbare Mbare black u mBare aBare c P)
      (vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow S.family S.member O j)) x ≠ ⊤)
    (a c : {x : ℝ // 0 < x}) {ρ : ℝ} (hρ : 0 < ρ)
    {ρm : NNReal} (hρm : 0 < ρm) {B : ℝ≥0∞} (hB : B < ⊤)
    {R dOrd δ : ℝ} (hR : 0 < R)
    (hAct : VacuumPlanarSelectedActivitiesAt Q K L M sites S.member O a c κ ρ ρm B R dOrd δ T (marks 0))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L M 1 sites S.member) a c ≠ ⊤)
    (hE : anchoredKernelNorm (vacuumPlanarOuterOrdinaryEnvelope Q K L M sites S.member) a c ≠ ⊤)
    (hs : s = infraredScale O.shell 0) (hs₁ : s ≤ 1)
    (hSpatial : κ * Real.sqrt s ≤ a.val) (hδ : 0 ≤ δ)
    {Ci' Cg' Cp' : ℝ}
    (hSelectedShell : VacuumPlanarSelectedShellBudgets O κ Ci Cg Cp Ci' Cg' Cp')
    (hBudget : VacuumPlanarSelectedNumericalBudgets s c.val ρ δ Ci Cg Ci' Cg' Cp') :
    let hp := physicalT2_nativeSeparated O
    let V := (movingFirstStepPhysicalInteraction Q L M K S.member sites a c
      (movingNativeScale O.shell.dStar) O.shell.p hp hK).toJetKernel
    let U : SourceWord → Raw := fun w => match w with
      | [] => (coefficientRgCompensatedInitialInteraction V O.shell.dStar.val S.member.val).value
      | f :: fs => firstStepOrderedSourceEndpoint
          (movingFirstStepBulkKernel Q K L M sites S.member) O.shell.p (f,fs)
    let A := movingNativeChart O
    let proj := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) 0)
    let Γ := Fin m → rgPeriodLattice T.basis
    let word (γ : Γ) := List.ofFn (vacuumLiftedSourceEdge T marks γ)
    let H (k : ℕ) := Σ owner : Fin (m+1) → Fin (k+1),
      Σ p : VacuumPlanarTuple T marks owner, PhysicalFieldBarePlanarHistory p.val.1 G.modes
    let row (x : Σ k, H k) := physicalFieldBarePlanarCutoffRow D β ξ K.weights G S O marks
      x.2.1 x.2.2.1 x.2.2.2 0 I
    Summable (fun x => ‖row x‖) →
    ∀ γ : Γ, (monomialBasis G.modes).coord I
      (proj ((physicalKernelGrid G A).source 0 (physicalNativeUVBulkSource O U (word γ)))) =
      ∑' k : ℕ, ∑' x : {x : H k // x.2.1.val.2 = γ}, row ⟨k,x.val⟩ := by
  subst s
  intro hp V U A proj Γ word H row hAbs
  obtain ⟨hTrans, hRelative⟩ :=
    vacuumPlanar_selectedRelativeRoots_summable_of_outerCaps Q K L M sites S.member O
      a c hρm hB hρ hδ hAct hSelectedShell hBudget hSpatial hs₁ hp hE
  obtain ⟨⟨hShell⟩, _, hPoint, _⟩ := hSelectedShell
  let ctl := SourceMergerRowBounds.ofRescaled hShell hPoint
  have hsPos : 0 < infraredScale O.shell 0 := by
    simpa only [infraredScale, pow_zero, div_one] using O.shell.dStar.property
  have hHalf : 0 < infraredScale O.shell 0 / 2 := half_pos hsPos
  have hDegree := hBudget.2.2.2.1
  apply physicalT3_uvBulkSource_eq_bareImage_of_selectedMasses Q G S O hO K hF hscale hboundary
    hsep hprofile hfast heven M₀ hM₀ hM L M sites marks I hI hEven hShell ctl white black hGram
    Lbare Mbare mBare aBare hmBare haBare hdet hlocal hmass hRootBare a c hρ hρm hB hR hAct
    hK hE rfl hs₁ hSpatial hDegree
  · intro w k α x
    exact vacuumPlanar_correctionRoots_summable_of_relativeSectorMass _ _ κ hρ hHalf hTrans
      w k α x (hRelative (fun j : Fin w.length => (w.get j).2))
  · intro k α
    exact allWord_correctionRootImages_summable_of_relativeMass _ _ hTrans
      ctl.kappa_nonneg hρ hHalf T marks α (hRelative (Prod.snd ∘ marks))
  · exact hAbs

end TiltedIsing.Impl.RG.Packet3
