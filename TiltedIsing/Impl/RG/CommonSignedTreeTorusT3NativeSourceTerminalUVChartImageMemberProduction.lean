-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartImageSelectedProduction
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneMemberMassFactorial

/-! # Shell-zero production on the selected member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal Topology

/-- The selected member supplies absolute bare-history mass for the
production equality at each relative source image and positive even exterior coordinate. -/
theorem physicalT3_uvBulkSource_eq_bareImage_of_memberCaps
    [LinearOrder FieldOccurrence] (F : Family) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support : ℝ} (hSupport : 0 < support) :
    ∃ cap > (0 : ℝ), ∀ {s₀ : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s₀ b), s₀.val ≤ cap →
    ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
    ∀ (hβ : β ∈ D.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange)
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (i : W.weights) (T : RGTorusShape) (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (hS : S.family = P.fast i),
    let z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar := hS ▸ S.member
    let O := P.O i z
    let K := P.K i
    let C := P.C
    ∀ {κ s Ci Cg Cp Ci' Cg' Cp' : ℝ}
    (heven : ∀ x, K.externalKernel z (-x) = K.externalKernel z x)
    (M₀ : ℝ) (hM₀ : 0 ≤ M₀) (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M₀)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {m : ℕ} (marks : Fin (m+1) → CoefficientRgEdge)
    (I : Finset (Fin (2*G.modes))) (hI : 2 ≤ I.card) (hEven : Even I.card)
    {u : ℝ} (white : HexCoord → CorrectGramSpace) (black : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights z (3*C.ordinaryMass) u white black)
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
    (hAct : VacuumPlanarSelectedActivitiesAt Q K L M sites z O a c κ ρ ρm B R dOrd δ T (marks 0))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L M 1 sites z) a c ≠ ⊤)
    (hE : anchoredKernelNorm (vacuumPlanarOuterOrdinaryEnvelope Q K L M sites z) a c ≠ ⊤)
    (hs : s = infraredScale O.shell 0) (hs₁ : s ≤ 1)
    (hSpatial : κ * Real.sqrt s ≤ a.val) (hδ : 0 ≤ δ)
    (hSelectedShell : VacuumPlanarSelectedShellBudgets O κ Ci Cg Cp Ci' Cg' Cp')
    (hBudget : VacuumPlanarSelectedNumericalBudgets s c.val ρ δ Ci Cg Ci' Cg' Cp'),
    let hp := physicalT2_nativeSeparated O
    let V := (movingFirstStepPhysicalInteraction Q L M K z sites a c
      (movingNativeScale O.shell.dStar) O.shell.p hp hK).toJetKernel
    let U : SourceWord → Raw := fun w => match w with
      | [] => (coefficientRgCompensatedInitialInteraction V O.shell.dStar.val z.val).value
      | f :: fs => firstStepOrderedSourceEndpoint
          (movingFirstStepBulkKernel Q K L M sites z) O.shell.p (f,fs)
    let A := movingNativeChart O
    let proj := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) 0)
    let word (γ : Fin m → rgPeriodLattice T.basis) := List.ofFn (vacuumLiftedSourceEdge T marks γ)
    let H (k : ℕ) := Σ owner : Fin (m+1) → Fin (k+1),
      Σ p : VacuumPlanarTuple T marks owner, PhysicalFieldBarePlanarHistory p.val.1 G.modes
    let row (x : Σ k, H k) := physicalFieldBarePlanarCutoffRow D β ξ K.weights G S O marks
      x.2.1 x.2.2.1 x.2.2.2 0 I
    ∀ γ : Fin m → rgPeriodLattice T.basis, (monomialBasis G.modes).coord I
      (proj ((physicalKernelGrid G A).source 0 (physicalNativeUVBulkSource O U (word γ)))) =
      ∑' k : ℕ, ∑' x : {x : H k // x.2.1.val.2 = γ}, row ⟨k,x.val⟩ := by
  obtain ⟨cap, hcap, bare⟩ :=
    physicalFieldBarePlanar_summable_of_memberCaps_at_positive_degree F W hexistence hparity hSupport
  refine ⟨cap, hcap, ?_⟩
  intro s₀ b P hs₀
  filter_upwards [bare P hs₀] with β hBare
  intro D hβ ξ hξ Q i T hT G S hS
  cases S with
  | mk V z discarded order J t scale hscale =>
    change V = P.fast i at hS
    subst V
    let S : LastModeMovingCoordinates T G.twist := ⟨P.fast i,z,discarded,order,J,t,scale,hscale⟩
    let O := P.O i z
    intro z' O' K C κ s Ci Cg Cp Ci' Cg' Cp' heven M₀ hM₀ hM L M sites m marks I hI hEven
      u white black hGram Lbare Mbare mBare aBare hmBare haBare hdet hlocal hmass hRootBare
      a c ρ hρ ρm hρm B hB R dOrd δ hR hAct hK hE hs hs₁ hSpatial hδ hSelectedShell hBudget
    have hWeight : (P.cut i).cutoff.weights = (P.K i).weights := by
      rw [P.cut_eq i, P.weight_eq i]
      rfl
    have hSource : S.family.source.chart = kasteleynFamilyChart (P.K i).weights := by
      rw [P.weight_eq i]
      rfl
    have hScale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ P.C.scale := by
      change firstStepFamilyMovingSupportConstant (P.fast i).source * s₀.val ≤ P.C.scale
      have hSupportEq : firstStepFamilyMovingSupportConstant (P.fast i).source = support := P.support_eq i
      rw [hSupportEq, P.scale_eq, P.d_eq]
    have hBoundary : 2 * P.C.scale < firstIntegrationBoundaryScale (P.K i).weights := by
      rw [P.scale_eq, P.weight_eq i]
      exact P.small i
    have hSep : 6 * P.C.scale < ‖liquidRootPlus (P.K i).weights - liquidRootMinus (P.K i).weights‖ := by
      rw [P.scale_eq, P.weight_eq i]
      exact P.sep i
    have hProfile : ∀ k, (P.K i).externalMultiplier z k =
        firstStepFamilyPeriodicExternal (P.K i).weights firstParametersProfile.toFun (2 * P.C.scale) k := by
      rw [P.weight_eq i]
      exact P.external_eq i z
    have hAbs := hBare hβ ξ hξ Q i T hT G S rfl marks 0 I
      (Finset.card_pos.mp (by omega))
    apply physicalT3_uvBulkSource_eq_bareImage_of_outerCaps_and_bareMass Q G S O (P.chart i z) (P.K i)
      hSource hScale hBoundary hSep hProfile (P.covariance_eq i z) heven M₀ hM₀ hM L M sites
      marks I hI hEven white black hGram Lbare Mbare mBare aBare hmBare haBare hdet hlocal hmass
      hRootBare a c hρ hρm hB hR hAct hK hE hs hs₁ hSpatial hδ hSelectedShell hBudget
    rw [hWeight] at hAbs
    exact hAbs

end TiltedIsing.Impl.RG.Packet3
