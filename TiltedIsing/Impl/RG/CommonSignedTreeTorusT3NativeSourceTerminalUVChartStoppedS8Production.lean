-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartImageMemberProduction

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal Topology

local instance stoppedS8ProductionOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Read the cutoff-zero production coefficient on the literal selected
frame, before identifying the production endpoint with the native trajectory. -/
theorem s8Stopped_bareImageCoordinates_of_memberScaleCap_and_productionCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (S : S8Selection F W)
    (hScale : S.s.val ≤ (physicalT3_uvBulkSource_eq_bareImage_of_memberCaps
      F W hL hP S.support.property).choose) :
    ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β),
    let O := S.P.O p.i p.y
    let K := S.P.K p.i
    ∀ {κ s Ci Cg Cp Ci' Cg' Cp' : ℝ}
    (heven : ∀ x, K.externalKernel p.y (-x) = K.externalKernel p.y x)
    (M₀ : ℝ) (hM₀ : 0 ≤ M₀) (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup p.frame.family p.frame.member) O M₀)
    {m : ℕ} (marks : Fin (m+1) → CoefficientRgEdge)
    (I : Finset (Fin (2 * p.G.modes))) (hI : 2 ≤ I.card) (hEven : Even I.card)
    {u : ℝ} (white : HexCoord → CorrectGramSpace) (black : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights p.y (3 * S.P.C.ordinaryMass) u white black)
    (Lbare : ℕ+) (Mbare : Dimers.PlaneHoneycombMatching) (mBare aBare : ℝ)
    (hmBare : 0 ≤ mBare) (haBare : 0 < aBare)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient p.cert K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch Lbare Mbare c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ j w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup p.frame.family p.frame.member) O j w)
      (volume.prod volume))
    (hmass : ∀ j w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup p.frame.family p.frame.member) O j w q‖
        ∂(volume.prod volume)) ≤ mBare)
    (hRootBare : ∀ j x, firstTreePatternSeries TorusFirstTreesPlanarInput.support
      (fun P => 2 * ∑ c, vacuumPlanarSplitActivity p.cert K.weights Lbare Mbare black u mBare aBare c P)
      (vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow p.frame.family p.frame.member O j)) x ≠ ⊤)
    (a c : {x : ℝ // 0 < x}) {ρ : ℝ} (hρ : 0 < ρ)
    {ρm : NNReal} (hρm : 0 < ρm) {B : ℝ≥0∞} (hB : B < ⊤)
    {R dOrd δ : ℝ} (hR : 0 < R)
    (hAct : VacuumPlanarSelectedActivitiesAt p.cert K S.P.packingSize (S.P.packing p.i) p.sites p.y O a c κ ρ ρm B R dOrd δ p.T (marks 0))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel p.cert K S.P.packingSize (S.P.packing p.i) 1 p.sites p.y) a c ≠ ⊤)
    (hE : anchoredKernelNorm (vacuumPlanarOuterOrdinaryEnvelope p.cert K S.P.packingSize (S.P.packing p.i) p.sites p.y) a c ≠ ⊤)
    (hs : s = infraredScale O.shell 0) (hs₁ : s ≤ 1)
    (hSpatial : κ * Real.sqrt s ≤ a.val) (hδ : 0 ≤ δ)
    (hSelectedShell : VacuumPlanarSelectedShellBudgets O κ Ci Cg Cp Ci' Cg' Cp')
    (hBudget : VacuumPlanarSelectedNumericalBudgets s c.val ρ δ Ci Cg Ci' Cg' Cp'),
    let V := (movingFirstStepPhysicalInteraction p.cert S.P.packingSize (S.P.packing p.i)
      K p.y p.sites a c (movingNativeScale O.shell.dStar) O.shell.p
      (physicalT2_nativeSeparated O) hK).toJetKernel
    let U : SourceWord → Raw := fun w => match w with
      | [] => (coefficientRgCompensatedInitialInteraction V O.shell.dStar.val p.y.val).value
      | f :: fs => firstStepOrderedSourceEndpoint
          (movingFirstStepBulkKernel p.cert K S.P.packingSize (S.P.packing p.i) p.sites p.y)
          O.shell.p (f,fs)
    let A := movingNativeChart O
    let proj := ExteriorAlgebra.map (p.G.projection (physicalNativeShellChart A) 0)
    let H k := Σ owner : Fin (m+1) → Fin (k+1),
      Σ v : VacuumPlanarTuple p.T marks owner, PhysicalFieldBarePlanarHistory v.val.1 p.G.modes
    let row k (x : H k) := physicalFieldBarePlanarCutoffRow (F.D.slice β) β p.ξ.val K.weights
      p.G p.frame O marks x.1 x.2.1 x.2.2 0 I
    ∀ γ : Fin m → rgPeriodLattice p.T.basis,
      (monomialBasis p.G.modes).coord I
        (proj ((physicalKernelGrid p.G A).source 0
          (physicalNativeUVBulkSource O U (List.ofFn (vacuumLiftedSourceEdge p.T marks γ))))) =
        ∑' k, ∑' x : {x : H k // x.2.1.val.2 = γ}, row k x.val := by
  let hMember := physicalT3_uvBulkSource_eq_bareImage_of_memberCaps F W hL hP S.support.property
  apply (hMember.choose_spec.2 S.P hScale).mono
  intro β hβ Nseed p
  obtain ⟨hβp, ξ, i, y, tuned, sites, T, hT, size, shape, G, unit, frame, hf, hy, m, ix⟩ := p
  obtain ⟨V, z, discarded, order, J, time, scale, hscale⟩ := frame
  change V = S.P.fast i at hf
  subst V
  change z = y at hy
  subst z
  let frame : LastModeMovingCoordinates T G.twist :=
    ⟨S.P.fast i, y, discarded, order, J, time, scale, hscale⟩
  have hξ := coefficientRgSlopeMemSlice F.range ξ.property β
  let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβp ξ.val hξ)
  intro O K κ s Ci Cg Cp Ci' Cg' Cp' heven M₀ hM₀ hM n marks I hI
    hEven u white black hGram Lbare Mbare mBare aBare hmBare haBare hdet hlocal hmass hRootBare
    a c ρ hρ ρm hρm B hB R dOrd δ hR hAct hK hE hs hs₁ hSpatial hδ hSelectedShell hBudget
    V U A proj H row γ
  exact hβ hβp ξ.val hξ Q i T hT G frame rfl heven M₀ hM₀ hM S.P.packingSize (S.P.packing i)
    sites marks I hI hEven white black hGram Lbare Mbare mBare aBare hmBare haBare hdet hlocal hmass
    hRootBare a c hρ hρm hB hR hAct hK hE hs hs₁ hSpatial hδ hSelectedShell hBudget γ

end TiltedIsing.Impl.RG.Packet3
