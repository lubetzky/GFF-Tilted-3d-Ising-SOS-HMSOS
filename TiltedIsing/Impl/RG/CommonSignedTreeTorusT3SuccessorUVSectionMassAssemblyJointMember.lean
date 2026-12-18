-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8PhysicalDatum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionSlottedIdentity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberActivities
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionPhysicalLongNativeAggregate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSectionReceivingContract
import Mathlib.Tactic

/-! # S-8 physical rows on the selected joint-member domain -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer
open scoped ENNReal Topology Matrix

namespace TiltedIsing.Impl.RG.Packet3

attribute [local instance] Classical.propDecidable

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))

/-- An exposed copy of the selector cap lets the reserve proof split its two components while
keeping the same and inverse producers used by the joint provider. -/
@[expose] noncomputable def uvSectionS8JointMemberScaleInverseCap
    (support floorRate : {x : ℝ // 0 < x}) : {x : ℝ // 0 < x} := by
  let epsBase : ConditionalRGDegreeParameter := ⟨1/2, by norm_num, by norm_num⟩
  let hBase := vacuumPlanar_memberScaleCaps_of_supportBound epsBase support.val
    support.property 1 one_pos
  let hInverse := vacuumPlanar_memberInverseReserves_of_supportBound support.val floorRate.val
    support.property floorRate.property
  let scaleCap := Classical.choose hBase
  have hScalePos : 0 < scaleCap := by
    rcases Classical.choose_spec hBase with
      ⟨κ, ρ, δ, Ci, Cg, Cp, Ci', Cg', Cp', hpos, -⟩
    exact hpos
  let inverseCap := Classical.choose hInverse
  have hInversePos : 0 < inverseCap := (Classical.choose_spec hInverse).1
  exact ⟨min (scaleCap / 4) inverseCap,
    lt_min (by positivity) hInversePos⟩

local instance jointMemberOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Matrix inversion is resolved at the matrix type before the result is passed to the generator
map. This rules out `Pi.instInv` on the underlying entry function. -/
@[expose] noncomputable def uvSectionS8MatrixGeneratorInverses {m : ℕ}
    (J C : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin m) ℂ :=
  ( ((1 + C * J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ),
    (((1 + J.transpose * C).transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ) )

section MatrixInverseResolution

variable {m : ℕ}

#synth Inv (Matrix (Fin m) (Fin m) ℂ)

end MatrixInverseResolution

/-- Data permitted by the joint selector, including its chosen certificate and physical frame.
The receiving radius is supplied only as `r h₀` from the finite receiving contract, and its
nonzero proof is retained. -/
structure UVSectionS8JointMemberDatum
    (F : Family)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (β : ℝ) (Nseed : ℕ) (H : ℝ)
    (floorRate Cd cd Y : ℝ)
    (planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ) where
  hSupport : 0 < support
  hFloorRate : 0 < floorRate
  ε : ConditionalRGDegreeParameter
  hεHalf : ε.val ≤ 1/2
  pressure : VacuumPacketOneOuterPressure P ε
  hScaleCap : s.val ≤ (uvSectionS8JointMemberScaleInverseCap
    ⟨support, hSupport⟩ ⟨floorRate, hFloorRate⟩).val
  hBstar : b ≤ 1
  hCd : 0 < Cd
  hcd : 0 < cd
  hY : 0 ≤ Y
  hβ : β ∈ (F.D.slice β).betaRange
  ξ : F.K
  hξ : ξ.val ∈ (F.D.slice β).parameterRange
  Q : RGCoefficientSplitCertificate (F.D.slice β) β hβ ξ.val hξ
  hQ : Q = Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ
    ξ.val (coefficientRgSlopeMemSlice F.range ξ.property β))
  i : W.weights
  y : DressedSourceParameter s.val b
  hTuned : ‖y.val‖ ≤ Y * coefficientRgMovingScale Cd cd β
  sites : ℕ ≃ HexCoord
  T : RGTorusShape
  hT : T ∈ (F.D.slice β).tori
  hTScale : Nseed ≤ T.scale
  hTShape : rgTorusShapeNorm T ≤ H
  G : CoefficientRgSampledPhysicalGrid T
  hGridUnit : IsUnitTwist G.twist
  frame : LastModeMovingCoordinates T G.twist
  hFrameFamily : frame.family = P.fast i
  hScale : (P.fast i).toSmall.s₀.val = s.val
  hStar : (P.fast i).toSmall.bStar = b
  hFrameMember : Eq.mp
    (congrArg (fun z : DressedDispersionSourceFastFamily =>
      DressedSourceParameter z.toSmall.s₀.val z.toSmall.bStar) hFrameFamily |>.trans
      (congrArg₂ DressedSourceParameter hScale hStar)) frame.member = y
  nativeSize : ℕ
  nativeIx : Fin nativeSize ≃ JetLeg × Q[T]
  V : JetKernel (movingNativeChart (P.O i y)).shell.p
  receivingExponent : ℝ
  receivingRadiusScale : ℝ
  hκ : 0 ≤ receivingExponent
  hρ : 0 < receivingRadiusScale
  hReceiverPoint : JetKernel.FiniteAt
    (PhysicalT2BulkHistory.input (movingNativeChart (P.O i y)) V 0)
      receivingExponent receivingRadiusScale
      (infraredScale (physicalNativeShellChart (movingNativeChart (P.O i y))).shell 0)
  receiverRadius :
    (h₀ : JetKernel.FiniteAt
      (PhysicalT2BulkHistory.input (movingNativeChart (P.O i y)) V 0)
        receivingExponent receivingRadiusScale
        (infraredScale (physicalNativeShellChart (movingNativeChart (P.O i y))).shell 0)) → ℝ
  hReceiverNonzero : receiverRadius hReceiverPoint ≠ 0
  /-- The joint provider's public plane-exit chart exponents, with equal halves of the working
  exponent. Producer: `physicalT3_nativeZeroSource_on_jointMember_below_caps_and_chartMass_of_uvSeed_and_matchedEndpoint`. -/
  hPlaneExponent : 0 < planeExponent
  hPlaneSpace : 0 < planeSpace
  hPlaneEqual : planeExponent = planeSpace
  hPlaneDecay : 0 < planeDecay
  hPlaneρ : 2 ≤ planeρ
  hPlaneRadius : 0 < planeRadius
  hPlaneAmplitude : 0 < planeAmplitude
  hPlaneBudgetCap : 0 < planeBudgetCap
  hPlaneRatio : 8 * (planeρ * Real.sqrt s.val / planeRadius) < 1
  /-- The retained chart cap from the same joint provider output; its chart exponent is
  `planeExponent + planeSpace`, its scale is `s`, and it is uniform in the later `Cd`, `cd`, and
  `Y` inputs. -/
  hPlaneChartMass : ∀ {Cd' cd' Y' : ℝ}, 0 < Cd' → 0 < cd' → cd' ≤ planeBudgetCap → 0 ≤ Y' →
    UVPlaneChartMassAt F.D P (planeExponent + planeSpace) planeDecay planeρ planeRadius
      planeAmplitude Cd' cd' Y'

/-- Convert the selected datum to the physical interface without choosing a new radius.
The resulting radius is the receiver contract's `r h₀`. -/
@[expose] def UVSectionS8JointMemberDatum.toPhysicalDatum
    {F : Family}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ} {Nseed : ℕ} {H : ℝ}
    {floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude
      planeBudgetCap : ℝ}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap) :
    UVSectionS8PhysicalDatum (F.D.slice β) P β :=
  { hβ := d.hβ
    ξ := d.ξ.val
    hξ := d.hξ
    Q := d.Q
    i := d.i
    y := d.y
    sites := d.sites
    T := d.T
    hT := d.hT
    G := d.G
    frame := d.frame
    hFrameFamily := d.hFrameFamily
    hScale := d.hScale
    hStar := d.hStar
    hFrameMember := d.hFrameMember
    nativeSize := d.nativeSize
    nativeIx := d.nativeIx
    receivingRadius := d.receiverRadius d.hReceiverPoint }

theorem UVSectionS8JointMemberDatum.toPhysicalDatum_receivingRadius
    {F : Family}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ} {Nseed : ℕ} {H : ℝ}
    {floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude
      planeBudgetCap : ℝ}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap) :
    (d.toPhysicalDatum).receivingRadius = d.receiverRadius d.hReceiverPoint := rfl

/-- The cap at degree parameter `1/2` also supplies the selected epsilon cap: the joint selector
uses `degreeFor = 2`, so its output satisfies `ε ≤ 1/2`. The chart shell and Fourier inverse
reserves are then the producers applied to this same member and chart. -/
theorem vacuumPlanarMemberScaleCaps_of_halfParameter
    (ε : ConditionalRGDegreeParameter) (hε : ε.val ≤ 1/2)
    {s b ρ δ Ci Cg Ci' Cg' Cp' : ℝ}
    (h : VacuumPlanarMemberScaleCaps
      (⟨1/2, by norm_num, by norm_num⟩ : ConditionalRGDegreeParameter)
      s b ρ δ Ci Cg Ci' Cg' Cp') :
    VacuumPlanarMemberScaleCaps ε s b ρ δ Ci Cg Ci' Cg' Cp' := by
  have hInv : 2 ≤ ε.val⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ ε.property.1).2
    nlinarith [hε]
  have hBaseBudget : 1 ≤ 16 / (1/2 : ℝ) := by norm_num
  have hTargetBudget : 1 ≤ 16 / ε.val := by
    apply (le_div_iff₀ ε.property.1).2
    nlinarith [hε]
  rcases h with ⟨hParameter, hScale, hDegree, hCompensator, hInverseRows, hActivities⟩
  have hInv' : (⟨1/2, by norm_num, by norm_num⟩ : ConditionalRGDegreeParameter).val⁻¹ ≤
      ε.val⁻¹ := by
    simpa using hInv
  refine ⟨hParameter, hScale, hDegree.trans hInv', hCompensator, hInverseRows, ?_⟩
  unfold VacuumPlanarSelectedNumericalBudgets at hActivities ⊢
  simp only [min_eq_left hBaseBudget] at hActivities
  simp only [min_eq_left hTargetBudget]
  exact hActivities

/-- Derive the scale, shell and Fourier-inverse reserves on the actual selected joint
member. `hScaleCap` is the cap passed to the joint selector; `pressure` is its retained outer
certificate. -/
theorem uvSectionS8JointMemberPlanarReserves
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ} {Nseed : ℕ} {H : ℝ}
    {floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude
      planeBudgetCap : ℝ}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap) :
    ∃ (κShell ρ δ Ci Cg Cp Ci' Cg' Cp' : ℝ),
      VacuumPlanarMemberScaleCaps d.ε s.val b ρ δ Ci Cg Ci' Cg' Cp' ∧
      VacuumPlanarSelectedShellBudgets (P.O d.i d.y) κShell Ci Cg Cp Ci' Cg' Cp' ∧
      VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y)
        (Cp + Cp' + floorRate / 320) := by
  let hBase := vacuumPlanar_memberScaleCaps_of_supportBound
    (⟨1/2, by norm_num, by norm_num⟩ : ConditionalRGDegreeParameter)
    support d.hSupport 1 one_pos
  let hInverse := vacuumPlanar_memberInverseReserves_of_supportBound support floorRate
    d.hSupport d.hFloorRate
  let scaleCap := Classical.choose hBase
  let inverseCap := Classical.choose hInverse
  have hScaleCap : s.val ≤ min (scaleCap / 4) inverseCap := by
    have hScaleCapMember := d.hScaleCap
    change s.val ≤ (uvSectionS8JointMemberScaleInverseCap
      ⟨support, d.hSupport⟩ ⟨floorRate, d.hFloorRate⟩).val at hScaleCapMember
    simp only [uvSectionS8JointMemberScaleInverseCap, hBase, hInverse, scaleCap, inverseCap]
      at hScaleCapMember
    exact hScaleCapMember
  rcases Classical.choose_spec hBase with
    ⟨κShell, ρ, δ, Ci, Cg, Cp, Ci', Cg', Cp', hScalePos, hScaleLe, hκShell,
      hρ, hδ, hCi, hCg, hCp, hCi', hCg', hCp', hCapsFor, hShellFor⟩
  rcases Classical.choose_spec hInverse with ⟨hInversePos, hInverseFor⟩
  have hQuarter : scaleCap / 4 ≤ scaleCap := by linarith
  have hsScale : s.val ≤ scaleCap :=
    (hScaleCap.trans (min_le_left _ _)).trans hQuarter
  have hsInverse : s.val ≤ inverseCap :=
    hScaleCap.trans (min_le_right _ _)
  let εbase : ConditionalRGDegreeParameter := ⟨1/2, by norm_num, by norm_num⟩
  have hCapsBase := hCapsFor s.val b s.property hsScale d.hBstar
  have hCaps := vacuumPlanarMemberScaleCaps_of_halfParameter d.ε d.hεHalf hCapsBase
  have hFastScale : (P.fast d.i).s₀ = s := by
    rfl
  have hFastSupport : firstStepFamilyMovingSupportConstant (P.fast d.i).source = support := by
    change firstStepFamilyMovingSupportConstant
      (kasteleynDressedDispersionSourceWith d.i.val (P.Wt d.i)) = support
    exact P.support_eq d.i
  have hShell := hShellFor (d.i.val) (P.fast d.i)
    (by rfl)
    (by rw [hFastSupport])
    (by rw [hFastScale]; exact hsScale)
    d.y (P.O d.i d.y) (P.chart d.i d.y)
  have hProductScale : firstStepFamilyMovingSupportConstant (P.fast d.i).source *
      (P.fast d.i).s₀.val ≤ P.C.scale := by
    rw [hFastSupport, hFastScale, ← P.d_eq, ← P.scale_eq]
  have hOuterMargin : VacuumPlanarMemberOuterCap P.C (16 / d.ε.val)
      d.pressure.floor := d.pressure.margin ⟨d.i⟩
  have hOuterPressure : ∀ i : W.weights, d.pressure.floor ≤ freeDimerPressure (P.K i).weights :=
    d.pressure.pressure
  have hChartFast : (P.fast d.i).source.chart = kasteleynFamilyChart d.i.val := by
    rfl
  have hCovariance : ∀ x, (P.K d.i).covariance.kernel d.y x =
      dressedSourceFastSpatialMatrixElement (P.fast d.i) d.y x := by
    intro x
    simpa only [VacuumPacketOneMember.fast] using P.covariance_eq d.i d.y x
  have hInside : P.C.scale + max ‖liquidRootPlus d.i.val‖ ‖liquidRootMinus d.i.val‖ <
      Real.pi := by
    simpa only [P.scale_eq] using P.inside d.i
  have hInvCap := hInverseFor P.C s hsInverse d.i.val (P.fast d.i) d.y (P.O d.i d.y)
    (P.K d.i) P.C.scale hChartFast hFastSupport.le hProductScale hInside hFastScale
    (P.chart d.i d.y) hCovariance d.ε κShell ρ δ Ci Cg Cp Ci' Cg'
    Cp' hκShell.le hCp.le hCp'.le hCaps hShell
  refine ⟨κShell, ρ, δ, Ci, Cg, Cp, Ci', Cg', Cp', hCaps, hShell, ?_⟩
  exact hInvCap

/-- The physical plane-exit difference on the section patch and its retained mask. -/
@[expose] noncomputable def uvSectionS8PhysicalPlaneExitAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T])
    (keepDec : DecidablePred (fun p : TorusFirstTreesPlanarInput => UVSectionKeep F d.T 0 p)) : ℂ := by
  classical
  let V := uvFieldPlanarSectionSites d.sites t.1
  let patch := uvSectionS8WindowPatch t
  let O := P.O d.i d.y
  let shellChart := physicalNativeShellChart (movingNativeChart O)
  let pairing := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
  let K₀ := physicalT3NativeUVPlanarCompensatedWindowRawMask d.Q P d.i d.y d.sites
    (uvPlanarFitsIn (vacuumPlanarWindowInputs patch))
  let kept := fun p : TorusFirstTreesPlanarInput => UVSectionKeep F d.T 0 p
  letI : DecidablePred kept := keepDec
  let Zs := (vacuumPlanarWindowInputs patch).filter kept
  let K₀Z := physicalT3NativeUVPlanarCompensatedWindowRawMask d.Q P d.i d.y d.sites
    (uvPlanarFitsIn Zs)
  let U (q : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀ q) []
  let UZ (q : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀Z q) []
  exact uvFieldPlanarTaggedImageRow d.G shellChart pairing UZ (k + 1) j -
    uvFieldPlanarTaggedImageRow d.G shellChart pairing U (k + 1) j

@[expose] noncomputable def uvSectionS8JointMemberRowsAt
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (order : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) : Fin 6 → ℂ := by
  classical
  cases order with
  | zero => exact fun _ => 0
  | succ k =>
    let Fβ := F
    let V := uvFieldPlanarSectionSites d.sites t.1
    let patch := uvSectionS8WindowPatch t
    let layout := uvSectionS8WindowLayoutOfPatch d.sites t
    let n := layout.n
    let x := layout.x
    let loc := layout.loc
    let ix : Fin (Fintype.card (JetLeg × V)) ≃ JetLeg × V := (Fintype.equivFin _).symm
    let O := P.O d.i d.y
    let shellChart := physicalNativeShellChart (movingNativeChart O)
    let pairing := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let nativeCov := physicalTorusUVEffectiveSiteCovariance d.G d.frame O (P.cut d.i)
      d.receivingRadius d.G.sites 0
    let J := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast d.i) d.y) V ix
    let sectionCov := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let A : Matrix (Fin (Fintype.card (JetLeg × V)))
        (Fin (Fintype.card (JetLeg × V))) ℂ := 1 + J.transpose * sectionCov
    let inverses := uvSectionS8MatrixGeneratorInverses J sectionCov
    let K : Matrix (Fin (Fintype.card (JetLeg × V)))
        (Fin (Fintype.card (JetLeg × V))) ℂ :=
      sectionCov * (A⁻¹ : Matrix (Fin (Fintype.card (JetLeg × V)))
        (Fin (Fintype.card (JetLeg × V))) ℂ)
    let R := firstStepGaussianLinearGeneratorMap inverses.1 inverses.2
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v =>
      (P.K d.i).covariance.kernel d.y (x u - x v)
    let B := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
      (fun u v => (Real.sqrt P.C.scale : ℂ) * (P.K d.i).externalKernel d.y (x u - v.val))
    let W₀ := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
      (fun u v => (Real.sqrt P.C.scale : ℂ)⁻¹ * (P.K d.i).externalKernel d.y (v.val - x u))
    let L := firstStepGaussianLinearGeneratorMap B W₀
    let site : Matrix (Fin n) (Fin n) ℂ :=
      fast + Matrix.of (fun u v => ∑ a, ∑ b, B u a * K a b * W₀ v b)
    let lift := uvSectionOwners d.T 0 ∘ rgBerezinCoordinateIndex d.T
    let Bₙ (j₀ : Fin (Fintype.card X[d.T])) (a : Fin n) :=
      if a = loc (whiteVertex (lift j₀)) then
        torusFirstTreesWhiteSiteGauge d.G.twist (lift j₀) else 0
    let Wₙ (j₀ : Fin (Fintype.card X[d.T])) (a : Fin n) :=
      if a = loc (blackVertex (lift j₀)) then
        torusFirstTreesBlackSiteGauge d.G.twist (lift j₀) else 0
    let f := firstStepGaussianLinearGeneratorMap Bₙ Wₙ
    let principalCov := Matrix.of fun j₀ l₀ =>
      torusFirstTreesWhiteSiteGauge d.G.twist (lift j₀) *
        site (loc (whiteVertex (lift j₀))) (loc (blackVertex (lift l₀))) *
        torusFirstTreesBlackSiteGauge d.G.twist (lift l₀)
    let receive (p : Fin (Fintype.card X[d.T]) × Fin 2) (u : JetLeg × V) :=
      (R.comp L).comp f (physicalTorusOuterWordVector p) (uvResidualSectionSlot ix u)
    let receiveSection := uvFieldSectionImageReceiving d.G shellChart V
      (by simp [V, uvFieldPlanarSectionSites]) j.2.1 j.2.2 receive
    let history := UVNativeFieldHistory d.T k
    let histories : Finset history := Finset.univ.filter fun h =>
      ∀ v, h.val.1 v ∈ uvSectionEndpoints Fβ d.T 0 patch
    let Rcut := vacuumTreeSystole d.T / 4
    let length (σ : Equiv.Perm (Fin (j.1 + 2))) (h : history) :=
      uvSectionFieldLength Fβ d.hT 0 σ h
    let xNative : Fin (j.1 + 2) → Q[d.T] := Fin.cons 0 j.2.2
    let gauge : Fin (j.1 + 2) → ℂ := Fin.cons 1 (fun i =>
      finiteVolumeBBFLegGauge Γ[d.T] (d.G.flavorTwist shellChart)
        (j.2.1 i.succ).1 (j.2.2 i))
    let receiveNative (p : Fin (Fintype.card X[d.T]) × Fin 2) (i : Fin (j.1 + 2)) :=
      uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius p
        (j.2.1 i, xNative i) / gauge i
    let nativeRow (σ : Equiv.Perm (Fin (j.1 + 2))) (h : history) :=
      uvFieldPrincipalHistoryRow Fβ β d.ξ d.hT (P.cut d.i) d.G.twist nativeCov
        receiveNative h σ
    let principalRow (σ : Equiv.Perm (Fin (j.1 + 2))) (h : history) :=
      uvFieldPrincipalHistoryRow Fβ β d.ξ d.hT (P.cut d.i) d.G.twist principalCov
        receiveSection h σ
    let changes (σ : Equiv.Perm (Fin (j.1 + 2))) (h : history) :=
      uvFieldPrincipalHistoryFirstChanges Fβ β d.ξ d.hT (P.cut d.i) d.G.twist
        nativeCov principalCov receiveNative receiveSection h σ
    let U₀ := uvNativeFieldEndpointWindow d.T t.1
    let K₀ := physicalT3NativeUVPlanarCompensatedWindowRawMask d.Q P d.i d.y d.sites
      (uvPlanarFitsIn (vacuumPlanarWindowInputs patch))
    let U (q : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀ q) []
    let kept := fun p : TorusFirstTreesPlanarInput => UVSectionKeep Fβ d.T 0 p
    let Zs := (vacuumPlanarWindowInputs patch).filter kept
    let K₀Z := physicalT3NativeUVPlanarCompensatedWindowRawMask d.Q P d.i d.y d.sites
      (uvPlanarFitsIn Zs)
    let UZ (q : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀Z q) []
    let omission := uvFieldPinAlternating d.G shellChart (fun n₀ α₀ x₀ =>
      ∑ h ∈ Finset.univ.filter (fun h : history =>
        (∀ v, h.val.1 v ∈ U₀) ∧
          ∃ v, h.val.1 v ∉ uvSectionEndpoints Fβ d.T 0 patch),
        uvNativeFieldHistoryRow Fβ β d.ξ d.hT d.G d.frame O d.nativeIx (P.cut d.i)
          d.receivingRadius h α₀ x₀) j
    let planeExit := uvSectionS8PhysicalPlaneExitAt d t k j (Classical.decPred _)
    let shortRow := ∑ σ : Equiv.Perm (Fin (j.1 + 2)), (σ.sign : ℂ) *
      ∑ h ∈ histories, if (length σ h).any (fun L => decide (L < Rcut)) then changes σ h else 0
    let longNativeRow := ∑ σ : Equiv.Perm (Fin (j.1 + 2)), (σ.sign : ℂ) *
      ∑ h ∈ histories, if (length σ h).any (fun L => decide (Rcut ≤ L)) then nativeRow σ h else 0
    let longPrincipalRow := ∑ σ : Equiv.Perm (Fin (j.1 + 2)), (σ.sign : ℂ) *
      ∑ h ∈ histories, if (length σ h).any (fun L => decide (Rcut ≤ L)) then principalRow σ h else 0
    let exceptionalRow := ∑ σ : Equiv.Perm (Fin (j.1 + 2)), (σ.sign : ℂ) *
      ∑ h ∈ histories, if (length σ h).isNone then nativeRow σ h - principalRow σ h else 0
    exact Fin.cases shortRow <| Fin.cases longNativeRow <| Fin.cases longPrincipalRow <|
      Fin.cases exceptionalRow <| Fin.cases omission <| Fin.cases planeExit Fin.elim0

/-- Package the corrected resolvent rows on one selected member datum. -/
@[expose] noncomputable def uvSectionS8JointMemberRowsOfDatum
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β)
    (keepDec : DecidablePred (fun p : TorusFirstTreesPlanarInput => UVSectionKeep F d.T 0 p)) :
    UVSectionS8PhysicalRows P Γ[d.T] where
  short := fun t k j => uvSectionS8JointMemberRowsAt d t k j 0
  /- The native history component does not depend on either Gaussian resolvent. Keeping this
 field at the explicit history-sum interface avoids reducing the full corrected row builder
 merely to select component one. Producer: the `uvSectionS8PhysicalRowsAt_longNative_eq_historySum`
 in `CommonSignedTreeTorusT3SuccessorUVSectionPhysicalLongNativeAggregate.lean`. -/
  longNative := fun t order j => match order with
    | 0 => 0
    | k + 1 => uvSectionS8PhysicalLongNativeRowAt d t k j
  longPrincipal := fun t k j => uvSectionS8JointMemberRowsAt d t k j 2
  exceptional := fun t k j => uvSectionS8JointMemberRowsAt d t k j 3
  nativeOmission := fun t k j => uvSectionS8JointMemberRowsAt d t k j 4
  planeExit := fun t k j =>
    match k with
    | 0 => 0
    | k + 1 => uvSectionS8PhysicalPlaneExitAt d t k j keepDec

/-- The joint provider's full-scale chart cap implies the positive-order S-8 plane rows on the
same member. The transfer uses the half-scale chart estimate, producing the factor-two budget and
the decay rate `planeDecay * sqrt (min (1/(144*H), F.D.cstar))`. -/
theorem uvSectionS8JointMemberPlaneExitRowsAtWindow
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (F : Family) (P : VacuumPacketOneMember W support s b)
    {Nseed : ℕ} {H floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius
      planeAmplitude planeBudgetCap : ℝ}
    (hH : 0 < H) (hShape : F.D.shapeConstant ≤ H)
    (hPlaneExponent : 0 < planeExponent) (hPlaneSpace : 0 < planeSpace)
    (hPlaneDecay : 0 < planeDecay) (hPlaneρ : 2 ≤ planeρ)
    (hPlaneRadius : 0 < planeRadius) (hPlaneAmplitude : 0 < planeAmplitude)
    (_hPlaneBudgetCap : 0 < planeBudgetCap)
    (hPlaneRatio : 8 * (planeρ * Real.sqrt s.val / planeRadius) < 1)
    (hPlaneCap : ∀ {Cd' cd' Y' : ℝ}, 0 < Cd' → 0 < cd' → cd' ≤ planeBudgetCap → 0 ≤ Y' →
      UVPlaneChartMassAt F.D P (planeExponent + planeSpace) planeDecay planeρ planeRadius
        planeAmplitude Cd' cd' Y')
    (hCd : 0 < Cd) (hcd : 0 < cd) (hcdCap : cd ≤ planeBudgetCap) (hY : 0 ≤ Y) :
    ∀ᶠ β : ℝ in Filter.atTop,
      ∀ d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y
        planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap,
      ∀ keepDec : DecidablePred
        (fun p : TorusFirstTreesPlanarInput => UVSectionKeep (F.D.slice β) d.T 0 p),
      ∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ[d.T]),
        ∀ᶠ w in 𝓕,
          ∑ q ∈ I, finiteVolumeJetChartWeight Γ[d.T] planeExponent planeρ (s.val / 2) q.2 *
              ‖(uvSectionS8JointMemberRowsOfDatum d.toPhysicalDatum
                (show DecidablePred (fun p : TorusFirstTreesPlanarInput =>
                  UVSectionKeep (F.D.slice β) d.toPhysicalDatum.T 0 p) from keepDec)).planeExit w
                (q.1 + 1) q.2‖ ≤
            (2 * (Real.exp (planeDecay * Real.sqrt s.val) *
              uvPlaneSeriesConst s.val planeRadius planeρ
                (6 * P.C.externalMass * (planeAmplitude / Cd)) Y)) *
              coefficientRgMovingScale Cd cd β *
              Real.exp (-(planeDecay *
                Real.sqrt (min (1 / (144 * H)) F.D.cstar)) *
                Real.sqrt ((d.T.scale : ℝ) * (s.val / 2))) := by
  classical
  have hκwork : 0 ≤ planeExponent + planeSpace := by positivity
  have hρnonneg : 0 ≤ planeρ := by
    exact le_trans (by norm_num) hPlaneρ
  have hTransfer := uvPlaneChartMassAt_jointMember_rootZero_halfScale
    (F := F.D) (P := P) (κwork := planeExponent + planeSpace)
    (c := planeDecay) (ρ := planeρ) (t := planeRadius) (aE := planeAmplitude)
    (cm := planeBudgetCap) (H := H) hκwork hPlaneDecay hρnonneg
    hPlaneRadius hPlaneAmplitude hPlaneRatio hH hShape hPlaneCap
  have hTransferRows := (hTransfer.2 hCd hcd hcdCap hY)
  filter_upwards [hTransferRows] with β hβRows
  intro d keepDec I
  apply Filter.Eventually.of_forall
  intro w
  let D := F.D.slice β
  let V := uvFieldPlanarSectionSites d.sites w.1
  let patch := uvSectionS8WindowPatch w
  let keep : TorusFirstTreesPlanarInput → Prop := UVSectionKeep D d.T 0
  letI : DecidablePred keep := keepDec
  let layout := uvSectionS8WindowLayoutOfPatch d.sites w
  let depth := uvSectionS8WindowDepth d.sites w
  have hV : ∀ v ∈ V, ∃ q : Fin depth, firstTreeWindowSite d.sites depth q = -v := by
    intro v hv
    have hle : d.sites.symm (-v) ≤ V.sup (fun x => d.sites.symm (-x)) :=
      Finset.le_sup (f := fun x : Pt => d.sites.symm (-x)) hv
    have hle' : d.sites.symm (-v) ≤
        (uvSectionS8WindowSites d.sites w).sup (fun x => d.sites.symm (-x)) := by
      simpa [uvSectionS8WindowSites, uvFieldPlanarSectionSites, V] using hle
    have hlt : d.sites.symm (-v) < depth := by
      simpa [depth, uvSectionS8WindowDepth, Nat.add_comm] using Nat.lt_succ_of_le hle'
    refine ⟨⟨d.sites.symm (-v), hlt⟩, ?_⟩
    · simp [firstTreeWindowSite]
  have hPlane := hβRows d.hβ d.ξ.val d.hξ d.Q d.i d.y (fun _ => (0, 0)) d.sites
    patch keep layout.loc layout.x layout.hsite V hV (T := d.T) d.hT
    (by intro _ hp; exact hp) d.G I d.hTuned
  have hExponent : (planeExponent + planeSpace) / 2 = planeExponent := by
    rw [d.hPlaneEqual]
    ring
  have hTphys : d.toPhysicalDatum.T = d.T := rfl
  have hRowsSum :
      (∑ q ∈ I, finiteVolumeJetChartWeight Γ[d.T] planeExponent planeρ (s.val / 2) q.2 *
        ‖(uvSectionS8JointMemberRowsOfDatum d.toPhysicalDatum
          (show DecidablePred (fun p : TorusFirstTreesPlanarInput =>
            UVSectionKeep (F.D.slice β) d.toPhysicalDatum.T 0 p) from keepDec)).planeExit w
          (q.1 + 1) q.2‖) =
      ∑ q ∈ I, finiteVolumeJetChartWeight Γ[d.T] planeExponent planeρ (s.val / 2) q.2 *
        ‖uvSectionS8PhysicalPlaneExitAt d.toPhysicalDatum w q.1 q.2 keepDec‖ := by
    apply Finset.sum_congr rfl
    intro q hq
    simp [uvSectionS8JointMemberRowsOfDatum, UVSectionS8JointMemberDatum.toPhysicalDatum,
      uvSectionS8PhysicalPlaneExitAt]
  calc
    _ ≤ _ := by
      rw [hRowsSum]
      simpa [hExponent, uvSectionS8PhysicalPlaneExitAt,
        UVSectionS8JointMemberDatum.toPhysicalDatum, D, V, patch, keep] using hPlane

end TiltedIsing.Impl.RG.Packet3

