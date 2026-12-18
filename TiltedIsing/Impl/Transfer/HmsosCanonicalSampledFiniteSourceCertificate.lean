-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFiniteNormalization
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledQuantitativeShellSums
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUVOriginalDisc
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFiniteExceptionalUV
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedIndependentPlanar
public import TiltedIsing.Impl.Transfer.LastModeF54SampledShellBudget

/-! # Common selection certificate for the sampled finite-source comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Grassmann Lozenge RG Filter
open scoped Classical ENNReal FirstSourceGaussianBanach

/-- The analytic bounds at the reserve weights on one actual matched
planar pairing, for every shell. -/
@[expose] def HmsosSampledWidePairingAt
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (C : JetFlowConstants) (Cpoint : ℝ) : Prop :=
  ∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j) ∧
    ∀ (l m : JetLeg × (ℤ × ℤ)),
      ‖(sourceRGPairing D g j).value l m‖ *
        jetKernelOneStepLineWeight C.κ (infraredScale D.shell j) (l.2 - m.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + m.1.2.order))

/-- Common witnesses for the finite comparison. The scale, weights, rates,
patch data and radius caps are chosen before temperature. The size functions
depend only on temperature and support. The same frame carries normalization,
the native source kernel, the E1 absolute UV orders, and the quantitative stop
with its terminal identities and E2 prefix (§5.5.2 [`sec:finite-volume-sources`]). -/
structure HmsosFiniteSourceCertificateData
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    (B : HmsosCanonicalPhysicalBulkFamily K hK W) where
  cap : ℝ
  extExponent : ℝ
  extBound : ℝ
  frame : HmsosSampledNormalizationFirstStep (pressureWeightCoordinates '' W.weights)
    cap extExponent extBound
  order : LinearOrder FieldOccurrence
  data : HmsosSampledStoppedNormalizationData
  uv : HmsosSampledFiniteUVData
  reserve : HmsosSampledFixedMarkReserve
  wideCalc : JetFlowConstants
  widePoint : {x : ℝ // 0 < x}
  wideKappa_eq : wideCalc.κ = reserve.κ.val
  wideRho_eq : wideCalc.ρ = reserve.ρ.val
  wideMarkedCap :
    (widePoint.val / wideCalc.cΓ) * reserve.dmax.val * reserve.B.val ≤ 1 / 160
  mass : {x : ℝ // 0 < x}
  bounds : LastModeSampledIncomingBounds
  uvOrderSize : ℝ → Finset CoefficientRgEdge → ℕ
  exceptional : HmsosSampledFiniteExceptionalUVData
  ρExc : {x : ℝ // 0 < x}
  ρReg : {x : ℝ // 0 < x}
  ρPlanar : {x : ℝ // 0 < x}
  regularSize : ℝ → Finset CoefficientRgEdge → ℕ
  planarSize : ℝ → Finset CoefficientRgEdge → ℕ
  seedWeight : {x : ℝ // 0 < x}
  ap : {x : ℝ // 0 < x}
  cp : {x : ℝ // 0 < x}
  regularRate : {x : ℝ // 0 < x}
  fastRadius : ℝ
  fastColumn : ℝ
  fastMass : ℝ
  planarPatchSize : ℕ+
  planarPacking : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching
  taylor : HmsosCanonicalSampledBulkTaylor B
  oneSource : HmsosCanonicalSampledBulkOneSource B
  disc : HmsosCanonicalSampledBulkDiscControl B
  fixedMark : HmsosCanonicalSampledBulkFixedMark B
  scale_eq : B.MP.s₀ = frame.s
  bStar_eq : B.MP.bStar = frame.b.val
  atFrame : ∀ β hlarge hβ ξ hξ w hw,
    let Q := B.bulk β hlarge hβ ξ hξ w hw
    Q.ord = order ∧ HmsosCanonicalSampledBulkFrameAt frame
      ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩ Q
  partition : HmsosCanonicalSampledFramePartitionBounds B frame atFrame data
  reserve_degree : (5 / 4 : ℝ) * data.C.ρ ≤ reserve.ρ.val
  reserve_winding : ∀ w cLift : ℝ, w ≤ data.C.κ / 2 → cLift ≤ w → w + cLift ≤ reserve.κ.val
  incoming : letI := order
    LastModeSampledStoppedReadoutsWithQuantitativeIncomingFor ((FH K hK).slice 0) _ frame.exactZero data.lo.val
      (fun _ hβ _ hξ v M =>
        LastModeRealizedSampledMemberAt hβ hξ (frame.family v) B.MP frame.s.val frame.sites M)
      data.C (coefficientRgMovingScale B.MP.Cd B.MP.cd) data.Cr data.Cu frame.cut B.MP.c.val
      mass.val bounds
  pressure : ∀ w ∈ pressureWeightCoordinates '' W.weights,
    data.pressure.val ≤ freeDimerPressure w.toLiquidHoneycombWeights
  exteriorCost : B.MP.c.val * lastMode_ultravioletExteriorCost frame.constants *
    Real.sqrt frame.constants.scale ≤ data.pressure.val / 128
  probe_degree : 2 * data.C.ρ * Real.sqrt frame.s.val ≤ B.MP.c.val
  probe_eq : B.MP.c.val = 1
  row_spatial : 16 * data.C.κ * Real.sqrt frame.s.val ≤ frame.constants.rowExponent
  exterior_spatial : 16 * data.C.κ * Real.sqrt frame.s.val ≤ frame.constants.externalExponent
  pressure_spatial : 384 * data.C.κ ≤ data.pressure.val
  uvFirstStep : uv.FirstStep frame
  probe_radius : ∀ E, B.r E ≤ min ρExc.val (min ρReg.val ρPlanar.val)
  seedWeight_le : seedWeight.val ≤ data.C.κ / 2
  seed_spatial :
    let D := (FH K hK).slice 0
    let cD := seedWeight.val * Real.sqrt frame.s.val
    cD * Real.sqrt (2 * D.shapeConstant) ≤ 2 * min exceptional.rate.val cp.val
  planar_decay :
    let D := (FH K hK).slice 0
    let a := min D.cstar (18 * D.shapeConstant)⁻¹
    4 * cp.val ≤ min (2 * ap.val * a) (ap.val / Real.sqrt (6 * D.shapeConstant))
  regular_ready :
    letI := order
    let D := (FH K hK).slice 0
    HmsosSampledUVRegularRadiusAt D frame.constants uv.pressure.val fastRadius fastColumn fastMass
      regularRate.val (seedWeight.val * Real.sqrt frame.s.val) 1
      (min D.cstar (18 * D.shapeConstant)⁻¹) ρReg.val
  regular_fast : ∀ v, LastModeMovingFastBounds (frame.exactZero v).toFast fastRadius fastColumn fastMass
  regular_size : ∀ β E (T : RGTorusShape), T ∈ ((FH K hK).slice β).tori →
    regularSize β E ≤ T.scale →
    let D := (FH K hK).slice β
    18 * D.shapeConstant < (T.scale : ℝ) ∧
      Function.Injective (fun e : E => rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)) ∧
      finsetDiam torusFirstStepHexNorm ((hmsosSampledUVSourceSupport E).image Prod.fst) ≤
        (T.scale : ℝ) / (12 * D.shapeConstant)
  planar_size : ∀ β E (T : RGTorusShape), planarSize β E ≤ T.scale →
    (((hmsosSampledUVSourceSupport E).card : ℝ) / cp.val) ^ 2 ≤ (T.scale : ℝ)
  point : ∀ β hlarge hβ ξ hξ w hw,
    let Q := B.bulk β hlarge hβ ξ hξ w hw
    let v : pressureWeightCoordinates '' W.weights := ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩
    let member := (atFrame β hlarge hβ ξ hξ w hw).2
    let M := member.choose
    let D := (FH K hK).slice β
    let r E := (⟨B.r E, B.r_pos E⟩ : {x : ℝ // 0 < x})
    letI := Q.ord
    HmsosCanonicalSampledBulkNativeSourceAt frame v Q member B.r ∧
      HmsosSampledNormalizationUVScalarAt hβ
        (coefficientRgMemSliceParameterRange (FH K hK) hξ β) frame v Q M r data ∧
      (∀ E, B.r E ≤ data.pressure.val / 64) ∧
      HmsosSampledFiniteUVMemberAt frame v M ∧
      (∀ E, B.r E < (reserve.radius E : ℝ)) ∧
      reserve.At Q.cutoff Q.matched.normalizedShells Q.matched.prescribedHistory
        Q.matched.initialInteraction Q.kernel ∧
      (∀ j (E : Finset CoefficientRgEdge) (a : CoefficientRgFiniteSource E), ‖a‖ ≤ B.r E →
        let δ := coefficientRgFirstStepSourceField Q.kernel Q.cutoff.shell.p (F := E)
        let f := sourceRGRunningVacuumTerm Q.cutoff Q.matched.normalizedShells
          Q.matched.prescribedHistory Q.matched.initialInteraction δ j a
        (Summable fun u => ‖f u‖) ∧
        HasSum (fun r : ℕ => ∑' u, f ⟨r, u⟩) ((Q.response.sourceFunctional E).scaleTerm j a) ∧
        (∑' u, ‖f u‖) ≤ 2 * (2 : ℝ) ^ (-(3 : ℝ) * j / 4)) ∧
      HmsosSampledFiniteUVOrdersAt (D := D) (β := β) (ξ := ξ)
        frame v M B.MP.c.val B.r (uvOrderSize β) ∧
      HmsosSampledFiniteExceptionalUVAt (D := D) (β := β) (ξ := ξ)
        frame v M 1 (fun _ => ρExc) exceptional ∧
      (let R := criticalCausalNormalization (criticalCanonicalNormalizationJet M.chart M.history.lambda)
       let Dh := criticalHalfCutoff M.chart
       let g := criticalCausalShells Dh
         (criticalMatchingShell Dh (adaptedInfraredCutoff M.chart 0) false) R.z R.Z false
       let ζ j := 1 + (R.z (j + 1) : ℂ)
       LastModeSampledF54ShellBudget M.chart g ζ D.shapeConstant data.lo.val data.C) ∧
      (∀ (E : Finset CoefficientRgEdge),
        let split := member.choose_spec.choose
        let F := frame.family v
        let L := planarPatchSize
        let packing := planarPacking F.weights
        let pad := 2 * Real.exp 1 * (1 : ℝ)
        ∃ (u : ℝ) (V : HexCoord → CorrectGramSpace) (U : CorrectGramBlackForm → CorrectGramSpace)
          (base : FirstSourceFiniteInput E → ℝ≥0∞),
          FirstStepFamilyGramRepresentation F.covariance F.weights M.param (3 * frame.constants.ordinaryMass) u V U ∧
          (∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ ρPlanar.val → ∀ x,
            hmsosSampledUVPlanarInputCoefficient split F.weights E A x ≠ 0 →
            (selectedPatchMatrix (firstSourceCombinedData L packing
              (firstSourceFiniteInputMap E x)).2.2 F.weights).det ≠ 0) ∧
          (∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ ρPlanar.val → ∀ x,
            ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope F M.param
              (firstSourceCombinedData L packing (firstSourceFiniteInputMap E x)).2.2 pad
              (hmsosSampledUVPlanarInputCoefficient split F.weights E A x) V U) ≤ base x) ∧
          ∀ x, firstTreePatternSeries (hmsosSampledUVPlanarInputSupport (E := E))
            (fun z => ENNReal.ofReal (Real.exp (ap.val * (hmsosSampledUVPlanarInputSupport z).card)) * (2 * base z))
            (fun y z => firstStepFamilyEndpointEdges F (2 * ap.val)
              (firstTreePatchVertexEquiv y) (firstTreePatchVertexEquiv z)) x ≤ 1)
  ordinary : ∃ Kord > 0, ∀ᶠ β : ℝ in atTop,
    ∀ hlarge hβ ξ hξ w hw j,
      let Q := B.bulk β hlarge hβ ξ hξ w hw
      let D := Q.cutoff
      let s := infraredScale D.shell j
      let U := sourceRGSourceFreeInput D Q.matched.normalizedShells
        Q.matched.prescribedHistory Q.matched.initialInteraction j
      U.FiniteAt reserve.κ.val reserve.ρ.val s ∧
        (U.normAt reserve.κ.val reserve.ρ.val s).toReal ≤
          Kord * coefficientRgMovingScale B.MP.Cd B.MP.cd β
  widePairing : ∀ β hlarge hβ ξ hξ w hw,
    let Q := B.bulk β hlarge hβ ξ hξ w hw
    HmsosSampledWidePairingAt Q.cutoff Q.matched.normalizedShells wideCalc widePoint.val

/-- All data needed by the finite-source comparison and its physical shell
providers, certified on a single bulk family. -/
@[expose] def HmsosFiniteSourceCertificate
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    (B : HmsosCanonicalPhysicalBulkFamily K hK W) : Prop :=
  Nonempty (HmsosFiniteSourceCertificateData B)

/-- Access the same common frame in each physical-shell input. -/
@[expose] noncomputable def HmsosFiniteSourceCertificate.data
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B) :
    HmsosFiniteSourceCertificateData B :=
  Classical.choice h

/-- Common threshold for the three positive-degree UV estimates. -/
@[expose] def HmsosFiniteSourceCertificateData.seedSize
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (C : HmsosFiniteSourceCertificateData B)
    (β : ℝ) (E : Finset CoefficientRgEdge) : ℕ :=
  max (C.exceptional.size β E) (max (C.regularSize β E) (C.planarSize β E))

/-- Physical shell estimates on the frame and stop of any certificate at
the supplied bulk family. The four conclusions are the fields of
`HmsosSampledFinitePhysicalShellSumsAt`. -/
@[expose] def HmsosSampledFiniteQuantitativeShellProvider
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    (B : HmsosCanonicalPhysicalBulkFamily K hK W) : Prop :=
  ∀ h : HmsosFiniteSourceCertificate B,
    let C := h.data
    HmsosSampledFiniteQuantitativeShellSums B C.frame C.order C.atFrame C.data C.mass.val
      C.bounds C.seedSize

end TiltedIsing.Impl.Transfer
