-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedSignedRecombination
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalCosts
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUVPinnedCosts
import Mathlib.Tactic

/-! # Regular ultraviolet fibres with independently reserved planar tails -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Grassmann Lozenge RG Filter
open scoped Classical ENNReal Topology FirstSourceGaussianBanach

/-- The signed regular-fibre comparison and planar tail assembly at a fixed
radius. The compact constants precede the physical member and torus. -/
@[expose] def HmsosSampledUVRegularRadiusAt
    [LinearOrder FieldOccurrence] (F : RGAdmissible (ℝ × ℝ)) (Cf : FirstStepFamilyConstants)
    (pressure a₀ C₀ Cfast s cD r a ρcap : ℝ) : Prop :=
  let η := pressure / 64
    ∀ᶠ β in atTop, ∀ (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange)
      (split : RGCoefficientSplitCertificate F β hβ ξ hξ)
        {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
        (hT : T ∈ F.tori) (hy : IsUnitTwist y)
        (hfast : LastModeMovingFastBounds S.family a₀ C₀ Cfast)
        (cut : TorusFirstStepCutoff) (hprofile : cut.profile = firstParametersProfile)
        (hbare : (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights)
        (hPressure : pressure ≤ freeDimerPressure cut.cutoff.weights)
        (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
        (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
        (Lplanar : ℕ+) (planarPacking : Dimers.PlaneHoneycombMatching)
        {ι : Type} (D : FirstStepFamilyData ι Cf) (member : ι) (sites : ℕ ≃ HexCoord)
        (hw : D.weights = cut.cutoff.weights) (hd : Cf.scale = cut.cutoff.d.val)
        (hkernel : ∀ x, D.covariance.kernel member x =
          dressedSourceFastSpatialMatrixElement S.family S.member x)
        (hm : ∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
          cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k)
        (ρ : ℝ) (hρ : 0 ≤ ρ) (hρcap : ρ ≤ ρcap) (hA : ‖A‖ ≤ ρ)
        (hN : 18 * F.shapeConstant < (T.scale : ℝ))
        (hInjective : Function.Injective (fun e : E => rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)))
        (hE : finsetDiam torusFirstStepHexNorm ((hmsosSampledUVSourceSupport E).image Prod.fst) ≤
          (T.scale : ℝ) / (12 * F.shapeConstant))
        {b : ℝ} (hb : 0 < b) (hdeg : 2 * b / ‖r‖ ≤ 1)
        {ap δp : ℝ} (hap : 0 ≤ ap) (hδp : 0 ≤ δp)
        (Cg u : ℝ) (W : HexCoord → CorrectGramSpace) (Bgram : CorrectGramBlackForm → CorrectGramSpace)
        (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u W Bgram)
        (base : FirstSourceFiniteInput E → ℝ≥0∞)
        {ct cp : ℝ} (hct : 0 < ct) (hcp : 0 < cp),
        let raw (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) U :=
          hmsosMovingFirstStepSourceSummand split D Lplanar planarPacking sites member E A U i
        let n := torusFirstStepSiteCount T
        let out := torusFirstStepImageSiteEquiv T
        let Γ := torusFirstStepModePeriodLattice T
        let V := hmsosSampledUVPlanarSiteSeed out y r (coefficientRgFirstStepSourcePart kernel A)
        let Aₜ := torusFirstStepProjectSources T E A
        let torus (i : HmsosSampledUVTorusTuple T E) U :=
          (hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
            hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT cut.cutoff.weights cut S.family
              S.member y out U (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) i
        let outputs := (Finset.univ : Finset (Finset (Fin (2 * n)))).filter (fun U => 2 ≤ U.card)
        let q := 2 * b / ‖r‖
        let K := C₀ * (2 / η ^ 2) + 1
        let cr := s / Real.sqrt (24 * F.shapeConstant)
        let regular := hmsosSampledUVRegularTorusSet T E a
        let diameter U := Real.exp (cD * Real.sqrt
          (lastModeOutputDiameter Γ (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) U))
        let weight U := q ^ U.card * diameter U
        let input := firstSourceFiniteInputMap E
        let coeff := hmsosSampledUVPlanarInputCoefficient split D.weights E
        let supportP := hmsosSampledUVPlanarInputSupport (E := E)
        let reserve p := ENNReal.ofReal (Real.exp (ap * (supportP p).card)) * (2 * base p)
        let edgeP x z := firstStepFamilyEndpointEdges D (2 * ap)
          (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv z)
        let rate c := Real.exp (-c * Real.sqrt (T.scale : ℝ))
        let c := min cr (min ct cp)
        let B := K * (((E.card : ℝ) / η + 2) * (1 * (E.card : ℝ))) + 3
        (∀ U, HasSum (fun i => raw i U) (coefficientRgFirstStepSourcePart kernel A U)) →
        4 * cp ≤ 2 * ap * a →
        4 * cp ≤ ap / Real.sqrt (6 * F.shapeConstant) →
        cD * Real.sqrt (2 * F.shapeConstant) ≤ 2 * cp →
        (δp * (hmsosSampledUVSourceSupport E).card / cp) ^ 2 ≤ (T.scale : ℝ) →
        (∀ X ∈ ({0, A} : Finset (CoefficientRgFiniteSource E)), ∀ p, coeff X p ≠ 0 →
          (selectedPatchMatrix (firstSourceCombinedData Lplanar planarPacking (input p)).2.2 D.weights).det ≠ 0) →
        (∀ X ∈ ({0, A} : Finset (CoefficientRgFiniteSource E)), ∀ p,
          ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member
            (firstSourceCombinedData Lplanar planarPacking (input p)).2.2 (2 * q) (coeff X p) W Bgram) ≤ base p) →
        (∀ x, firstTreePatternSeries supportP reserve edgeP x ≤ ENNReal.ofReal δp) →
        Summable (fun i => ‖torus i ∅‖) →
        (∑ U ∈ outputs, ENNReal.ofReal (weight U) *
          ∑' i : ↥(regularᶜ), ENNReal.ofReal ‖torus i.val U‖) ≤ ENNReal.ofReal (rate ct) →
        0 < c ∧ (∀ U, Summable (fun i => ‖torus i U‖)) ∧
          (∑ U ∈ outputs, weight U * ‖(∑' i, torus i U) - (monomialBasis n).coord U V‖) ≤ rate c * B

set_option backward.isDefEq.respectTransparency false in
/-- On the compact pressure floor, construct the regular-fibre comparison
and its reserved rooted series. The planar tail uses its own packing.
Termwise packing independence gives the same signed planar row in the
regular comparison and in both tails
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPhysicalSiteComparison_of_pressureFloor_and_planarReserve
    [LinearOrder FieldOccurrence]
    (F : RGAdmissible (ℝ × ℝ)) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput) (Cf : FirstStepFamilyConstants)
    {pressure a₀ C₀ Cfast s cD ε r : ℝ} (hp : 0 < pressure)
    (hs : 0 < s) (hs₀ : s ≤ a₀) (hrow : 2 * (s + cD) ≤ Cf.rowExponent)
    (hcD : 0 ≤ cD) (hε : 0 ≤ ε) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hrε : r * lastMode_ultravioletExteriorCost Cf * Real.sqrt Cf.scale ≤ ε)
    (hext : 2 * cD ≤ Cf.externalExponent)
    (a : ℝ) (ha : a ≤ min F.cstar (18 * F.shapeConstant)⁻¹) :
    let η := pressure / 64
    let reserve := 2 * s + η + 2 * cD + 2 * ε
    reserve < pressure / 16 →
    ∃ (ρcap : ℝ), 0 < ρcap ∧
    HmsosSampledUVRegularRadiusAt F Cf pressure a₀ C₀ Cfast s cD r a ρcap := by
  intro η reserve hReserve
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨L, packing, K₀, Rfree, hK₀, hRfree, hRegular⟩ :=
    hmsosSampledUVPhysicalRegularFibreMass_le_of_pressureFloor F hexistence hparity Cf
      (C₀ := C₀) (Cfast := Cfast) hp hs hs₀ hrow hcD hη hε hr.le hr₁ hrε hext
  obtain ⟨ρroot, hρroot, hBudget⟩ := lastModeUV_regularReservedRoots_of_rowMass F K₀ pressure a
    Cf.rowMass Rfree hp (ha.trans (min_le_left _ _)) Cf.rowMass_pos hRfree
  let ρcap := min ρroot (pressure / 16 - reserve)
  have hρcap : 0 < ρcap := lt_min hρroot (sub_pos.mpr hReserve)
  refine ⟨ρcap, hρcap, ?_⟩
  unfold HmsosSampledUVRegularRadiusAt
  filter_upwards [hRegular, hBudget] with β hRegular hBudget
  intro hβ ξ hξ split T y S hT hy hfast cut hprofile hbare hPressure E A kernel Lplanar planarPacking ι D member sites
    hw hd hkernel hm ρ hρ hρSmall hA hN hInjective hE b hb hdeg ap δp hap hδp Cg u W Bgram hgram
    base ct cp hct hcp raw n out Γ V Aₜ torus outputs q K cr regular diameter weight input coeff supportP reserveP edgeP rate c B hRaw hOmit
    hCollide hTailReserve hSize hDet hPadded hPlanar hScalar hTorus
  let mode := lastModeUVModeSupportEquiv T
  let edge x z := 2 * lastMode_movingVacuumSupportEdge D Γ (mode x) (mode z)
  let markOrbits := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let baseT := lastModeUV_regularInteractionActivity split hT K₀ pressure a
    (ha.trans (min_le_left _ _))
  let activity := torusFirstTreesCombinedActivity (F := markOrbits) cut.cutoff.weights y
    (fun _ => (ρ : ℂ))
    (fun P => ENNReal.ofReal ‖rgTorusPatternSourceMultiplier P (fun _ => (ρ : ℂ))‖ * baseT P)
    (ENNReal.ofReal (Rfree ^ 2))
  have hsymm x z : edge x z = edge z x :=
    congrArg (2 * ·) ((lastMode_movingVacuumSupportEdge_bounds D Γ).1 (mode x) (mode z))
  have hK : 0 ≤ K := by dsimp only [K]; positivity [hfast.column_pos]
  have hcr : 0 < cr := div_pos hs (by positivity [F.shapeConstant_pos])
  have hUnit : ∀ i, ‖y i‖ = 1 :=
    fun i => by fin_cases i
                · simp [hy.1]
                · exact hy.2.1
                · exact hy.2.2
  have hRoot := hBudget hβ ξ hξ split T hT markOrbits cut.cutoff.weights y hUnit ρ hρ
    (hρSmall.trans (min_le_left _ _)) D le_rfl
  have hPatch : reserve + ρ ≤ pressure / 16 := by
    have h := hρSmall.trans (min_le_right ρroot (pressure / 16 - reserve))
    linarith only [h]
  refine S.sampledSourceSiteComparison_of_reservedPlanarTails hT cut E A kernel split D member Lplanar
    planarPacking sites hr hr₁ hb hdeg a cD hcD hap hδp Cg u W Bgram hgram base
    activity edge hsymm hη zero_le_one hK hcr hct hcp hRaw hOmit hCollide hTailReserve hSize
    hDet hPadded hPlanar hScalar (fun x => by simpa only [ENNReal.ofReal_one] using hRoot x)
      ?_ hTorus
  intro hMass i
  have hPacking (j : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) (U : Finset FieldOccurrence) :
      hmsosMovingFirstStepSourceSummand split D L (packing cut.cutoff.weights) sites member E A U j =
        raw j U :=
    congrFun (hmsosMovingFirstStepSourceSummand_packing_independent split D Lplanar L planarPacking
      (packing cut.cutoff.weights) sites member E A U) j
  have hMassRegular : (∑' j : FirstTreeInputTupleIndex (FirstSourceFiniteInput E), ∑' U,
      ENNReal.ofReal (q ^ U.card *
        ‖hmsosMovingFirstStepSourceSummand split D L (packing cut.cutoff.weights) sites member E A U j‖)) ≤
      ENNReal.ofReal δp * ((hmsosSampledUVSourceSupport E).card : ℝ≥0∞) := by
    simpa only [hPacking] using hMass
  have h := hRegular hβ ξ hξ split hT S.family hfast S.member cut hprofile hbare y hy D member
    hw hd hkernel hm hPressure sites E A a ρ hρ hA ha hN hPatch hInjective hE
    (div_pos (mul_pos (by norm_num) hb) (norm_pos_iff.mpr hr.ne')) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)) outputs
    (fun U hU => (Finset.mem_filter.mp hU).2) i hMassRegular
  have hRate : -s * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant)) =
      -cr * Real.sqrt (T.scale : ℝ) := by
    rw [Real.sqrt_div (by positivity)]
    dsimp only [cr]
    ring
  simpa only [hRate, hPacking] using h

end TiltedIsing.Impl.Transfer
