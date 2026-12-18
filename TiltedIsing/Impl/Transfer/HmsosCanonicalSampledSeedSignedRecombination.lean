-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledGridSeedComparison
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledWeightedSourceTails
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalCosts
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSampledReservedRoots
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletExteriorReserve
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPlanarMass
import Mathlib.Tactic

/-! # Signed UV recombination at the physical projected site coefficients -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Grassmann Lozenge RG Filter
open scoped Classical ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
/-- Combine the pinned regular estimate with the weighted exceptional
torus row and both planar tails. The planar tails and absolute series
use the very same packing, labelled summands and phase. The comparison
is signed at each output and keeps the reflected diameter weight
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem LastModeMovingCoordinates.sampledSourceSiteComparison_of_reservedPlanarTails
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange}
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (split : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (member : ι)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {r b : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hb : 0 < b) (hdeg : 2 * b / ‖r‖ ≤ 1)
    (a cD : ℝ) (hcD : 0 ≤ cD)
    {ap δp : ℝ} (hap : 0 ≤ ap) (hδp : 0 ≤ δp)
    (Cg u : ℝ) (W : HexCoord → CorrectGramSpace) (Bgram : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u W Bgram)
    (base : FirstSourceFiniteInput E → ℝ≥0∞)
    (activity : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) →
      ℝ≥0∞)
    (edge : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hsymm : ∀ u v, edge u v = edge v u)
    {η δ K cr ct cp : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hcr : 0 < cr) (hct : 0 < ct) (hcp : 0 < cp) :
    let raw (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) U :=
      hmsosMovingFirstStepSourceSummand split D L packing sites member E A U i
    let n := torusFirstStepSiteCount T
    let out := torusFirstStepImageSiteEquiv T
    let Γ := torusFirstStepModePeriodLattice T
    let V := hmsosSampledUVPlanarSiteSeed out y r (coefficientRgFirstStepSourcePart kernel A)
    let markOrbits := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let Aₜ := torusFirstStepProjectSources T E A
    let torus (i : HmsosSampledUVTorusTuple T E) U :=
      (hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
        hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT cut.cutoff.weights cut S.family
          S.member y out U (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) i
    let project (V : Finset FieldOccurrence) :=
      V.image (out.symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ hmsosSampledUVOutputVertex)
    let plane (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) U :=
      ∑' V : project ⁻¹' {U}, if V.val.card = (project V.val).card then
        hmsosSampledUVPlanarProjectionPhase out y r V.val * raw i V.val else 0
    let outputs := (Finset.univ : Finset (Finset (Fin (2 * n)))).filter (fun U => 2 ≤ U.card)
    let q := 2 * b / ‖r‖
    let support := torusFirstTreesInputSupport (T := T) (F := markOrbits)
    let marks := E.image (fun e => quotientHex (rgPeriodLattice T.basis) (torusFirstStepSourceEdge e).1)
    let leg x : ℝ≥0∞ := if x ∈ marks then 1 else 0
    let mass (i : HmsosSampledUVTorusTuple T E) :=
      (ENNReal.ofReal (((i.1 + 1 : ℕ) : ℝ) * E.card + 2) *
        firstTreePatternTupleWeight support activity edge i.2 *
        ∑ v, ∑ x ∈ support (i.2 v), leg x) / ((i.1 + 1).factorial : ℝ≥0∞)
    let regular := hmsosSampledUVRegularTorusSet T E a
    let fibre := hmsosSampledUVRegularProjection T E a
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
    let B := K * (((E.card : ℝ) / η + 2) * (δ * E.card)) + 3
    (∀ U, HasSum (fun i => raw i U) (coefficientRgFirstStepSourcePart kernel A U)) →
    4 * cp ≤ 2 * ap * a →
    4 * cp ≤ ap / Real.sqrt (6 * F.shapeConstant) →
    cD * Real.sqrt (2 * F.shapeConstant) ≤ 2 * cp →
    (δp * (hmsosSampledUVSourceSupport E).card / cp) ^ 2 ≤ (T.scale : ℝ) →
    (∀ X ∈ ({0, A} : Finset (CoefficientRgFiniteSource E)), ∀ p, coeff X p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L packing (input p)).2.2 D.weights).det ≠ 0) →
    (∀ X ∈ ({0, A} : Finset (CoefficientRgFiniteSource E)), ∀ p,
      ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member
        (firstSourceCombinedData L packing (input p)).2.2 (2 * q) (coeff X p) W Bgram) ≤ base p) →
    (∀ x, firstTreePatternSeries supportP reserve edgeP x ≤ ENNReal.ofReal δp) →
    Summable (fun i => ‖torus i ∅‖) →
    (∀ x, firstTreePatternSeries support
      (fun p => ENNReal.ofReal (Real.exp (η * (support p).card)) * activity p)
      edge x ≤ ENNReal.ofReal δ) →
    ((∑' i, ∑' U, ENNReal.ofReal (q ^ U.card * ‖raw i U‖)) ≤
        ENNReal.ofReal δp * ((hmsosSampledUVSourceSupport E).card : ℝ≥0∞) →
      ∀ i : regular, (∑ U ∈ outputs, ENNReal.ofReal (diameter U) *
      ENNReal.ofReal ‖torus i.val U - ∑' j : fibre ⁻¹' {i}, plane j.val.val.val U‖) ≤
        ENNReal.ofReal (K * rate cr) * mass i.val) →
    (∑ U ∈ outputs, ENNReal.ofReal (weight U) *
      ∑' i : ↥(regularᶜ), ENNReal.ofReal ‖torus i.val U‖) ≤ ENNReal.ofReal (rate ct) →
    0 < c ∧ (∀ U, Summable (fun i => ‖torus i U‖)) ∧
      (∑ U ∈ outputs, weight U * ‖(∑' i, torus i U) - (monomialBasis n).coord U V‖) ≤ rate c * B := by
  intro raw n out Γ V markOrbits Aₜ torus project plane outputs q support marks leg mass regular
    fibre diameter weight input coeff supportP reserve edgeP rate c B hRaw hOmit hCollide hReserve hSize
    hDet hPadded hPlanar hScalar hRoot hRegular hTorus
  have hq : 0 < q := div_pos (mul_pos (by norm_num) hb) (norm_pos_iff.mpr hr.ne')
  let B₀ := ENNReal.ofReal δp * ((hmsosSampledUVSourceSupport E).card : ℝ≥0∞)
  have hB₀ : B₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  have hMass := (hmsosSampledUVPlanarSummand_tails_le_of_reservedMass
    split hT D L packing sites member E A ap q a hap hq.le Cg u W Bgram hgram
    base (ENNReal.ofReal δp) hDet hPadded hPlanar).1
  obtain ⟨_, hO, hC⟩ := hmsosSampledUVPlanarTails_weightedMass_le_of_reservedMass
    split hT D L packing sites member E A a hap hq hcD hcp hδp hOmit hCollide hReserve hSize
    Cg u W Bgram hgram base out outputs (hmsosSampledUVPlanarProjectionPhase out y r)
    (hmsosSampledUVPlanarProjectionPhase_norm_le out y (by rwa [abs_of_pos hr]))
    hDet hPadded hPlanar
  exact S.sampledSourceSiteComparison_of_weightedFibres hT cut E A kernel raw hRaw hq hB₀ hMass
    hr hr₁ hb hdeg a cD activity edge hsymm hη hδ hK hcr hct hcp hScalar hRoot (hRegular hMass) hTorus hO hC

set_option backward.isDefEq.respectTransparency false in
/-- On the compact pressure floor, construct the regular-fibre comparison
and its reserved rooted series before recombining with the physical tail
rows. All three comparisons use the same signed packing and output weight
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPhysicalSiteComparison_of_pressureFloor_and_tailBudgets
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
    ∃ (L : ℕ+) (packing : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching)
      (K₀ Rfree ρcap : ℝ), 1 ≤ K₀ ∧ 0 < Rfree ∧ 0 < ρcap ∧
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
          hmsosMovingFirstStepSourceSummand split D L (packing cut.cutoff.weights) sites member E A U i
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
          (selectedPatchMatrix (firstSourceCombinedData L (packing cut.cutoff.weights) (input p)).2.2 D.weights).det ≠ 0) →
        (∀ X ∈ ({0, A} : Finset (CoefficientRgFiniteSource E)), ∀ p,
          ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member
            (firstSourceCombinedData L (packing cut.cutoff.weights) (input p)).2.2 (2 * q) (coeff X p) W Bgram) ≤ base p) →
        (∀ x, firstTreePatternSeries supportP reserve edgeP x ≤ ENNReal.ofReal δp) →
        Summable (fun i => ‖torus i ∅‖) →
        (∑ U ∈ outputs, ENNReal.ofReal (weight U) *
          ∑' i : ↥(regularᶜ), ENNReal.ofReal ‖torus i.val U‖) ≤ ENNReal.ofReal (rate ct) →
        0 < c ∧ (∀ U, Summable (fun i => ‖torus i U‖)) ∧
          (∑ U ∈ outputs, weight U * ‖(∑' i, torus i U) - (monomialBasis n).coord U V‖) ≤ rate c * B := by
  intro η reserve hReserve
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨L, packing, K₀, Rfree, hK₀, hRfree, hRegular⟩ :=
    hmsosSampledUVPhysicalRegularFibreMass_le_of_pressureFloor F hexistence hparity Cf
      (C₀ := C₀) (Cfast := Cfast) hp hs hs₀ hrow hcD hη hε hr.le hr₁ hrε hext
  obtain ⟨ρroot, hρroot, hBudget⟩ := lastModeUV_regularReservedRoots_of_rowMass F K₀ pressure a
    Cf.rowMass Rfree hp (ha.trans (min_le_left _ _)) Cf.rowMass_pos hRfree
  let ρcap := min ρroot (pressure / 16 - reserve)
  have hρcap : 0 < ρcap := lt_min hρroot (sub_pos.mpr hReserve)
  refine ⟨L, packing, K₀, Rfree, ρcap, hK₀, hRfree, hρcap, ?_⟩
  filter_upwards [hRegular, hBudget] with β hRegular hBudget
  intro hβ ξ hξ split T y S hT hy hfast cut hprofile hbare hPressure E A kernel ι D member sites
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
  refine S.sampledSourceSiteComparison_of_reservedPlanarTails hT cut E A kernel split D member L
    (packing cut.cutoff.weights) sites hr hr₁ hb hdeg a cD hcD hap hδp Cg u W Bgram hgram base
    activity edge hsymm hη zero_le_one hK hcr hct hcp hRaw hOmit hCollide hTailReserve hSize
    hDet hPadded hPlanar hScalar (fun x => by simpa only [ENNReal.ofReal_one] using hRoot x)
      ?_ hTorus
  intro hMass i
  have h := hRegular hβ ξ hξ split hT S.family hfast S.member cut hprofile hbare y hy D member
    hw hd hkernel hm hPressure sites E A a ρ hρ hA ha hN hPatch hInjective hE
    (div_pos (mul_pos (by norm_num) hb) (norm_pos_iff.mpr hr.ne')) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)) outputs
    (fun U hU => (Finset.mem_filter.mp hU).2) i hMass
  have hRate : -s * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant)) =
      -cr * Real.sqrt (T.scale : ℝ) := by
    rw [Real.sqrt_div (by positivity)]
    dsimp only [cr]
    ring
  simpa only [hRate] using h

end TiltedIsing.Impl.Transfer
