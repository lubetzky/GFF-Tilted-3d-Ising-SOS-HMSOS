-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPinnedRegular
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUVPinnedCosts
import Mathlib.Tactic

/-! # Pinned positive-degree regular fibres with physical chart costs -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Lozenge RG Filter
open scoped Classical ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
/-- The pressure floor pays the determinant and labelled patch costs for the
signed regular fibres. The packing and node constants are fixed before
temperature, support, torus, twist and source (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPhysicalRegularFibreMass_le_of_pressureFloor
    [LinearOrder FieldOccurrence]
    (F : RGAdmissible (ℝ × ℝ)) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput) (Cf : FirstStepFamilyConstants)
    {pressure a₀ C₀ Cfast s η cD ε r : ℝ}
    (hp : 0 < pressure) (hs : 0 < s) (hs₀ : s ≤ a₀)
    (hrow : 2 * (s + cD) ≤ Cf.rowExponent) (hcD : 0 ≤ cD) (hη : 0 < η)
    (hε : 0 ≤ ε) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hrε : r * lastMode_ultravioletExteriorCost Cf * Real.sqrt Cf.scale ≤ ε)
    (hext : 2 * cD ≤ Cf.externalExponent) :
    let reserve := 2 * s + η + 2 * cD + 2 * ε
    ∃ (L : ℕ+) (packing : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (K₀ Rfree : ℝ),
      1 ≤ K₀ ∧ 0 < Rfree ∧
      ∀ᶠ β in atTop, ∀ (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange)
        (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
        {T : RGTorusShape} (hT : T ∈ F.tori)
        (fast : DressedDispersionSourceFastFamily)
        (hfast : LastModeMovingFastBounds fast a₀ C₀ Cfast)
        (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
        (cut : TorusFirstStepCutoff) (hprofile : cut.profile = firstParametersProfile)
        (hbare : (sourceFastSetup fast z).mu = kasteleynSymbol cut.cutoff.weights)
        (y : Fin 3 → ℂ) (hy : IsUnitTwist y)
        {ι : Type} (D : FirstStepFamilyData ι Cf) (member : ι)
        (hw : D.weights = cut.cutoff.weights) (hd : Cf.scale = cut.cutoff.d.val)
        (hkernel : ∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement fast z x)
        (hm : ∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
          cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k)
        (hPressure : pressure ≤ freeDimerPressure cut.cutoff.weights)
        (sites : ℕ ≃ HexCoord)
        (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
        (a ρ : ℝ) (hρ : 0 ≤ ρ) (hA : ‖A‖ ≤ ρ)
        (ha : a ≤ min F.cstar (18 * F.shapeConstant)⁻¹)
        (hN : 18 * F.shapeConstant < (T.scale : ℝ))
        (hReserve : reserve + ρ ≤ pressure / 16)
        (hInjective : Function.Injective (fun e : E => rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)))
        (hE : finsetDiam torusFirstStepHexNorm ((hmsosSampledUVSourceSupport E).image Prod.fst) ≤
          (T.scale : ℝ) / (12 * F.shapeConstant))
        {q₀ : ℝ} (hq₀ : 0 < q₀) {B₀ : ℝ≥0∞} (hB₀ : B₀ ≠ ⊤)
        (outputs : Finset (Finset (Fin (2 * torusFirstStepSiteCount T))))
        (houtputs : ∀ U ∈ outputs, 2 ≤ U.card)
        (i : hmsosSampledUVRegularTorusSet T E a),
        let Γ := rgPeriodLattice T.basis
        let markOrbits := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
        let w := cut.cutoff.weights
        let base := lastModeUV_regularInteractionActivity Q hT K₀ pressure a (ha.trans (min_le_left _ _))
        let activity := torusFirstTreesCombinedActivity (F := markOrbits) w y (fun _ => (ρ : ℂ))
          (fun P => ENNReal.ofReal ‖rgTorusPatternSourceMultiplier P (fun _ => (ρ : ℂ))‖ * base P)
          (ENNReal.ofReal (Rfree ^ 2))
        let Γm := torusFirstStepModePeriodLattice T
        let mode := lastModeUVModeSupportEquiv T
        let out := torusFirstStepImageSiteEquiv T
        let weight U := Real.exp (cD *
          Real.sqrt (lastModeOutputDiameter Γm (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) U))
        let support v := torusFirstTreesInputSupport (i.val.2 v)
        let edge x z := 2 * lastMode_movingVacuumSupportEdge D Γm x z
        let marks := E.image (fun e => quotientHex Γ (torusFirstStepSourceEdge e).1)
        let leg x : ℝ≥0∞ := if x ∈ marks then 1 else 0
        let κ := C₀ * (2 / η ^ 2) + 1
        let Δ := hmsosSampledUVTupleSource i.val.2 (torusFirstStepProjectSources T E A) -
          hmsosSampledUVTupleSource i.val.2 0
        let torus U := Δ * hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT w cut fast z y out U
          (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) i.val
        let project (S : Finset FieldOccurrence) :=
          S.image (out.symm ∘ quotientHex Γ ∘ hmsosSampledUVOutputVertex)
        let raw (j : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) (S : Finset FieldOccurrence) :=
          hmsosMovingFirstStepSourceSummand Q D L (packing w) sites member E A S j
        let plane U := ∑' j : (hmsosSampledUVRegularProjection T E a) ⁻¹' {i},
          ∑' S : project ⁻¹' {U}, if S.val.card = (project S.val).card then
            hmsosSampledUVPlanarProjectionPhase out y r S.val * raw j.val.val.val S.val
          else 0
        (∑' j, ∑' S, ENNReal.ofReal (q₀ ^ S.card * ‖raw j S‖)) ≤ B₀ →
        (∑ U ∈ outputs, ENNReal.ofReal (weight U) * ENNReal.ofReal ‖torus U - plane U‖) ≤
          ENNReal.ofReal (κ * Real.exp (-s * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant)))) *
            ((ENNReal.ofReal (((i.val.1 + 1 : ℕ) : ℝ) * E.card + 2) *
              firstTreePatternTupleWeight torusFirstTreesInputSupport activity
                (fun x z => edge (mode x) (mode z)) i.val.2 *
                ∑ v, ∑ x ∈ support v, leg x) / ((i.val.1 + 1).factorial : ℝ≥0∞)) := by
  intro reserve
  let c₀ := Real.sqrt (pressure / 16)
  let B := max 1 (max (3 * Cf.ordinaryMass) (3 * (Cfast + 1)) / c₀) +
    lastMode_ultravioletBoundaryCost Cf r
  have hBoundary : 0 ≤ lastMode_ultravioletBoundaryCost Cf r := by
    unfold lastMode_ultravioletBoundaryCost lastMode_ultravioletExteriorCost
    positivity [Cf.externalMass_pos, Cf.scale_pos]
  have hB : 1 ≤ B := (le_max_left _ _).trans (le_add_of_nonneg_right hBoundary)
  obtain ⟨L, packing, K₀, Rfree, hK₀, hRfree, hCost⟩ :=
    hmsosSampledUVPinnedChartCosts_of_pressureFloor F hexistence hparity pressure B reserve hp hB
  refine ⟨L, packing, K₀, Rfree, hK₀, hRfree, ?_⟩
  filter_upwards [hCost] with β hCost
  intro hβ ξ hξ Q T hT fast hfast z cut hprofile hbare y hy ι D member hw hd hkernel hm hPressure
    sites E A a ρ hρ hA ha hN hReserve hInjective hE q₀ hq₀ B₀ hB₀ outputs houtputs i
    Γ markOrbits w base activity Γm mode out weight support edge marks leg κ Δ torus project raw plane hMass
  have hc₀ : 0 < c₀ := Real.sqrt_pos.2 (by positivity)
  refine hmsosSampledUVPhysicalRegularFibreMass_le_of_pinnedChartCosts (c₀ := c₀) Q hT fast hfast z cut hprofile
    hbare y hy.1 hy.2.1 hy.2.2 D member hw hd hkernel hm L (packing w) sites E A hρ hA ha hN
    hs hs₀ hrow hcD hη hc₀ hε hr hr₁ hrε hext hE
    hq₀ hB₀ outputs houtputs activity i hMass ?_
  intro v p hi hp hSmall
  exact hCost hβ ξ hξ Q hT hN w hPressure y hy E a ρ (ha.trans (min_le_left _ _))
    hρ hReserve hInjective (i.val.2 v) p hi hp (i.property v) hSmall

end TiltedIsing.Impl.Transfer
