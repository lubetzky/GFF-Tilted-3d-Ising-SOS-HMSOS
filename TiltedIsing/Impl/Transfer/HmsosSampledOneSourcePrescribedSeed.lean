-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosGuardedRgPorts
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialUniform
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceMember
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePrescribedRawDefect
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePlanarTransport
import TiltedIsing.Impl.Transfer.HmsosSampledAuxiliaryTori
import TiltedIsing.Impl.RG.CoefficientSplitting
import TiltedIsing.Impl.RG.CoefficientRgUniformBulkDefectRate
import Mathlib.Tactic

/-! # The centered ultraviolet seed at the prescribed first-step geometry -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Dimers Transfer
open scoped ENNReal

/-- The centered ultraviolet seed at a prescribed first-step line
exponent. The common rate uses only the compact slope data and pressure
floor. The moving classes and their cutoff enter after the rate
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceInitialAt_uniform_of_prescribedExponent
    [LinearOrder FieldOccurrence]
    (slopes : Set (ℝ × ℝ)) (hSlopes : CompactPositiveSlopes slopes)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (P₀ : ℝ) (hP₀ : 0 < P₀) :
    ∃ rate : ℝ, 0 < rate ∧
    ∀ (W : CoefficientRgCompactLiquidWeightSet)
    {C : FirstStepFamilyConstants} (F : W.weights → DressedDispersionSourceFastFamily)
    (K : ∀ i : W.weights, FirstStepFamilyData
      (DressedSourceParameter (F i).s₀.val (F i).bStar) C),
    (∀ i, (K i).weights = i.val) →
    (∀ i, 2 * C.scale < firstIntegrationBoundaryScale (K i).weights) →
    ∀ {cDeg E a₀ : ℝ}, 0 < cDeg →
    cDeg * Real.exp 1 * C.externalMass * Real.sqrt C.scale ≤ P₀ / 32 →
    CoefficientRgFirstStepSpatialUniformInputs (fun _ : W.weights => C)
      (fun i => freeDimerPressure (K i).weights) 1 P₀ C.scale C.ordinaryMass E
      a₀ C.externalMass C.rowMass →
    ∀ (sLine : ℝ), 0 < sLine → 2 * sLine ≤ C.rowExponent → 3 * sLine ≤ C.externalExponent →
      3 * sLine ≤ 1 → 6 * sLine ≤ P₀ / 16 →
    let b := sLine / 4;
      ∀ (MP : CoefficientRgMatchedFlowParameters), MP.cd ≤ rate →
      ∀ (κ ρ : ℝ), 0 ≤ κ → 0 ≤ ρ → 2 * ρ ≤ cDeg →
      ∃ Cseed : ℝ, 0 ≤ Cseed ∧
      ∀ᶠ β : ℝ in atTop, let S := (FH slopes hSlopes).slice β
      ∀ (hβ : β ∈ S.betaRange) (i : W.weights) (ξ : ℝ × ℝ) (hξ : ξ ∈ S.parameterRange)
        (Q : RGCoefficientSplitCertificate S β hβ ξ hξ)
        (q : DressedSourceParameter (F i).s₀.val (F i).bStar),
        (∀ x, (K i).covariance.kernel q x = dressedSourceFastSpatialMatrixElement (F i) q x) →
        (sourceFastSetup (F i) q).mu = kasteleynSymbol (K i).weights →
        (∀ k, (K i).externalMultiplier q k =
          firstStepFamilyPeriodicExternal (K i).weights firstParametersProfile.toFun (2 * C.scale) k) →
      ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
        (D : AdaptedInfraredCutoffData)
        (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
        O.IsMatchedFlowMember MP S β hβ ξ hξ (K i).weights →
        let s := infraredScale D.shell 0
        s ≤ 1 → κ * Real.sqrt s ≤ min b (C.externalExponent / 4) →
      ∀ e : CoefficientRgEdge,
        let w := movingFirstStepBulkKernel Q (K i) L M sites q
        let δ₀ := coefficientRgFirstStepSourceField (F := {e}) w D.shell.p
        let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
        let U₀ : SourceRGRawKernel := fun n α x => sourceRGRawOneSource
          (sourceRGSourceFieldDifference D O.normalizedShells O.prescribedHistory
            O.initialInteraction δ₀ 0) (fun _ => 1) n α (fun l => x l + u)
        Nonempty (HmsosSampledOneSourceInitialAt D κ ρ Cseed O.dBeta U₀) := by
  obtain ⟨slopes', hSlopes', ξ', hξ', hTori, hAux⟩ := hmsosI103SampledAuxiliaryTori slopes hSlopes
  let family := FH slopes hSlopes
  let aux := FH slopes' hSlopes'
  let rate := min aux.c₀ ((3 * P₀ / 32) * aux.c₀)
  have hRate : 0 < rate := lt_min aux.c₀_pos (mul_pos (by positivity) aux.c₀_pos)
  refine ⟨rate, hRate, ?_⟩
  intro W C F K hweight hsmall cDeg E a₀ hcDeg hmargin hspatial
    sLine hLine hLineRow hLineExt hLineOne hLinePressure
  choose T hT hSize using hTori
  have hTend : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by exact_mod_cast hSize n) tendsto_natCast_atTop_atTop
  obtain ⟨B, hB, hRooted⟩ :=
    coefficientRgMovingSourceRootedRawDegreeRate_uniform_of_prescribedExponent aux hparity hexistence
      W F K hweight hsmall hcDeg hmargin hspatial
      sLine hLine hLineRow hLineExt hLineOne hLinePressure
  obtain ⟨a, R, mass, hR, hMass, hMarked⟩ :=
    movingFirstStepBulkKernel_markedNorm_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K family hspatial
  obtain ⟨r, hr, hSum⟩ := coefficientRgMovingSourceDoubleSummable_uniform_of_inputs_and_externalInputs
    hexistence hparity K family hspatial
  obtain ⟨r', hr', hSum'⟩ := coefficientRgMovingSourceDoubleSummable_uniform_of_inputs_and_externalInputs
    hexistence hparity K aux hspatial
  intro b MP hMP κ ρ hκ hρ hdeg
  let bareBound := (2 * ρ) ^ 2 * ((1 + 2 * (2 / (C.externalExponent / 4) ^ 2)) *
    (Real.exp (2 * C.externalExponent) * (2 * Real.exp C.externalExponent * C.externalMass) ^ 2))
  refine ⟨max bareBound (B / MP.Cd), (div_pos hB MP.Cd_pos).le.trans (le_max_right _ _), ?_⟩
  filter_upwards [hRooted, hMarked, hSum, hSum', hAux] with β hRooted hMarked hSum hSum' hAux
  intro S hβ i ξ hξ Q q hfast hmu hprofile L M sites D O hO s hs hreserve
    e w δ₀ u U₀
  obtain ⟨hβ', hPlanar⟩ := hAux
  obtain ⟨Q'⟩ := propFermionInputCoefficientSplitting (aux.slice β) β hβ' ξ' hξ'
  let ePlanar := hmsosSampledPlanarSourceEdge e
  have hEq := hmsosSampledOneSourceRootedDefect_eq_of_planarCoefficient_eq Q Q'
    (hPlanar hβ ξ) (K i) q L M sites ePlanar hr hr'
    (hSum hβ ξ hξ Q i q L M sites {ePlanar.toFirstSourceEdge})
    (hSum' hβ' ξ' hξ' Q' i q L M sites {ePlanar.toFirstSourceEdge})
  have hs₀ : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hRaw := hRooted hβ' i ξ' hξ' Q' q hfast hmu hprofile T hT hTend L M sites ePlanar
    D.shell.p s κ ρ hs₀ hs hκ hρ hdeg (hreserve.trans (min_le_left _ _))
  rw [← hEq] at hRaw
  obtain ⟨hβeq, _, hCd, hcd, _⟩ := hO
  obtain ⟨state, free, hfree, hfreeBound, hstate, hdiff⟩ :=
    hmsosSampledOneSourceCenteredInitialStates_of_rootedMass Q (K i) q L M sites ePlanar O
      hβeq (hcd.trans_le hMP) hB.le hs hκ hρ (hreserve.trans (min_le_right _ _))
      a ⟨1, one_pos⟩ R hR ((hMarked hβ ξ hξ Q i q L M sites).trans_lt hMass) hRaw
  refine ⟨{
    bare := movingFirstStepCenteredBareSource S β ξ (K i) q L M sites ePlanar D.shell.p
    bareState := free
    state := state
    bare_coord := hfree
    bare_quadratic := movingFirstStepCenteredBareSource_eq_zero_of_ne_two S β ξ (K i) q L M sites
      ePlanar D.shell.p
    bare_bound := hfreeBound.trans (le_max_left _ _)
    state_coord := ?_
    defect := (show ‖state - free‖ ≤ (B / MP.Cd) * O.dBeta from hCd ▸ hdiff).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) O.dBeta_pos.le) }⟩
  let P (f : CoefficientRgEdge) := ∀ l : SourceRGRawSourceIndex,
    state l = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s l : ℂ) *
      sourceRGRawOneSource (F := {f}) (sourceRGSourceFieldDifference D O.normalizedShells
        O.prescribedHistory O.initialInteraction (coefficientRgFirstStepSourceField w D.shell.p) 0)
        (fun _ => 1) (2 * l.1 + 2) l.2.1
        (fun j => l.2.2 j + -(firstTreePlanarOccurrence (blackVertex f.1)).2)
  change P e
  rw [← hmsosSampledPlanarSourceEdge_label e]
  exact hstate

end TiltedIsing.Impl.RG
