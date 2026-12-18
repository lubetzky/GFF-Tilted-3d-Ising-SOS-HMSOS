-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceBare
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingInitialDefect
import Mathlib.Tactic

/-! # Weighted initial difference on the sampled source chart -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

/-- The rooted ultraviolet defect bound produces the scale-zero
difference of states in the independently weighted marked chart.
The defect vector is constructed from the signed first-step
coefficients at the selected member and edge. The same marked
coordinates are used for the quadratic free state and for the
running one-source derivative (Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceCenteredInitialStates_of_rootedMass
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : TorusFirstTreesPlanarSourceEdge) {D : AdaptedInfraredCutoffData} {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hβeq : O.beta = β) {κ ρ rate B : ℝ}
    (hrate : O.movingExponent ≤ rate) (hB : 0 ≤ B)
    (hs : infraredScale D.shell 0 ≤ 1) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (hκs : κ * Real.sqrt (infraredScale D.shell 0) ≤ C.externalExponent / 4)
    (a c : {x : ℝ // 0 < x}) (ρA : NNReal) (hρA : 0 < ρA) :
    let w := movingFirstStepBulkKernel Q K L M sites q
    let b := movingFirstStepBareSingleEdge A β ξ K q L M sites E
    let bare := movingFirstStepCenteredBareSource A β ξ K q L M sites E D.shell.p
    let e := E.toFirstSourceEdge
    let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
    let s := infraredScale D.shell 0
    let weight (i : SourceRGRawSourceIndex) := (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ)
    firstBulkSourceMarkedNorm w a c ρA < ⊤ →
    torusFirstTrees_sourceRootedRawMass E (fun S => w S (Finsupp.single e 1) - b S)
      D.shell.p κ ρ s ≤ ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5 : ℝ))) →
    ∃ state free : SourceRGRawSourceSpace,
      (∀ i, free i = weight i * bare (2 * i.1 + 2) i.2.1 i.2.2) ∧
      ‖free‖ ≤ (2 * ρ) ^ 2 * ((1 + 2 * (2 / (C.externalExponent / 4) ^ 2)) *
        (Real.exp (2 * C.externalExponent) * (2 * Real.exp C.externalExponent * C.externalMass) ^ 2)) ∧
      (∀ i, state i = weight i *
        sourceRGRawOneSource (F := {e}) (sourceRGSourceFieldDifference D O.normalizedShells
          O.prescribedHistory O.initialInteraction (coefficientRgFirstStepSourceField w D.shell.p) 0)
          (fun _ => 1) (2 * i.1 + 2) i.2.1 (fun j => i.2.2 j + u)) ∧
      ‖state - free‖ ≤ (B / O.movingConstant) * O.dBeta := by
  intro w b bare e u s weight hmarked hmass
  have hs₀ : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  obtain ⟨defect, hdefect, hnorm⟩ := torusFirstTrees_sourceRootedRawCoordinate_memLp_of_mass
    E (fun S => w S (Finsupp.single e 1) - b S) D.shell.p hρ hs₀
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass)
  have hdefect' i : defect i = weight i *
      (deriv (fun t => coefficientRgFirstStepCenteredSourceField w D.shell.p e t
        (2 * i.1 + 2) i.2.1 i.2.2) 0 - bare (2 * i.1 + 2) i.2.1 i.2.2) := by
    rw [hdefect]
    have h := torusFirstTrees_sourceRootedRawCoordinate_eq_initialDefect_of_markedNorm
      E w b D.shell.p a c ρA hρA hmarked κ ρ s i
    have he := congrArg Prod.fst E.toFirstSourceEdge_projects
    change blackVertex e.1 = E.val.1 at he
    have hu : -(firstTreePlanarOccurrence E.val.1).2 = u := by
      change -(firstTreePlanarOccurrence E.val.1).2 =
        -(firstTreePlanarOccurrence (blackVertex e.1)).2
      rw [he]
    simpa only [weight, bare, movingFirstStepCenteredBareSource, b, hu] using h
  have hbound : ‖defect‖ ≤ B * Real.exp (-rate * Real.rpow β (2 / 5 : ℝ)) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hnorm.le.trans hmass)
  obtain ⟨state, free, hfree, hfreeNorm, hstate, _, hdiff⟩ :=
    hmsosSampledOneSourceCenteredInitialStates_of_defect Q K q L M sites E O
      hβeq hrate hB hs hκ hκs defect hdefect' hbound
  exact ⟨state, free, hfree, hfreeNorm, hstate, hdiff⟩

end TiltedIsing.Impl.RG
