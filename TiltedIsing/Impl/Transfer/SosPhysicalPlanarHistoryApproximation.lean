-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryLocalKernel

/-! # Local approximation on the planar history alphabet

The finite-volume approximation uses the source total variation of the
complete quotient lists, contracted through the common embedded decoder.
The source Palm conditioning only changes the reference weight.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos.Overlap.TypeGas
open MeasureTheory
open scoped Classical ENNReal
noncomputable section

local instance approxTileDecidableEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) :=
  Classical.decEq _

private theorem gasLocalEventProbability {G : Overlap.GasTypeCarrier}
    {z : G.Carrier → NNReal} {D : Set G.Carrier} (π : Law z D) (S : Set G.Carrier)
    {T : Type} (f : Finset G.Carrier → T) (E : Set T) :
    (((lawPMF π).map (fun X => f (localTypeList S X.val.val))).toOuterMeasure E).toReal =
      expectation π (fun X => if f (localTypeList S X) ∈ E then 1 else 0) := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro X
    by_cases h : f (localTypeList S X.val.val) ∈ E
    · rw [Set.indicator_of_mem (show X ∈ _ from h)]
      simp only [h, if_true, mul_one, probability]
    · rw [Set.indicator_of_notMem (show X ∉ _ from h)]
      simp only [h, if_false, mul_zero, ENNReal.toReal_zero]
  · intro X
    by_cases h : f (localTypeList S X.val.val) ∈ E
    · rw [Set.indicator_of_mem (show X ∈ _ from h)]
      exact (lawPMF π).apply_ne_top X
    · rw [Set.indicator_of_notMem (show X ∉ _ from h)]
      exact ENNReal.zero_ne_top

private theorem localTypeVariation_codeEvent_le {G : Overlap.GasTypeCarrier}
    {z : G.Carrier → NNReal} {D H : Set G.Carrier} (π : Law z D) (ρ : Law z H)
    (S : Set G.Carrier) {T : Type} (f : Finset G.Carrier → T) (E : Set T) :
    |(((lawPMF π).map (fun X => f (localTypeList S X.val.val))).toOuterMeasure E).toReal -
      (((lawPMF ρ).map (fun X => f (localTypeList S X.val.val))).toOuterMeasure E).toReal| ≤
      (localTypeVariation π ρ S).toReal := by
  rw [gasLocalEventProbability, gasLocalEventProbability]
  have hh := le_iSup (fun E' : Set (Finset G.Carrier) => ENNReal.ofReal
    |expectation π (fun X => if localTypeList S X ∈ E' then 1 else 0) -
      expectation ρ (fun X => if localTypeList S X ∈ E' then 1 else 0)|) (f ⁻¹' E)
  have htop : localTypeVariation π ρ S ≠ ⊤ :=
    ne_of_lt ((localTypeVariation_le_switchConnection π ρ S).trans_lt ENNReal.ofReal_lt_top)
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _), Set.mem_preimage] using ENNReal.toReal_mono htop hh

local instance approxQuotientEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

section Chart
variable {n a b : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n a b β)
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.val)
    (Ω : Finset (HexVertex × HexVertex)) (hΩ : (Ω : Set _) ⊆ surfacePlaquetteImage φ.val)
    (center : DiagonalPoint) (r : ℝ) (hn : 6 * (r + 1) < (n : ℝ))
    (hb : ∀ e ∈ Ω, periodDistance true (triangleCenter e.1) center ≤ r ∧
      periodDistance true (triangleCenter e.2) center ≤ r)
    {L U : Fin 3 → ℤ} (G : PlanarHistoryBoxCopyGeometry n a b L U)
    (hbox : ∀ q ∈ {q ∈ orientedReferenceFaces (φ).val |
      SosFinitePlanarHistory.faceTile q ∈ Ω},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (hnLarge : 6 * (r + historyRadius β + 10) < (n : ℝ))
    (hβ : sosPlanarKernelThreshold ≤ β) (hβ' : sosKernelTemperatureThreshold ≤ β)
    (A : Finset HexVertex) (hA : ∀ x ∈ A, periodDistance true (triangleCenter x) center ≤ r)

local notation "codeHistory" =>
  @sosPhysicalCompleteHistoryObservation n a b β B φ hφ Ω hΩ center r hn hb L U G hbox hnLarge

include hA in
/-- Comparison of every coded event in the actual full history fiber
with the same event under the planar kernel. The error is the original
SOS locality error at this precise reference atom. -/
theorem sosPhysicalCompleteHistoryCodeKernel_error (E : Set SosPlanarHistoryObservation) :
    let A' := A.image (quotientHex (diagonalLattice n a b))
    let observe := codeHistory A'
    let P := (sosCompleteHistoryPMF B φ hφ hβ').map observe
    let K := (sosPlanarHistoryCodeKernel hβ B Ω ⟨planarHistory_reference φ hφ, hΩ⟩ A).map
      SosPlanarHistoryObservation.ofCodes
    |(P.toMeasure E).toReal - (K.toMeasure E).toReal| ≤
      (localTypeVariation (sosOverlapFullLaw B φ hφ hβ')
        (sosOverlapRestrictedLaw B φ hφ hβ'
          (sosAllowedComponentTypes B φ hφ (Ω.image (projectPeriodicTile n a b))))
        (sosObservedComponentTypes B φ hφ A')).toReal := by
  dsimp only
  let A' := A.image (quotientHex (diagonalLattice n a b))
  let S := sosObservedComponentTypes B φ hφ A'
  let observe := @sosPhysicalChartHistoryObservation n a b β B φ hφ Ω hΩ center r hn hb L U G hbox hnLarge
  let π := sosOverlapFullLaw B φ hφ hβ'
  let ρ := sosOverlapRestrictedLaw B φ hφ hβ'
    (sosAllowedComponentTypes B φ hφ (Ω.image (projectPeriodicTile n a b)))
  have hfull :
      (sosCompleteHistoryPMF B φ hφ hβ').map
          (codeHistory A') =
        (lawPMF π).map (fun X => observe (localTypeList S X.val.val)) := by
    unfold sosCompleteHistoryPMF
    rw [PMF.map_comp]
    congr 1
    funext X
    unfold Function.comp sosPhysicalCompleteHistoryObservation
    have hX := congrArg Subtype.val ((sosHistory_overlapFullEquiv B φ hφ).apply_symm_apply X)
    exact congrArg (fun F : Family (sosOverlapGasCarrier B φ hφ) =>
      observe (localTypeList S F.val)) hX
  have hrest : (lawPMF ρ).map (fun X => observe (localTypeList S X.val.val)) =
      (sosPlanarHistoryCodeKernel hβ B Ω ⟨planarHistory_reference φ hφ, hΩ⟩ A).map
        SosPlanarHistoryObservation.ofCodes := by
    rw [← sosPhysicalRestrictedHistoryChart_codeKernel B φ hφ Ω hΩ center r hn hb G hbox hnLarge hβ hβ' A,
      PMF.map_comp]
    congr 1
    funext X
    exact sosPhysicalChartHistoryObservation_local B φ hφ Ω hΩ center r hn hb G hbox hnLarge X A hA
  have hS : MeasurableSet E := MeasurableSet.of_discrete
  rw [hfull, ← hrest, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS]
  exact localTypeVariation_codeEvent_le π ρ S observe E

end Chart

end
end TiltedIsing.Impl.Transfer
end
