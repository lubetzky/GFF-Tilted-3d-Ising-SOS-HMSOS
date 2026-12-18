-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingTop
import TiltedIsing.Impl.Transfer.HmsosWitnessTailVacuumDegree
import Mathlib.Tactic

/-! # Choosing the members: `z`, `Dsp`, `Delta`, and the transfer of the normalization bound

Two bookkeeping lemmas of the top assembly. `packet6_top_members`: from the existence of a ready member at
every `(beta, xi : F.K, w)` (eventually in `beta`), the maps `z, Dsp, Delta` of the bundle with the
selection `hsel` of `packet6_cardAndWitness_sharedExponent_of_localizedSeed_plus`.
`packet6_top_normalization`: the restricted canonical normalization bound (`Packet6CanonicalNormalizationLowerBoundPremiseOnDiagonal`)
from the normalization bound of `packet6MovingCanonicalNormalizationOn_of_framedSeedOn` (at the frame
`B'`) and the selection, using that the bulk scalar does not depend on the degree. -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

noncomputable section

set_option backward.isDefEq.respectTransparency false in
theorem packet6_top_members (F : Family) (K : Set NormalizedLiquidWeight)
    (E : K → DressedDispersionSourceExactZeroFamily) (hbE : ∀ w, 0 ≤ (E w).bStar)
    (Ready : ∀ (β : ℝ), β ∈ (F.D.slice β).betaRange → ∀ ξ : ℝ × ℝ,
      ξ ∈ (F.D.slice β).parameterRange → ∀ w : K, LastModeSampledNormalizationMember (E w) → Prop)
    (P : JetFlowConstants)
    (hreal : ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.D.slice β).betaRange, ∀ (ξ : F.K)
      (hξ : ξ.val ∈ (F.D.slice β).parameterRange) (w : K),
      ∃ M : LastModeSampledNormalizationMember (E w), Ready β hβ ξ.val hξ w M) :
    ∃ (z : ℝ → F.K → (w : K) → DressedSourceParameter ((E w).toFast).s₀.val ((E w).toFast).bStar)
      (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ)),
      (∀ (β : ℝ) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.K) (w : K),
        Dsp β ξ w.val.toLiquidHoneycombWeights =
          rgDressedFourierDispersion (sourceFastSetup (E w).toFast (z β ⟨ξ, hξ⟩ w))) ∧
      (∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.D.slice β).betaRange, ∀ (ξ : F.K)
        (hξ : ξ.val ∈ (F.D.slice β).parameterRange) (w : K),
        ∃ M : LastModeSampledNormalizationMember (E w), Ready β hβ ξ.val hξ w M ∧
          M.param = z β ξ w ∧
          Δ β ξ.val w.val.toLiquidHoneycombWeights =
            lastMode_sampledBulkScalar M.chart M.interaction M.history P.ρ P.cΓ
              M.ultravioletScalar) := by
  let memberAt : ℝ → ℝ × ℝ → (w : K) → Option (LastModeSampledNormalizationMember (E w)) :=
    fun β ξ w =>
      if hβ : β ∈ (F.D.slice β).betaRange then
        if hξ : ξ ∈ (F.D.slice β).parameterRange then
          if h : ∃ M : LastModeSampledNormalizationMember (E w), Ready β hβ ξ hξ w M
          then some h.choose else none
        else none
      else none
  let zero0 (w : K) : DressedSourceParameter ((E w).toFast).s₀.val ((E w).toFast).bStar :=
    ⟨0, by
      have h := mul_nonneg (hbE w) (E w).s₀.property.le
      have h0 : physicalChartParameterNorm (0 : PhysicalChartParameter) = 0 := by
        simp [physicalChartParameterNorm]
      rw [h0]
      exact h⟩
  let zfun : ℝ → ℝ × ℝ → (w : K) →
      DressedSourceParameter ((E w).toFast).s₀.val ((E w).toFast).bStar :=
    fun β ξ w => match memberAt β ξ w with
      | some M => M.param
      | none => zero0 w
  let bulk : ℝ → ℝ × ℝ → (w : K) → ℂ := fun β ξ w => match memberAt β ξ w with
    | some M => lastMode_sampledBulkScalar M.chart M.interaction M.history P.ρ P.cΓ
        M.ultravioletScalar
    | none => 0
  let Dsp : RgDispersionFamily (ℝ × ℝ) := fun β ξ w' =>
    if hw : pressureWeightCoordinates w' ∈ K then
      rgDressedFourierDispersion (sourceFastSetup (E ⟨pressureWeightCoordinates w', hw⟩).toFast
        (zfun β ξ ⟨pressureWeightCoordinates w', hw⟩))
    else 0
  let Δ : RgBulkScalarFamily (ℝ × ℝ) := fun β ξ w' =>
    if hw : pressureWeightCoordinates w' ∈ K then bulk β ξ ⟨pressureWeightCoordinates w', hw⟩
    else 0
  have hw (w : K) : pressureWeightCoordinates w.val.toLiquidHoneycombWeights = w.val :=
    Subtype.ext rfl
  have hmem (w : K) : pressureWeightCoordinates w.val.toLiquidHoneycombWeights ∈ K :=
    (hw w) ▸ w.property
  have hi (w : K) : (⟨pressureWeightCoordinates w.val.toLiquidHoneycombWeights, hmem w⟩ : K) = w :=
    Subtype.ext (hw w)
  refine ⟨fun β ξ w => zfun β ξ.val w, Dsp, Δ, ?_, ?_⟩
  · intro β ξ hξ w
    simp only [Dsp, dite_eq_left (hmem w)]
    exact congrArg (fun j : K => rgDressedFourierDispersion
      (sourceFastSetup (E j).toFast (zfun β ξ j))) (hi w)
  · filter_upwards [hreal] with β hrealβ
    intro hβ ξ hξ w
    obtain ⟨M, hM⟩ := hrealβ hβ ξ hξ w
    have h : ∃ M : LastModeSampledNormalizationMember (E w), Ready β hβ ξ.val hξ w M := ⟨M, hM⟩
    have hmemAt : memberAt β ξ.val w = some h.choose := by
      simp only [memberAt, dite_eq_left hβ, dite_eq_left hξ, dite_eq_left h]
    refine ⟨h.choose, h.choose_spec, ?_, ?_⟩
    · simp only [zfun, hmemAt]
    · have h1 : Δ β ξ.val w.val.toLiquidHoneycombWeights = bulk β ξ.val w := by
        simp only [Δ, dite_eq_left (hmem w)]
        exact congrArg (fun j : K => bulk β ξ.val j) (hi w)
      rw [h1]
      simp only [bulk, hmemAt]

set_option backward.isDefEq.respectTransparency false in
theorem packet6_top_normalization (F : Family) (K : Set NormalizedLiquidWeight)
    (E : K → DressedDispersionSourceExactZeroFamily)
    (Ready : ∀ (β : ℝ), β ∈ (F.D.slice β).betaRange → ∀ ξ : ℝ × ℝ,
      ξ ∈ (F.D.slice β).parameterRange → ∀ w : K, LastModeSampledNormalizationMember (E w) → Prop)
    (P P' : JetFlowConstants) (hcΓ : P'.cΓ = P.cΓ)
    (z : ℝ → F.K → (w : K) → DressedSourceParameter ((E w).toFast).s₀.val ((E w).toFast).bStar)
    (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
    (hDsp : ∀ (β : ℝ) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.K) (w : K),
      Dsp β ξ w.val.toLiquidHoneycombWeights =
        rgDressedFourierDispersion (sourceFastSetup (E w).toFast (z β ⟨ξ, hξ⟩ w)))
    (hsel : ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.D.slice β).betaRange, ∀ (ξ : F.K)
      (hξ : ξ.val ∈ (F.D.slice β).parameterRange) (w : K),
      ∃ M : LastModeSampledNormalizationMember (E w), Ready β hβ ξ.val hξ w M ∧
        M.param = z β ξ w ∧
        Δ β ξ.val w.val.toLiquidHoneycombWeights =
          lastMode_sampledBulkScalar M.chart M.interaction M.history P.ρ P.cΓ M.ultravioletScalar)
    (Tgood : RGTorusShape → Prop) (cl cu : ℝ) (hcl : 0 < cl)
    (hnorm : ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange), ∃ N : ℕ,
      ∀ ξ (hξ : ξ ∈ (F.D.slice β).parameterRange) (w : K)
        (M : LastModeSampledNormalizationMember (E w)), Ready β hβ ξ hξ w M →
        let Dk := rgDressedFourierDispersion ((E w).physicalSetup M.param)
        let Δ' := lastMode_sampledBulkScalar M.chart M.interaction M.history
          P'.ρ P'.cΓ M.ultravioletScalar
        ∀ (T : RGTorusShape) (hT : T ∈ (F.D.slice β).tori), Tgood T → N ≤ (T.scale : ℕ) →
          let Z := ∑' Q : RGTorusPerfectEdgeMatching T,
            interactingWitnessCanonicalWeight ((F.D.slice β).torusCoefficient β ξ T hT)
              w.val.toLiquidHoneycombWeights Q
          let bulk := rgDeletedDeterminantNormalization T Dk Δ'
          cl * bulk ≤ Z ∧ Z ≤ cu * bulk) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ β : ℝ in atTop,
      let D := F.D.slice β
      ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
        ∀ (ξ : ℝ × ℝ), ξ ∈ F.K →
          ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ (T.scale : ℕ) → Tgood T → ∀ w ∈ K,
            c₂ * rgDeletedDeterminantNormalization T
                (Dsp β ξ w.toLiquidHoneycombWeights) (Δ β ξ w.toLiquidHoneycombWeights) ≤
              ∑' Q : RGTorusPerfectEdgeMatching T,
                interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT)
                  w.toLiquidHoneycombWeights Q := by
  refine ⟨cl, hcl, ?_⟩
  filter_upwards [hnorm, hsel] with β hnβ hselβ
  dsimp only
  intro hβ
  obtain ⟨N, hN⟩ := hnβ hβ
  refine ⟨N, ?_⟩
  intro ξ hξK T hT hNT hdiag w hw
  have hξ : ξ ∈ (F.D.slice β).parameterRange :=
    (F.D.parameterRange_eq β).symm ▸ F.range hξK
  obtain ⟨M, hReady, hMz, hMΔ⟩ := hselβ hβ ⟨ξ, hξK⟩ hξ ⟨w, hw⟩
  have h := (hN ξ hξ ⟨w, hw⟩ M hReady T hT hdiag hNT).1
  have hscalar : lastMode_sampledBulkScalar M.chart M.interaction M.history P'.ρ P'.cΓ
      M.ultravioletScalar = lastMode_sampledBulkScalar M.chart M.interaction M.history P.ρ P.cΓ
        M.ultravioletScalar := by
    rw [hcΓ]
    exact lastMode_sampledBulkScalar_eq_of_degree _ _ _
      (zero_lt_one.trans_le P'.rho_ge_one) (zero_lt_one.trans_le P.rho_ge_one) _ _
  rw [hDsp β ξ hξK ⟨w, hw⟩, ← hMz, hMΔ]
  rw [hscalar] at h
  exact h

end

end TiltedIsing.Impl.RG.Weak51

