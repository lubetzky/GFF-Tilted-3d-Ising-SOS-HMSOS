-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosTunedLastModeNormalization
public import TiltedIsing.Impl.Transfer.HmsosTunedLastModeBoundaryReadout
import all TiltedIsing.Impl.Transfer.HmsosTunedLastModeNormalization
import TiltedIsing.Impl.Transfer.HmsosCanonicalPressureFinite
import TiltedIsing.Impl.Transfer.InteractingWitnessFourCharacter
import TiltedIsing.Impl.RG.HmsosRgShapeCollection
import Mathlib.Tactic

/-! # Tuned zero-source bounds on the prepared sampled class -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter MeasureTheory
open scoped BigOperators

/-- The displayed dispersion is the symbol of a realized member on the
same HMSOS coefficients, weight, compensated first step and matched
parameters. Equality is on the full momentum square. -/
@[expose] def HmsosPreparedSampledDispersionAt
    [LinearOrder FieldOccurrence]
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K}
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters)
    {β : ℝ} (hb : β ∈ ((FH K hK).slice 0).betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ (FH K hK).parameterRange)
    (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup) : Prop :=
  ∃ v : W, v.val.toLiquidHoneycombWeights = w ∧
    ∃ m : LastModeSampledNormalizationMember (S.exactZero v),
      LastModeRealizedSampledMemberAt hb hξ (S.family v) MP S.s.val S.sites m ∧
      ∀ k ∈ momentumSquare, physicalDressedDispersion P k =
        physicalDressedDispersion ((S.exactZero v).physicalSetup m.param) k

/-- The normalization and absolute boundary-product clauses on the
realized class of a specified compact physical first step and `MP`.
The bulk scalar and constants precede the finite source set. -/
@[expose] def HmsosTunedZeroSourceBoundsOn
    [LinearOrder FieldOccurrence]
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K}
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ : ℝ) : Prop :=
  ∃ (Δ : ℝ → (ℝ × ℝ) → OpenDensitySimplex →
      LiquidHoneycombWeights → PhysicalDispersionSetup → ℂ)
    (cl Cu L β₀ : ℝ), 0 < cl ∧ 0 < Cu ∧ 0 ≤ L ∧ 0 < β₀ ∧
    ∀ _E : Finset CoefficientRgEdge,
      ∀ β : ℝ, β₀ ≤ β → (hb : β ∈ ((FH K hK).slice β).betaRange) →
        ∃ N : ℕ, ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
          (ρ : OpenDensitySimplex) (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup),
          HmsosPreparedSampledDispersionAt S MP hb hξ w P →
          let hξβ := coefficientRgMemSliceParameterRange (FH K hK) hξ β
          let p := hmsosTunedDressedPressure P + (Δ β ξ ρ w P).re
          HmsosTunedBulkNormalizationAt hb hξβ w N cl Cu p ∧
          (∀ (T : RGTorusShape) (hT : T ∈ ((FH K hK).slice β).tori),
            N ≤ (T.scale : ℕ) → ∀ z : Circle × Circle,
            let y := hmsosTunedBoundaryEdgePhases z
            let J := torusFirstStepConvolutionFourierJacobian T y
            let G := freeSectorCharacterGrid T (freeSectorPeriodCharacter T z)
            let V := freeSectorVolume T
            let d := Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)
            ‖rgBerezin ((FH K hK).slice β) β hb ξ hξβ T hT w y
                  (hmsosTunedBoundaryEdgePhases_zero z) (fun _ => 0) -
                J⁻¹ * (Complex.exp ((V : ℂ) * Δ β ξ ρ w P) *
                  (∏ u ∈ G, physicalDressedDispersion P (freeSectorPrincipalAngles u)))‖ ≤
              L * (coefficientRgMovingScale (max C₀ MP.Cd) (min c₀ MP.cd) β + d) * Real.exp (V * p))

set_option backward.isDefEq.respectTransparency false in
/-- Statement — Lemma 5.38 [`lem:deleted-determinant-comparison`]; eq. (5.51) [`eq:canonical-normalization-bound`]; the proof of Proposition 5.42 [`prop:interacting-central-sector`].
The prepared physical family fixes a common first step and matched
parameters. Every dispersion of a realized member at that first step
has canonical normalization and the boundary-product estimate at one
scalar. The scalar is read from a realizing member before the source set
and torus are chosen. The compact constants and cutoff precede the
member, including when several members realize the same dispersion.
The inverse Fourier Jacobian is the one of the actual edge-phase gauge.
The premises used to identify a dispersion are physical sample
membership and symbol equality. -/
theorem hmsosTunedZeroSourceBoundsOn_of_preflight
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W) (C₀ c₀ : ℝ)
    (activity : {x : ℝ // 0 < x}) (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (S : HmsosSampledNormalizationFirstStep W
      (hmsosSampledNormalizationCutoffCap hexistence hparity K hK W hW
        activity extExponent extBound hExtBound).val extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters)
    (hMP : (hmsosSampledNormalizationGuards hexistence hparity K hK W hW activity
      extExponent extBound hExtBound S).Accepts S activity MP) :
    HmsosTunedZeroSourceBoundsOn (K := K) (hK := hK) S MP C₀ c₀ := by
  classical
  let A := (FH K hK).slice 0
  obtain ⟨lo, C, Cr, Cu₀, hlo, hCr, hCu₀, hRead⟩ :=
    hmsosSampledPhysicalReadoutsFor_of_preflight hexistence hparity K hK W hW activity
      extExponent extBound hExtBound S MP hMP
  let Ready (β : ℝ) (hb : β ∈ A.betaRange) (ξ : ℝ × ℝ) (hx : ξ ∈ A.parameterRange)
      (v : W) (m : LastModeSampledNormalizationMember (S.exactZero v)) :=
    LastModeRealizedSampledMemberAt hb hx (S.family v) MP S.s.val S.sites m
  have hscale (v : W) : S.s.val ≤ (S.exactZero v).s₀.val := (congrArg Subtype.val (S.s_eq v)).ge
  have hrec (T : RGTorusShape) (hT : T ∈ A.tori) (v : W) :
      RgFourCharacterReconstruction T v.val.toLiquidHoneycombWeights := by
    let p := hmsosRgShapePeriods T hT
    exact rgFourCharacterReconstruction_of_diagonal hparity p.1 p.2.1 p.2.2
      (hmsosRgShapePeriods_lattice T hT) v.val.toLiquidHoneycombWeights
  obtain ⟨cl, Cu, hcl, hCu, hnorm⟩ :=
    lastMode_canonicalNormalization_of_sampledStoppedReadoutsFor A W hW S.exactZero
      S.s.val lo S.s.property hlo hscale S.chart_eq Ready C _
      (firstBulkRate_tendsto_zero MP.Cd MP.cd MP.cd_pos) hrec Cr Cu₀ hRead
  obtain ⟨bn, hnorm⟩ := eventually_atTop.mp hnorm
  obtain ⟨L, bp, hL, hbp, hprod⟩ :=
    hmsosTunedBoundaryProductError_of_sampledStoppedReadoutsFor K hK W hW S.exactZero
      S.s.val lo S.s.property hlo hscale S.chart_eq Ready C MP C₀ c₀ Cr Cu₀ hCr hCu₀ hRead
  let Δ (β : ℝ) (ξ : ℝ × ℝ) (_ρ : OpenDensitySimplex) (w : LiquidHoneycombWeights)
      (P : PhysicalDispersionSetup) : ℂ :=
    if hb : β ∈ A.betaRange then
      if hx : ξ ∈ (FH K hK).parameterRange then
        if h : HmsosPreparedSampledDispersionAt S MP hb hx w P then
          let m := h.choose_spec.2.choose
          lastMode_sampledBulkScalar m.chart m.interaction m.history C.ρ C.cΓ m.ultravioletScalar
        else 0
      else 0
    else 0
  refine ⟨Δ, cl, Cu, L, max bn bp, hcl, hCu, hL, hbp.trans_le (le_max_right _ _), ?_⟩
  intro _E β hβ hb
  obtain ⟨Nn, hnorm⟩ := hnorm β ((le_max_left _ _).trans hβ) hb
  obtain ⟨Np, hprod⟩ := hprod β ((le_max_right _ _).trans hβ) hb
  refine ⟨max Nn Np, ?_⟩
  intro ξ hξ ρ w P hP hξβ p
  let v := hP.choose
  let m := hP.choose_spec.2.choose
  let P₀ := (S.exactZero v).physicalSetup m.param
  have hw : v.val.toLiquidHoneycombWeights = w := hP.choose_spec.1
  have hM : Ready β hb ξ hξ v m := hP.choose_spec.2.choose_spec.1
  have hD : ∀ k ∈ momentumSquare, physicalDressedDispersion P k = physicalDressedDispersion P₀ k :=
    hP.choose_spec.2.choose_spec.2
  have hΔ : Δ β ξ ρ w P =
      lastMode_sampledBulkScalar m.chart m.interaction m.history C.ρ C.cΓ m.ultravioletScalar := by
    have hbA : β ∈ A.betaRange := hb
    simp only [Δ, dite_eq_left hbA, dite_eq_left hξ, dite_eq_left hP, m]
  have hp : hmsosTunedDressedPressure P = hmsosTunedDressedPressure P₀ := by
    unfold hmsosTunedDressedPressure
    have hm : MeasurableSet momentumSquare := measurableSet_Icc.prod measurableSet_Icc
    exact congrArg (((2 * Real.pi) ^ 2)⁻¹ * ·)
      (setIntegral_congr_fun hm (fun k hk => congrArg (fun z : ℂ => Real.log ‖z‖) (hD k hk)))
  have hExp : hmsosCanonicalBulkExponent (rgDressedFourierDispersion P₀) (Δ β ξ ρ w P) = p := by
    dsimp only [p]
    rw [hp]
    exact hmsosCanonicalBulkExponent_eq_of_tunedDispersion P₀ _ _
      (fun k _ => rgDressedFourierDispersion_projection P₀ k)
  constructor
  · intro T hT hsize
    have hn := hnorm ξ hξ v m hM T hT ((le_max_left _ _).trans hsize)
    change cl * _ ≤ _ ∧ _ ≤ Cu * _
    have hZ := congrArg (coefficientRgCanonicalPartitionSum ((FH K hK).slice β) hb hξβ T hT) hw
    rw [← hZ, tunedCanonicalPartition_eq_witnessSum, coefficientRgCanonicalVolume_eq_periodDet,
      ← hExp, hΔ]
    exact hn
  · intro T hT hsize z y J G V d
    have hG :
        (∏ u ∈ G, physicalDressedDispersion P (freeSectorPrincipalAngles u)) =
          ∏ u ∈ G, physicalDressedDispersion P₀ (freeSectorPrincipalAngles u) := by
      apply Finset.prod_congr rfl
      intro u _
      obtain ⟨h₁, h₂⟩ := freeSectorPrincipalAngles_mem u
      exact hD _ ⟨⟨h₁.1.le, h₁.2⟩, ⟨h₂.1.le, h₂.2⟩⟩
    have h := hprod ξ hξ v m hM T hT ((le_max_right _ _).trans hsize) z
    change ‖_ - J⁻¹ * (Complex.exp ((V : ℂ) * Δ β ξ ρ w P) * _)‖ ≤ _
    dsimp only [p]
    have hB := congrArg (fun t => rgBerezin ((FH K hK).slice β) β hb ξ hξβ T hT t y
      (hmsosTunedBoundaryEdgePhases_zero z) (fun _ => 0)) hw
    rw [← hB, hG, hp, hΔ]
    exact h

/-- The named HMSOS selection supplies the shared physical class for
both zero-source clauses at its realized dispersions. -/
theorem hmsosTunedZeroSourceAtRealizedDispersion_of_realizedSampledPhysicalSelection
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hRealized : HmsosRealizedSampledPhysicalSelection hexistence hparity)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W) (C₀ c₀ : ℝ) :
    ∃ (cap extExponent extBound : ℝ)
      (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
      (MP : CoefficientRgMatchedFlowParameters),
      HmsosRealizedSampledMemberFamily K hK S MP ∧
      HmsosTunedZeroSourceBoundsOn (K := K) (hK := hK) S MP C₀ c₀ := by
  obtain ⟨activity, extExponent, extBound, hExtBound, S, MP, hMP, hMember⟩ := hRealized K hK W hW
  exact ⟨_, extExponent, extBound, S, MP, hMember,
    hmsosTunedZeroSourceBoundsOn_of_preflight hexistence hparity K hK W hW C₀ c₀ activity
      extExponent extBound hExtBound S MP hMP⟩

end TiltedIsing.Impl.Transfer
