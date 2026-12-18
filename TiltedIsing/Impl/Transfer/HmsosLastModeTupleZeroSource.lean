-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosLastModeTupleCertificate
public import TiltedIsing.Impl.Transfer.HmsosTunedLastModeZeroSource
import all TiltedIsing.Impl.Transfer.HmsosTunedLastModeNormalization
import TiltedIsing.Impl.Transfer.HmsosCanonicalPressureFinite
import TiltedIsing.Impl.Transfer.InteractingWitnessFourCharacter
import TiltedIsing.Impl.RG.HmsosRgShapeCollection
import Mathlib.Tactic

/-! # The canonical normalization and boundary-product bounds at the tuple -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter MeasureTheory
open scoped BigOperators Topology

/-- Forget the frame certificates uniformly over the admissible members. -/
theorem LastModeSampledStoppedReadoutsWithFrameFor.toReadoutsFor
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {W : Set NormalizedLiquidWeight} {F : W → DressedDispersionSourceExactZeroFamily}
    {lo : ℝ} {C : JetFlowConstants} {δ : ℝ → ℝ} {Cr Cu : ℝ}
    {Ready : ∀ (β : ℝ), β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop}
    (h : LastModeSampledStoppedReadoutsWithFrameFor D W F lo Ready C δ Cr Cu) :
    LastModeSampledStoppedReadoutsFor D W F lo Ready C δ Cr Cu := by
  filter_upwards [h] with β h
  intro hβ
  obtain ⟨N, hN⟩ := h hβ
  refine ⟨N, ?_⟩
  intro ξ hξ w M hReady
  obtain ⟨hZ, hz, hstop⟩ := hN ξ hξ w M hReady
  refine ⟨hZ, hz, ?_⟩
  intro T hT hsize y hy
  obtain ⟨S, _, hlo, _, _, _, hq, hdata⟩ := hstop T hT hsize y hy
  exact ⟨S, hlo, hq, hdata⟩

set_option backward.isDefEq.respectTransparency false in
private theorem hmsosTunedZeroSourceBoundsOn_of_framedReadouts
    [LinearOrder FieldOccurrence]
    (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W) (C₀ c₀ : ℝ)
    {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters)
    (lo : ℝ) (C : JetFlowConstants) (Cr Cu₀ : ℝ)
    (hlo : 0 < lo) (hCr : 0 ≤ Cr) (hCu₀ : 0 ≤ Cu₀)
    (hFrame : LastModeSampledStoppedReadoutsWithFrameFor ((FH K hK).slice 0) W S.exactZero lo
      (fun _ hβ _ hξ v m => LastModeRealizedSampledMemberAt hβ hξ (S.family v) MP S.s.val S.sites m)
      C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu₀) :
    HmsosTunedZeroSourceBoundsOn (K := K) (hK := hK) S MP C₀ c₀ := by
  classical
  let A := (FH K hK).slice 0
  let Ready (β : ℝ) (hb : β ∈ A.betaRange) (ξ : ℝ × ℝ) (hx : ξ ∈ A.parameterRange)
      (v : W) (m : LastModeSampledNormalizationMember (S.exactZero v)) :=
    LastModeRealizedSampledMemberAt hb hx (S.family v) MP S.s.val S.sites m
  have hRead : LastModeSampledStoppedReadoutsFor A W S.exactZero lo Ready C
      (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu₀ := hFrame.toReadoutsFor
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

/-- Statement — eq. (5.51) [`eq:canonical-normalization-bound`]; the proof of Proposition 5.42 [`prop:interacting-central-sector`].
At the joint tuple the finite readouts give the normalization and
boundary-product inequalities at one scalar. The density and native
guard are those of the tuned input. The scalar and constants precede
the finite source set, and the common size cutoff precedes the external
parameter, weight, torus and lift. The tuple certificate fixes the
calculi, the common first step and the sampled member of the displayed symbol. -/
theorem hmsosTunedLastModeZeroSource_of_tupleCertificate
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (Q : Set OpenDensitySimplex)
    (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ)
    (hcert : HmsosLastModeTupleCertificate K hK Q MP C₀ c₀ C₁) :
    ∀ W : Set NormalizedLiquidWeight, IsCompact W →
      HmsosTunedLastModeZeroSourceInputsAt K hK Q MP C₀ c₀ C₁ W := by
  obtain ⟨W, hW, extExponent, extBound, hExtBound, B, S, hs, _, hRate, hκ, hShells, hSize, hcover⟩ :=
    hcert hexistence hparity
  have hSize' : 4 * B.degreeCeiling.val * Real.sqrt S.s.val ≤ MP.c.val := by
    rw [← hs]
    exact hSize
  obtain ⟨Cr, Cu₀, hCr, hCu₀, hread⟩ :=
    hmsosSampledPhysicalReadoutsWithFrameFor_of_preflight hexistence hparity K hK W hW
      MP.c extExponent extBound hExtBound B S MP rfl hκ hShells hSize' hRate
  obtain ⟨Δ, cl, Cu, L, β₀, hcl, hCu, hL, hβ₀, hstop⟩ :=
    hmsosTunedZeroSourceBoundsOn_of_framedReadouts hparity K hK W hW C₀ c₀ S MP
      B.lo B.flow Cr Cu₀ B.lo_pos hCr hCu₀ hread
  obtain ⟨b, hcover⟩ := eventually_atTop.mp hcover
  intro W' _hW'
  refine ⟨Δ, cl, Cu, L, max β₀ b, hcl, hCu, hL, hβ₀.trans_le (le_max_left _ _), ?_⟩
  intro E β hβ hb
  obtain ⟨N, hN⟩ := hstop E β ((le_max_left _ _).trans hβ) hb
  refine ⟨N, fun ξ hξ ρ hρ w P _hw ht => ?_⟩
  exact hN ξ hξ ρ w P (hcover β ((le_max_right _ _).trans hβ) hb ξ hξ ρ hρ w P ht)

end TiltedIsing.Impl.Transfer
