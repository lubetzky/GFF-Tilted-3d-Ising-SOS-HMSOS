-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosLastModeLeafProducers
public import TiltedIsing.Impl.Transfer.HmsosLeafSectorReduction
import TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import TiltedIsing.Impl.Transfer.WitnessMovingCompactScale
import Mathlib.Tactic

/-! # Witness tails from the joint tuning and sector estimates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Filter Set Topology
open scoped Classical ENNReal

noncomputable local instance witnessSectorMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- The canonical PMF and the witness ratio assign the same mass to the
exact orientation-count sector (eq. (5.55) [`eq:interacting-central-sector`]; the proof of Theorem 5.48 [`thm:interacting-witness-tail`]). -/
theorem hmsosWitnessCanonicalEventMass_eq_sectorMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T)) (counts : Fin 3 → ℕ) :
    coefficientRgPMFEventMass (coefficientRgCanonicalLaw F hβ hξ T hT w hne)
      (fun M => rgTorusPerfectMatchingOrientationCounts M = counts) =
      interactingWitnessCanonicalSectorMass (F.torusCoefficient β ξ T hT) w counts := by
  let wt := interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w
  let E (M : RGTorusPerfectEdgeMatching T) := rgTorusPerfectMatchingOrientationCounts M = counts
  have hw (M : RGTorusPerfectEdgeMatching T) : 0 ≤ wt M := by
    dsimp only [wt]
    rw [interactingWitnessCanonicalWeight_eq]
    refine mul_nonneg (F.torusWeight_positive β hβ ξ hξ T hT M).le ?_
    exact Finset.prod_nonneg fun e _ => by
      split_ifs
      · exact w.c_pos.le
      · exact w.b_pos.le
      · exact w.a_pos.le
  have hpoint (M : RGTorusPerfectEdgeMatching T) :
      (if E M then coefficientRgCanonicalLaw F hβ hξ T hT w hne M else 0) =
        ENNReal.ofReal (if E M then wt M else 0) *
          (ENNReal.ofReal (∑ M', wt M'))⁻¹ := by
    by_cases h : E M
    · rw [ite_eq_left h, ite_eq_left h, coefficientRgCanonicalLaw_apply]
      simp_rw [coefficientRgCanonicalWeight_eq_ofReal F hβ hξ T hT w]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun M _ => hw M)]
    · simp [h]
  have hE (M : RGTorusPerfectEdgeMatching T) : 0 ≤ if E M then wt M else 0 := by
    split_ifs
    · exact hw M
    · exact le_rfl
  change (∑ M, if E M then coefficientRgCanonicalLaw F hβ hξ T hT w hne M else 0).toReal = _
  simp_rw [hpoint]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun M _ => hE M), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (Finset.sum_nonneg fun M _ => hE M),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun M _ => hw M)]
  simp only [interactingWitnessCanonicalSectorMass, E, wt, tsum_fintype, div_eq_mul_inv]
  rfl

/-- At the densities of the finite winding slopes, use tuning and the
empty-source central estimate from one tuple. The compact weight
enlargement and atom constant precede temperature, and the size cutoff
precedes the diagonal torus (the proof of Theorem 5.48 [`thm:interacting-witness-tail`]). -/
theorem hmsosEnvelopeWitnessCentralAtom_of_sectorPair
    (hpair : HmsosTunedSectorPairLeaf)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ W' : CoefficientRgCompactLiquidWeightSet, W.weights ⊆ W'.weights ∧
      ∃ b β₀ : ℝ, 0 < b ∧ 0 < β₀ ∧
        ∀ β : ℝ, β₀ ≤ β → β ∈ ((FH K hK).slice β).betaRange →
          ∃ N, HmsosEnvelopeWitnessCentralAtomAt K hK β W' b N := by
  let density (θ : K) :=
    coefficientRgOpenDensityOfSlopes θ.val.1 θ.val.2 (hK.2 _ θ.property)
  have hDensity : Continuous density := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have h₁ : Continuous (fun θ : K => θ.val.1) := continuous_fst.comp continuous_subtype_val
    have h₂ : Continuous (fun θ : K => θ.val.2) := continuous_snd.comp continuous_subtype_val
    have hd : Continuous (fun θ : K => 1 + θ.val.1 + θ.val.2) :=
      (continuous_const.add h₁).add h₂
    have hn (θ : K) : 1 + θ.val.1 + θ.val.2 ≠ 0 :=
      ne_of_gt (by linarith [(hK.2 _ θ.property).1, (hK.2 _ θ.property).2])
    fin_cases i
    · exact h₁.div hd hn
    · exact h₂.div hd hn
    · exact continuous_const.div hd hn
  let Q := range density
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  have hQ : IsCompact Q := isCompact_range hDensity
  obtain ⟨MP, C₀, c₀, C₁, hC₀, hc₀, hC₁, htune, hcentral⟩ := hpair K hK Q hQ
  obtain ⟨V, hV, hcover⟩ :=
    hmsosTunedSectorCompactWeights K hK Q hQ MP C₀ c₀ C₁ hC₀ hc₀ hC₁
  let W₀ : CoefficientRgCompactLiquidWeightSet :=
    ⟨NormalizedLiquidWeight.toLiquidHoneycombWeights '' V, by
      rw [Set.image_image]
      exact witnessNormalizedLiquidWeight_coordinates_compact V hV⟩
  let W' : CoefficientRgCompactLiquidWeightSet :=
    ⟨W.weights ∪ W₀.weights, by
      rw [Set.image_union]
      exact W.coordinates_compact.union W₀.coordinates_compact⟩
  obtain ⟨βt, hβt, ht⟩ := htune
  obtain ⟨b, βc, hb, hβc, hcentral⟩ := hcentral
  obtain ⟨_, _, _, _, hsize⟩ := hcentral ∅
  obtain ⟨βw, hcover⟩ := eventually_atTop.mp hcover
  refine ⟨W', Set.subset_union_left, b, max βt (max βc βw), hb,
    hβt.trans_le (le_max_left _ _), ?_⟩
  intro β hβ hbRange
  obtain ⟨hbt, hbc, hbw⟩ : βt ≤ β ∧ βc ≤ β ∧ βw ≤ β := by
    simpa only [max_le_iff] using hβ
  obtain ⟨N, hN⟩ := hsize β hbc hbRange
  refine ⟨N, ?_⟩
  intro n Θ₁ Θ₂ hn hs hdiag T hT ξ
  let F := (FH K hK).slice β
  have hξ : ξ ∈ (FH K hK).parameterRange := rangeH K hK hs
  let ρ : OpenDensitySimplex := density ⟨ξ, hs⟩
  have hρ : ρ ∈ Q := ⟨(⟨ξ, hs⟩ : K), rfl⟩
  obtain ⟨w, P, htuned⟩ := ht β hbt hbRange ξ hξ ρ hρ
  have hw : w ∈ W'.weights := Or.inr (hcover β hbw hbRange ξ hξ ρ hρ w P htuned)
  have hL := coefficientRgSelectedDiagonalTorus_lattice F n Θ₁ Θ₂ hdiag
  have hcounts (i : Fin 3) :
      ρ.val i = (coefficientRgDiagonalCounts n Θ₁ Θ₂ i : ℝ) /
        coefficientRgCanonicalVolume T := by
    rw [coefficientRgCanonicalVolume_eq_torusArea T n Θ₁ Θ₂ hL]
    exact (coefficientRgDiagonalCount_div_volume n Θ₁ Θ₂ i).symm
  have hNT : N ≤ (T.scale : ℕ) := by
    simpa only [T, coefficientRgSelectedDiagonalTorus_scale] using hn
  obtain ⟨hne, _, _, _, hmass, _, _⟩ := hN ξ hξ T hT hNT _
    (coefficientRgDiagonalSector_nonempty n Θ₁ Θ₂ hL) ρ hρ hcounts w P htuned
  refine ⟨w, hw, ?_⟩
  rw [← hmsosWitnessCanonicalEventMass_eq_sectorMass F hbRange
    (coefficientRgMemSliceParameterRange (FH K hK) hξ β) T hT w hne]
  convert hmass using 2

/-- The witness leaf follows from its normalization and marked insertion
estimates together with the joint tuning and central-sector leaf.
Both estimates apply on the compact enlargement containing the tuned
weights, with one cutoff dominating the analytic and atom cutoffs
(the proof of Theorem 5.48 [`thm:interacting-witness-tail`]). -/
theorem hmsosEnvelopeWitnessTailLeaf_of_analyticInputs_and_sectorPair
    (hParity : HoneycombTorusParitySignInput)
    (hpair : HmsosTunedSectorPairLeaf)
    (analytic : ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
      (W : CoefficientRgCompactLiquidWeightSet),
      ∃ (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
        (C c d β₀ : ℝ), 0 < C ∧ 0 < c ∧ 0 < d ∧ 0 < β₀ ∧
        ∀ β : ℝ, β₀ ≤ β → (hb : β ∈ ((FH K hK).slice β).betaRange) →
          ∃ N, HmsosEnvelopeWitnessAnalyticAtInputs K hK hb W Dsp Δ C c d N) :
    HmsosEnvelopeWitnessTailLeaf := by
  apply hmsosEnvelopeWitnessTailLeaf_of_producerInputs hParity
  intro K hK W
  obtain ⟨W', hW, b, βb, hb, hβb, hatom⟩ :=
    hmsosEnvelopeWitnessCentralAtom_of_sectorPair hpair K hK W
  obtain ⟨Dsp, Δ, C, c, d, βa, hC, hc, hd, hβa, hdata⟩ := analytic K hK W'
  refine ⟨W', hW, Dsp, Δ, C, c, d, b, max βa βb, hC, hc, hd, hb,
    hβa.trans_le (le_max_left _ _), ?_⟩
  intro β hβ hbRange
  obtain ⟨Na, ha⟩ := hdata β ((le_max_left _ _).trans hβ) hbRange
  obtain ⟨Nb, hb⟩ := hatom β ((le_max_right _ _).trans hβ) hbRange
  refine ⟨max Na Nb, ?_⟩
  exact {
    normalization := fun ξ hξ T hT hN => ha.normalization ξ hξ T hT ((le_max_left _ _).trans hN)
    insertion := fun ξ hξ T hT hN => ha.insertion ξ hξ T hT ((le_max_left _ _).trans hN)
    centralAtom := fun n Θ₁ Θ₂ hN => hb n Θ₁ Θ₂ ((le_max_right _ _).trans hN) }

/-- Remaining inputs for the witness tail. The analytic input uses the
same dispersion and bulk scalar for the marked numerator and the
canonical denominator. The atom comes from the tuned-sector reduction. -/
structure HmsosWitnessTailFromSectorInputs : Prop where
  parity : HoneycombTorusParitySignInput
  sectorPair : HmsosTunedSectorPairLeaf
  analytic :
    ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
      (W : CoefficientRgCompactLiquidWeightSet),
      ∃ (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
        (C c d β₀ : ℝ), 0 < C ∧ 0 < c ∧ 0 < d ∧ 0 < β₀ ∧
        ∀ β : ℝ, β₀ ≤ β → (hb : β ∈ ((FH K hK).slice β).betaRange) →
          ∃ N, HmsosEnvelopeWitnessAnalyticAtInputs K hK hb W Dsp Δ C c d N

/-- Statement, Theorem 5.48 [`thm:interacting-witness-tail`].
The exact leaf fixes the compact slope and weight sets before the
uniform constants. The conditioning step enlarges the compact weight set
before choosing the analytic constants and takes one size cutoff after
temperature. The canonical and exact-sector estimates apply on the
enlarged weight set, with the same marked observable and the central atom
at the tuned weight. -/
theorem hmsosEnvelopeWitnessTailLeaf_of_sectorInputs
    (h : HmsosWitnessTailFromSectorInputs) : HmsosEnvelopeWitnessTailLeaf :=
  hmsosEnvelopeWitnessTailLeaf_of_analyticInputs_and_sectorPair h.parity h.sectorPair h.analytic

end TiltedIsing.Impl.Transfer
