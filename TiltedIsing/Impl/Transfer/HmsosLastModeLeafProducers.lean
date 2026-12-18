-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalPressure
public import TiltedIsing.Impl.Transfer.InteractingWitnessTailPinned
public import TiltedIsing.Impl.Transfer.InteractingWitnessTailPmfBridge
public import TiltedIsing.Impl.Transfer.LastModeCanonicalNormalization
import TiltedIsing.Impl.RG.CoefficientRgSectorCanonicalResponse
import TiltedIsing.Impl.RG.CoefficientRgSectorMovingCylinder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgSectorLaw
import Mathlib.Tactic

/-! # Last-mode producer inputs for the HMSOS law and witness leaves -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Filter Set Topology
open scoped Classical

noncomputable section

local instance (T : RGTorusShape) : Fintype (RGTorusPerfectEdgeMatching T) :=
  Fintype.ofFinite _

/-- Proof inputs at one HMSOS weight. The cylinder criterion and the
finite-source estimate use the same bulk response. The latter is the
unnormalized error at the scale of the deleted determinant, the proof of Theorem 5.39 [`thm:canonical-local-limit`]. The positive denominator has its own lower bound. -/
structure HmsosCanonicalLawFiniteVolumeInputs
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
    (ν : StationaryErgodicLozengeLaw) (response : CoefficientRgBulkSourceResponseData ν)
    (D : FourierTorus → ℂ) (Δ : ℂ) (c : ℝ)
    (rE CE : Finset CoefficientRgEdge → ℝ) (Ncan : Finset CoefficientRgEdge → ℕ) : Prop where
  canonical : CoefficientRgCanonicalInfiniteVolumeLaw F hβ hξ w ν
  denominator :
    ∀ T (hT : T ∈ F.tori), Ncan ∅ ≤ (T.scale : ℕ) →
      c * rgDeletedDeterminantNormalization T D Δ ≤
        ∑' M : RGTorusPerfectEdgeMatching T,
          interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w M
  sourceDifference :
    ∀ E : Finset CoefficientRgEdge, ∀ T (hT : T ∈ F.tori),
      Ncan E ≤ (T.scale : ℕ) →
      ∀ (hne : Nonempty (RGTorusPerfectEdgeMatching T))
        (A : CoefficientRgFiniteSource E), ‖A‖ ≤ rE E →
        let Z := ∑' M : RGTorusPerfectEdgeMatching T,
          interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w M
        ‖(Z : ℂ) * (coefficientRgCanonicalSourceMgf F hβ hξ T hT w hne E A -
          Complex.exp ((response.sourceFunctional E).limit A))‖ ≤
            CE E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) * rgDeletedDeterminantNormalization T D Δ

/-- Compact-uniform proof inputs for the law leaf, Theorem 5.39 [`thm:canonical-local-limit`]. The bulk response bounds precede temperature. Both the
empty-source and finite-source size cutoffs precede the weight and the
torus sequence. -/
def HmsosCanonicalLawProducerInputs : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K), K.Nonempty →
    ∀ W : CoefficientRgCompactLiquidWeightSet,
      ∃ Cr s₀ c : ℝ, 0 < Cr ∧ 0 < s₀ ∧ 0 < c ∧
      ∃ rE CE : Finset CoefficientRgEdge → ℝ, (∀ E, 0 < rE E) ∧ (∀ E, 0 < CE E) ∧
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
        (hβ : β ∈ ((FH K hK).slice β).betaRange) →
        ∃ Ncan : Finset CoefficientRgEdge → ℕ,
        ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange), ∀ w ∈ W.weights,
          ∃ (ν : StationaryErgodicLozengeLaw) (response : CoefficientRgBulkSourceResponseData ν)
            (D : FourierTorus → ℂ) (Δ : ℂ),
            HmsosMixingLozengeLaw ν ∧ response.C ≤ Cr ∧ s₀ ≤ response.s₀ ∧
            (∀ E, rE E ≤ (response.sourceFunctional E).radius) ∧
            HmsosCanonicalLawFiniteVolumeInputs ((FH K hK).slice β) hβ
              (coefficientRgMemSliceParameterRange (FH K hK) hξ β) w ν response
              D Δ c rE CE Ncan

/-- Law leaf assembly from one cofinal law witness and the finite-source
estimate. The source estimate extends cylinder convergence to every
admitted cofinal sequence. Division uses the maximum of the empty-source
and finite-source thresholds (the proof of Theorem 5.39 [`thm:canonical-local-limit`]).
Conditional on the producer inputs. -/
theorem hmsosCanonicalLocalLimitLawLeaf_of_producerInputs
    (inputs : HmsosCanonicalLawProducerInputs) : HmsosCanonicalLocalLimitLawLeaf := by
  intro K hK hKne W
  obtain ⟨Cr, s₀, c, hCr, hs₀, hc, rE, CE, hrE, hCE, β₀, hβ₀, hβ⟩ := inputs K hK hKne W
  refine ⟨Cr, s₀, hCr, hs₀, rE, fun E => CE E / c, hrE, fun E => div_pos (hCE E) hc,
    β₀, hβ₀, ?_⟩
  intro β hβlarge hb
  obtain ⟨Ncan, hdata⟩ := hβ β hβlarge hb
  let N (E : Finset CoefficientRgEdge) := max (Ncan ∅) (Ncan E)
  refine ⟨N, ?_⟩
  intro ξ hξ w hw
  obtain ⟨ν, response, D, Δ, hmix, hC, hs, hradius, data⟩ := hdata ξ hξ w hw
  let F := (FH K hK).slice β
  let hξ' := coefficientRgMemSliceParameterRange (FH K hK) hξ β
  have hrate (E : Finset CoefficientRgEdge) (T : RGTorusShape) (hT : T ∈ F.tori)
      (hN : N E ≤ (T.scale : ℕ)) (hne : Nonempty (RGTorusPerfectEdgeMatching T))
      (A : CoefficientRgFiniteSource E) (hA : ‖A‖ ≤ rE E) :
      ‖coefficientRgCanonicalSourceMgf F hb hξ' T hT w hne E A -
        Complex.exp ((response.sourceFunctional E).limit A)‖ ≤
          CE E / c * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) := by
    let Z := ∑' M : RGTorusPerfectEdgeMatching T,
      interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w M
    let M₀ := rgDeletedDeterminantNormalization T D Δ
    let e := ‖coefficientRgCanonicalSourceMgf F hb hξ' T hT w hne E A -
      Complex.exp ((response.sourceFunctional E).limit A)‖
    have hM : 0 < M₀ := rgDeletedDeterminantNormalization_pos _ _ _
    have hZ : c * M₀ ≤ Z := data.denominator T hT ((le_max_left _ _).trans hN)
    have hnonneg : 0 ≤ e := norm_nonneg _
    have hraw := data.sourceDifference E T hT ((le_max_right _ _).trans hN) hne A hA
    dsimp only at hraw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((mul_pos hc hM).le.trans hZ)] at hraw
    change Z * e ≤ CE E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) * M₀ at hraw
    change e ≤ CE E / c * (T.scale : ℝ) ^ (-(1 / 2) : ℝ)
    have h := (mul_le_mul_of_nonneg_right hZ hnonneg).trans hraw
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).mpr
    exact (mul_le_mul_iff_left₀ hM).mp (calc
      (e * c) * M₀ = (c * M₀) * e := by ring
      _ ≤ _ := h)
  have hne (T : RGTorusShape) (hT : T ∈ F.tori) :
      Nonempty (RGTorusPerfectEdgeMatching T) := by
    obtain ⟨M, _⟩ := hmsosCoefficientRgSector_nonempty _ T hT
    exact ⟨M⟩
  have hinj (T : RGTorusShape) (hT : T ∈ F.tori)
      (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
      Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v) := by
    let p := hmsosRgShapePeriods T hT
    have h := quotientNeighbor_injective_positive p.1 p.2.1 p.2.2
    rw [← hmsosRgShapePeriods_lattice T hT] at h
    exact h v
  refine ⟨ν, hmix, data.canonical, response, hC, hs, fun E => ⟨hradius E, ?_⟩⟩
  intro T hT hscale
  refine ⟨fun k => hne (T k) (hT k), ?_, fun A hA k hk =>
    hrate E (T k) (hT k) hk (hne (T k) (hT k)) A hA⟩
  intro S η
  obtain ⟨U, hU, hscaleU, hneU, hlimU⟩ := data.canonical
  let E' := coefficientRgCylinderSourceEdges S η
  let error (V : ℕ+ → RGTorusShape) (k : ℕ+) := CE E' / c *
    ((V k).scale : ℝ) ^ (-(1 / 2) : ℝ)
  have herr (V : ℕ+ → RGTorusShape)
      (hV : Tendsto (fun k => ((V k).scale : ℕ)) atTop atTop) :
      Tendsto (error V) atTop (𝓝 0) := by
    have hV' : Tendsto (fun k => ((V k).scale : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp hV
    simpa only [error, Real.rpow_eq_pow, Function.comp_apply, mul_zero] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        hV').const_mul (CE E' / c))
  have hmgf (V : ℕ+ → RGTorusShape) (hV : ∀ k, V k ∈ F.tori)
      (hneV : ∀ k, Nonempty (RGTorusPerfectEdgeMatching (V k)))
      (hscaleV : Tendsto (fun k => ((V k).scale : ℕ)) atTop atTop) :
      ∀ᶠ k in atTop, ∀ A : CoefficientRgFiniteSource E', ‖A‖ ≤ rE E' →
        ‖coefficientRgPMFSourceMgf (coefficientRgCanonicalLaw F hb hξ' (V k) (hV k) w (hneV k))
          E' A - Complex.exp ((response.sourceFunctional E').limit A)‖ ≤ error V k := by
    filter_upwards [hscaleV.eventually_ge_atTop (N E')] with k hk
    intro A hA
    rw [← coefficientRgCanonicalSourceMgf_eq_pmf]
    exact hrate E' (V k) (hV k) hk (hneV k) A hA
  exact coefficientRgCylinder_tendsto_of_commonSourceMgf _ _
    (fun k => hinj (T k) (hT k)) (fun k => hinj (U k) (hU k)) S η
    (fun _ A => Complex.exp ((response.sourceFunctional E').limit A)) (hrE E')
    (herr T hscale) (herr U hscaleU) (hmgf T hT _ hscale) (hmgf U hU hneU hscaleU) (hlimU S η)

/-- The canonical probability of the exact physical sector, at one of the
joint compact liquid weights (the proof of Theorem 5.48 [`thm:interacting-witness-tail`]). -/
def HmsosEnvelopeWitnessCentralAtomAt
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (W : CoefficientRgCompactLiquidWeightSet) (b : ℝ) (N : ℕ) : Prop :=
  let F := (FH K hK).slice β
  ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
    (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
    ∀ hdiag : (n, Θ₁, Θ₂) ∈ F.diagonalTori,
      let T := coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ hdiag
      let hT := coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag
      let ξ : ℝ × ℝ := (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ))
      ∃ w ∈ W.weights,
        b ≤ interactingWitnessCanonicalSectorMass (F.torusCoefficient β ξ T hT) w
          (coefficientRgDiagonalCounts n Θ₁ Θ₂)

/-- The marked coefficient and canonical denominator on the same deleted
determinant scale, eq. (5.51) [`eq:canonical-normalization-bound`]; the proof of Theorem 5.48 [`thm:interacting-witness-tail`]. -/
structure HmsosEnvelopeWitnessAnalyticAtInputs
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {β : ℝ} (hb : β ∈ ((FH K hK).slice β).betaRange)
    (W : CoefficientRgCompactLiquidWeightSet)
    (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
    (C c d : ℝ) (N : ℕ) : Prop where
  normalization :
    ∀ (ξ : ℝ × ℝ), ξ ∈ (FH K hK).parameterRange →
      ∀ T (hT : T ∈ ((FH K hK).slice β).tori), N ≤ (T.scale : ℕ) →
        ∀ w ∈ W.weights,
          d * rgDeletedDeterminantNormalization T (Dsp β ξ w) (Δ β ξ w) ≤
            ∑' M : RGTorusPerfectEdgeMatching T,
              interactingWitnessCanonicalWeight (((FH K hK).slice β).torusCoefficient β ξ T hT) w M
  insertion :
    let F := (FH K hK).slice β
    let marked := hmsosCoefficientRgMarkedEnvelopeFamily (expandedSlopes K hK)
      (expandedSlopes_positive K hK)
    ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
      T (hT : T ∈ F.tori), N ≤ (T.scale : ℕ) →
      ∀ w ∈ W.weights, ∀ y : Fin 3 → ℂ, IsUnitTwist y →
        ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s),
          ‖witnessInsertionBerezin F marked β hb ξ
            (coefficientRgMemSliceParameterRange (FH K hK) hξ β) T hT x s hs w y‖ ≤
            C * Real.exp (-c * max (s : ℝ) (F.fatSize β)) *
              rgDeletedDeterminantNormalization T (Dsp β ξ w) (Δ β ξ w)

/-- Joint witness inputs at one temperature. The same compact weight set
serves the canonical comparison and the tuned exact-sector estimate. -/
structure HmsosEnvelopeWitnessTailAtInputs
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {β : ℝ} (hb : β ∈ ((FH K hK).slice β).betaRange)
    (W : CoefficientRgCompactLiquidWeightSet)
    (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
    (C c d b : ℝ) (N : ℕ) : Prop extends
    HmsosEnvelopeWitnessAnalyticAtInputs K hK hb W Dsp Δ C c d N where
  centralAtom : HmsosEnvelopeWitnessCentralAtomAt K hK β W b N

/-- Compact-uniform producer inputs for the actual HMSOS marked
family. The compact weight set can be enlarged once to include the
tuned weights before choosing any constants or thresholds. -/
def HmsosEnvelopeWitnessTailProducerInputs : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : CoefficientRgCompactLiquidWeightSet),
    ∃ W' : CoefficientRgCompactLiquidWeightSet, W.weights ⊆ W'.weights ∧
    ∃ (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
      (C c d b β₀ : ℝ), 0 < C ∧ 0 < c ∧ 0 < d ∧ 0 < b ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → (hb : β ∈ ((FH K hK).slice β).betaRange) →
        ∃ N : ℕ, HmsosEnvelopeWitnessTailAtInputs K hK hb W' Dsp Δ C c d b N

/-- Witness leaf assembly, conditional on the producer inputs and the
honeycomb-parity input. The exact insertion and four-character
identity control the canonical expected count. Conditioning uses the
same count bound at the tuned weight (the proof of Theorem 5.48 [`thm:interacting-witness-tail`]). -/
theorem hmsosEnvelopeWitnessTailLeaf_of_producerInputs
    (hParity : HoneycombTorusParitySignInput) (inputs : HmsosEnvelopeWitnessTailProducerInputs) :
    HmsosEnvelopeWitnessTailLeaf := by
  intro K hK W
  obtain ⟨W', hW, Dsp, Δ, C, c, d, b, β₀, hC, hc, hd, hb, hβ₀, hinput⟩ := inputs K hK W
  let B := 4 * C / d
  let B' := max B (B / b)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B', c, β₀, hB.trans_le (le_max_left _ _), hc, hβ₀, ?_⟩
  intro β hβ hactive
  obtain ⟨N, data⟩ := hinput β hβ hactive
  let F := (FH K hK).slice β
  let marked := hmsosCoefficientRgMarkedEnvelopeFamily (expandedSlopes K hK)
    (expandedSlopes_positive K hK)
  have hcount (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
      (T : RGTorusShape) (hT : T ∈ F.tori) (hN : N ≤ (T.scale : ℕ))
      (w : LiquidHoneycombWeights) (hw : w ∈ W'.weights)
      (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s) :
      interactingWitnessCanonicalExpectation (F.torusCoefficient β ξ T hT) w
        (marked.marked β ξ T hT) x s ≤ B * Real.exp (-c * max (s : ℝ) (F.fatSize β)) := by
    let p := hmsosRgShapePeriods T hT
    obtain ⟨y, a, hy, ha, hrec⟩ := rgFourCharacterReconstruction_of_diagonal hParity p.1 p.2.1 p.2.2
      (hmsosRgShapePeriods_lattice T hT) w
    exact canonicalExpectation_le_of_twistData F marked β hactive ξ
      (coefficientRgMemSliceParameterRange (FH K hK) hξ β) T hT w C c d
      (rgDeletedDeterminantNormalization T (Dsp β ξ w) (Δ β ξ w)) hd
      (rgDeletedDeterminantNormalization_pos _ _ _) (data.normalization ξ hξ T hT hN w hw)
      y a ha hrec (fun j => data.insertion ξ hξ T hT hN w hw (y j) (hy j)) x s hs
  have hle (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
      (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
      (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
      (M : RGTorusPerfectEdgeMatching T) :
      interactingWitnessIndicator (interactingWitnessEvent (marked.marked β ξ T hT) x s M.1) ≤
        interactingWitnessCount (marked.marked β ξ T hT) x s M.1 := by
    let hξ' := coefficientRgMemSliceParameterRange (FH K hK) hξ β
    exact interactingWitness_event_le_count_of_envelopeBounds F marked w β hactive ξ hξ'
      T hT (F.fatSize β) (marked.marked_size β hactive ξ hξ' T hT) x s hs M.1
  refine ⟨N, ?_, ?_⟩
  · intro T hT hN ξ hξ w hw
    let hξ' := coefficientRgMemSliceParameterRange (FH K hK) (rangeH K hK hξ) β
    obtain ⟨M, _⟩ := hmsosCoefficientRgSector_nonempty _ T hT
    refine ⟨⟨M⟩, fun x s hs => ?_⟩
    have hcmp := (coefficientRgCanonicalEventMass_le_expectation F hactive hξ' T hT w ⟨M⟩
      (marked.marked β ξ T hT) x s (hle ξ (rangeH K hK hξ) T hT w x s hs)).trans
      ((hcount ξ (rangeH K hK hξ) T hT hN w (hW hw) x s hs).trans
        (mul_le_mul_of_nonneg_right (le_max_left B (B / b)) (Real.exp_pos _).le))
    convert hcmp using 2
    rfl
  · intro n Θ₁ Θ₂ hN hθ hdiag
    let T := coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ hdiag
    let hT := coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag
    let ξ : ℝ × ℝ := (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ))
    let hξ := rangeH K hK hθ
    let hξ' := coefficientRgMemSliceParameterRange (FH K hK) hξ β
    let counts := coefficientRgDiagonalCounts n Θ₁ Θ₂
    have hL := coefficientRgSelectedDiagonalTorus_lattice F n Θ₁ Θ₂ hdiag
    have hNT : N ≤ (T.scale : ℕ) := by
      simpa only [T, coefficientRgSelectedDiagonalTorus_scale] using hN
    have hk := coefficientRgDiagonalSector_nonempty n Θ₁ Θ₂ hL
    obtain ⟨w, hw, hmass⟩ := data.centralAtom n Θ₁ Θ₂ hN hθ hdiag
    refine ⟨hk, fun x s hs => ?_⟩
    change coefficientRgPMFEventMass (coefficientRgSectorLaw F hactive hξ' T hT counts hk)
      (fun M => interactingWitnessEvent (marked.marked β ξ T hT) x s M.1) ≤ _
    rw [coefficientRgSectorEventMass_eq_witnessProbability_of_envelopeBounds F hactive hξ'
      T hT counts hk marked x s]
    calc
      _ ≤ interactingWitnessCanonicalExpectation (F.torusCoefficient β ξ T hT) w
          (marked.marked β ξ T hT) x s / b :=
        interactingWitnessSectorProbability_le_of_sectorMass _ (F.torusWeight_positive β
          hactive ξ hξ' T hT) w counts _ x s (hle ξ hξ T hT w x s hs) b hb hmass
      _ ≤ B / b * Real.exp (-c * max (s : ℝ) (F.fatSize β)) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (hcount ξ hξ T hT hNT w hw x s hs) hb.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- The two-sided pinned normalization on the enlarged HMSOS slice has
exactly the normalization used by the pressure port. Lemma 5.38 [`lem:deleted-determinant-comparison`]; eq. (5.51) [`eq:canonical-normalization-bound`]. Conditional on the pinned normalization estimates. -/
theorem hmsosCanonicalNormalizationBound_of_pinned
    (normalize : ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
      (W : Set NormalizedLiquidWeight), IsCompact W →
      ∃ (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ)),
        CanonicalNormalizationBoundPinned (hmsosCoefficientRgFamily (expandedSlopes K hK)
          (expandedSlopes_positive K hK)) W Dsp Δ) :
    HmsosCanonicalNormalizationBound := by
  intro K hK W hW
  obtain ⟨Dsp, Δ, hnormalize⟩ := normalize K hK W hW
  exact ⟨Dsp, Δ, hnormalize⟩

/-- The large-temperature range of the matched flow (Theorem 5.29 [`thm:matched-bulk-flow`]).
Restricting the range leaves the coefficient functions and allowed tori
of the HMSOS family available at each active temperature. -/
def hmsosLastModeTemperatureTail (D : RGAdmissible (ℝ × ℝ)) (β₀ : ℝ) :
    RGAdmissible (ℝ × ℝ) :=
  { D with
    betaRange := D.betaRange ∩ Ici β₀
    beta_positive := fun β h => D.beta_positive β h.1
    planar_translation_invariant := fun β h => D.planar_translation_invariant β h.1
    torus_translation_invariant := fun β h => D.torus_translation_invariant β h.1
    torusWeight_positive := fun β h => D.torusWeight_positive β h.1
    epsilon_pos := fun β h => D.epsilon_pos β h.1
    fatRadius_pos := fun β h => D.fatRadius_pos β h.1
    fatSize_lower := fun β h => D.fatSize_lower β h.1
    planar_classified := fun β h => D.planar_classified β h.1
    torus_classified := fun β h => D.torus_classified β h.1
    planar_fat_envelope_support := fun β h => D.planar_fat_envelope_support β h.1
    torus_fat_envelope_support := fun β h => D.torus_fat_envelope_support β h.1
    planar_envelopes_nonneg := fun β h => D.planar_envelopes_nonneg β h.1
    planar_coefficient_envelope := fun β h => D.planar_coefficient_envelope β h.1
    planar_thin_envelope := fun β h => D.planar_thin_envelope β h.1
    planar_fat_envelope := fun β h => D.planar_fat_envelope β h.1
    planar_thin_root_count := fun β h => D.planar_thin_root_count β h.1
    planar_fat_size := fun β h => D.planar_fat_size β h.1
    planar_fat_shape := fun β h => D.planar_fat_shape β h.1
    planar_fat_root_count := fun β h => D.planar_fat_root_count β h.1
    torus_envelopes_nonneg := fun β h => D.torus_envelopes_nonneg β h.1
    torus_coefficient_envelope := fun β h => D.torus_coefficient_envelope β h.1
    torus_thin_envelope := fun β h => D.torus_thin_envelope β h.1
    torus_fat_envelope := fun β h => D.torus_fat_envelope β h.1
    torus_thin_root_count := fun β h => D.torus_thin_root_count β h.1
    torus_fat_size := fun β h => D.torus_fat_size β h.1
    torus_fat_shape := fun β h => D.torus_fat_shape β h.1
    torus_fat_root_count := fun β h => D.torus_fat_root_count β h.1
    common_bulk_coefficients := fun β h => D.common_bulk_coefficients β h.1 }

/-- The HMSOS normalization bound follows from the stopped formula at
the actual compact family of matches. The four-character reconstruction
uses the admitted diagonal tori, and the bulk scalar is chosen by the
same zero-source formula as the retained polynomial
(the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem hmsosCanonicalNormalizationBound_of_matchedZeroSourceFormula
    (hParity : HoneycombTorusParitySignInput)
    (formulas : ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
      (W : Set NormalizedLiquidWeight), IsCompact W →
      ∃ β₀ : ℝ,
      let D := hmsosLastModeTemperatureTail
        (hmsosCoefficientRgFamily (expandedSlopes K hK) (expandedSlopes_positive K hK)) β₀
      ∃ (MP : CoefficientRgMatchedFlowParameters) (Dsp : RgDispersionFamily (ℝ × ℝ)),
      ∃ F : W → DressedDispersionSourceExactZeroFamily,
        ∃ s > 0, (∀ w, s ≤ (F w).s₀.1) ∧
        (∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) ∧
        let dBeta := coefficientRgMovingScale MP.Cd MP.cd
        ∃ matched : LastModeMatchingFamily D W Dsp dBeta,
          (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ D.betaRange)
            ξ (hξ : ξ ∈ D.parameterRange) w (hw : w ∈ W),
            let M := matched β hβ ξ hξ w hw
            M.bulk.FlowIsCausal ∧ M.bulk.UniformBounds MP.C MP.rDecay ∧
            ∃ z : DressedSourceParameter (F ⟨w, hw⟩).s₀.1 (F ⟨w, hw⟩).bStar,
              M.physical = (F ⟨w, hw⟩).physicalSetup z) ∧
          LastModeZeroSourceFormula matched) :
    HmsosCanonicalNormalizationBound := by
  apply hmsosCanonicalNormalizationBound_of_pinned
  intro K hK W hW
  obtain ⟨β₀, MP, Dsp, F, s, hs, hscale, hchart, matched, hmember, hformula⟩ :=
    formulas K hK W hW
  let D := hmsosLastModeTemperatureTail
    (hmsosCoefficientRgFamily (expandedSlopes K hK) (expandedSlopes_positive K hK)) β₀
  have hrec (T : RGTorusShape) (hT : T ∈ D.tori) (w : NormalizedLiquidWeight) :
      RgFourCharacterReconstruction T w.toLiquidHoneycombWeights := by
    let p := hmsosRgShapePeriods T hT
    exact rgFourCharacterReconstruction_of_diagonal hParity p.1 p.2.1 p.2.2
      (hmsosRgShapePeriods_lattice T hT) w.toLiquidHoneycombWeights
  have hdecay : Tendsto (coefficientRgMovingScale MP.Cd MP.cd) atTop (𝓝 0) := by
    change Tendsto (fun β : ℝ => MP.Cd * Real.exp (-MP.cd * Real.rpow β (2 / 5))) atTop (𝓝 0)
    have hpow := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)
    have hexp := Real.tendsto_exp_atBot.comp
      (((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos MP.cd_pos)).mpr tendsto_id).comp hpow)
    simpa only [Function.comp_apply, id_eq, mul_zero, Real.rpow_eq_pow] using hexp.const_mul MP.Cd
  obtain ⟨Δ, hbound, _⟩ := canonicalNormalizationBoundPinned_of_formula_and_matchedFamilies
    D hW F s hs hscale hchart
    (hmember.mono fun _ h hb ξ hξ w hw => (h hb ξ hξ w hw).2.2)
    MP (hmember.mono fun _ h hb ξ hξ w hw =>
      ⟨(h hb ξ hξ w hw).1, (h hb ξ hξ w hw).2.1⟩)
    hdecay (fun T hT w _ => hrec T hT w) hformula
  obtain ⟨c, C, hc, hC, hbound⟩ := hbound
  refine ⟨Dsp, Δ, c, C, hc, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop β₀] with β hβ hlarge hb
  exact hβ ⟨hb, hlarge⟩

end

end TiltedIsing.Impl.Transfer

end
