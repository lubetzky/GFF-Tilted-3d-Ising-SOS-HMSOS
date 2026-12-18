-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosMilestoneALeaves
public import TiltedIsing.Impl.RG.HmsosLeafCompactWeights
import TiltedIsing.Impl.Transfer.FreeWeightsLiquid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The canonical weights and matched flow on the same HMSOS sector -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge
open Filter Topology

/-- The matched bulk-flow body at a fixed setup and compact liquid weight set
(Theorem 5.29 [`thm:matched-bulk-flow`]; §5.5.2 [`sec:finite-volume-sources`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
def HmsosMatchedBulkFlowAt
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : CoefficientRgCompactLiquidWeightSet) (MP : CoefficientRgMatchedFlowParameters) : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ ((FH K hK).slice β).betaRange) →
      ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
        ∀ w ∈ W.weights,
          ∃ D : AdaptedInfraredCutoffData, ∃ O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ,
            ∃ _ : LinearOrder FieldOccurrence,
              O.IsMatchedFlowMember MP ((FH K hK).slice β) β hβ (θ₁, θ₂)
                (coefficientRgSlopeMemSlice (rangeH K hK) hθ β) w

/-- `thm:matched-bulk-flow` at weights moving in a compact liquid set (Theorem 5.29 [`thm:matched-bulk-flow`]; §5.5.2 [`sec:finite-volume-sources`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). This is the uniform
matched-flow statement on the enlarged physical HMSOS families.
The scalar parameters are fixed before temperature and weight. -/
def HmsosMatchedBulkFlowLeaf : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : CoefficientRgCompactLiquidWeightSet),
    ∃ MP : CoefficientRgMatchedFlowParameters, HmsosMatchedBulkFlowAt K hK W MP

/-- The prescribed limit, its canonical weight, and a genuine matched member
at that same weight. The dispersion is read from the stored flow.
This version uses general canonical matching at the selected weight. -/
def HmsosCanonicalMatchedSectorAt
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {β : ℝ} (hβ : β ∈ ((FH K hK).slice β).betaRange)
    {θ₁ θ₂ : ℝ} (hθ : (θ₁, θ₂) ∈ K)
    (MP : CoefficientRgMatchedFlowParameters)
    (ν : StationaryErgodicLozengeLaw)
    (w : LiquidHoneycombWeights)
    (D : AdaptedInfraredCutoffData) (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ) : Prop :=
  HmsosMixingLozengeLaw ν ∧
    CoefficientRgPrescribedSectorLocalLimit ((FH K hK).slice β) hβ θ₁ θ₂
      (coefficientRgSlopeMemSlice (rangeH K hK) hθ β) ν ∧
    CoefficientRgCanonicalInfiniteVolumeLaw ((FH K hK).slice β) hβ
      (coefficientRgSlopeMemSlice (rangeH K hK) hθ β) w ν ∧
    ∃ _ : LinearOrder FieldOccurrence,
      O.IsMatchedFlowMember MP ((FH K hK).slice β) β hβ (θ₁, θ₂)
        (coefficientRgSlopeMemSlice (rangeH K hK) hθ β) w

private theorem movingScale_eventually_le (C₀ c₀ C₁ r : ℝ) (hc₀ : 0 < c₀) (hr : 0 < r) :
    ∀ᶠ β : ℝ in atTop, C₁ * coefficientRgMovingScale C₀ c₀ β ≤ r := by
  have hpow := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)
  have hexp := Real.tendsto_exp_atBot.comp (((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc₀)).mpr tendsto_id).comp hpow)
  have hzero : Tendsto (fun β => C₁ * coefficientRgMovingScale C₀ c₀ β) atTop (𝓝 0) := by
    simpa [coefficientRgMovingScale] using (hexp.const_mul C₀).const_mul C₁
  exact (hzero.eventually (gt_mem_nhds hr)).mono fun _ h => h.le

private theorem logWeights_sub_le (θ₁ θ₂ : ℝ) (hθ : 0 < θ₁ ∧ 0 < θ₂)
    (w : LiquidHoneycombWeights) (a : ℝ)
    (h : let ρ := coefficientRgOpenDensityOfSlopes θ₁ θ₂ hθ
      ∀ i j : Fin 3,
        |Real.log (coefficientRgLiquidEdgeWeight w i / coefficientRgLiquidEdgeWeight w j) -
          Real.log (freeWeights ρ i / freeWeights ρ j)| ≤ a) :
    ‖coefficientRgLogLiquidCoordinates w -
      coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights
        (coefficientRgOpenDensityOfSlopes θ₁ θ₂ hθ))‖ ≤ a := by
  let ρ := coefficientRgOpenDensityOfSlopes θ₁ θ₂ hθ
  have hratio (i : Fin 3) :
      freeWeights ρ i / freeWeights ρ 2 = densitySineWeight ρ i / densitySineWeight ρ 2 := by
    have hfree (j : Fin 3) : freeWeights ρ j = densitySineWeight ρ j / densitySineWeight ρ 0 := by
      fin_cases j
      · exact (div_self (densitySineWeight_pos ρ 0).ne').symm
      · rfl
      · rfl
    rw [hfree i, hfree 2, div_div_div_cancel_right₀ (densitySineWeight_pos ρ 0).ne']
  rw [coefficientRgOrientedFreeWeights_logCoordinates, Prod.norm_def, max_le_iff]
  constructor
  · rw [← hratio 1]
    exact h 1 2
  · rw [← hratio 0]
    exact h 0 2

/-- Select compact canonical weights and carry the producer's additional
property of the matched parameters through the canonical sector reduction. -/
theorem hmsosCanonicalMatchedSector_of_fixedSector_and_flowWith
    (hsector : HmsosFixedSectorLeaf)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (P : CoefficientRgMatchedFlowParameters → Prop)
    (hflow : ∀ W : CoefficientRgCompactLiquidWeightSet,
      ∃ MP, HmsosMatchedBulkFlowAt K hK W MP ∧ P MP) :
    ∃ Cr s₀ : ℝ, 0 < Cr ∧ 0 < s₀ ∧
      ∃ MP : CoefficientRgMatchedFlowParameters, P MP ∧ ∃ β₀ : ℝ, 0 < β₀ ∧
        ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ ((FH K hK).slice β).betaRange) →
          ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
            ∃ (ν : StationaryErgodicLozengeLaw) (w : LiquidHoneycombWeights)
              (D : AdaptedInfraredCutoffData) (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
              HmsosCanonicalMatchedSectorAt K hK hβ hθ MP ν w D O ∧
              (∀ i : Fin 3, lozengeOrientationDensity ν i = coefficientRgDensity θ₁ θ₂ i) ∧
              ∃ response : CoefficientRgBulkSourceResponseData ν, response.C ≤ Cr ∧ s₀ ≤ response.s₀ := by
  obtain ⟨C₀, c₀, C₁, _, hc₀, _, Cr, s₀, hCr, hs₀, βL, hβL, hlocal⟩ := hsector K hK
  obtain ⟨W, r, hr, hW⟩ := coefficientRgCompactLiquidWeightSet_near_slopes K hK
  obtain ⟨βr, hβr⟩ := eventually_atTop.mp (movingScale_eventually_le C₀ c₀ C₁ r hc₀ hr)
  obtain ⟨MP, ⟨βM, _, hmatched⟩, hP⟩ := hflow W
  refine ⟨Cr, s₀, hCr, hs₀, MP, hP, max βL (max βM βr),
    hβL.trans_le (le_max_left _ _), fun β hge hb θ₁ θ₂ hθ => ?_⟩
  obtain ⟨ν, hm, hρ, hlimit, w, hcan, hnear, hresponse⟩ :=
    (hlocal β ((le_max_left _ _).trans hge) hb θ₁ θ₂ hθ).exists
  have hb' := (le_max_right βL (max βM βr)).trans hge
  have hw : w ∈ W.weights := hW ⟨(θ₁, θ₂), hθ⟩ w
    ((logWeights_sub_le θ₁ θ₂ (hK.2 _ hθ) w _ hnear).trans
      (hβr β ((le_max_right _ _).trans hb')))
  obtain ⟨D, O, hO⟩ := hmatched β ((le_max_left _ _).trans hb') hb θ₁ θ₂ hθ w hw
  exact ⟨ν, w, D, O, ⟨hm, hlimit, hcan, hO⟩, hρ, hresponse⟩

/-- Choose one compact set of canonical weights and one parameter record
before temperature. The matched flow then exists at the very weight of
the prescribed-sector limit. The response bounds are retained. -/
theorem hmsosCanonicalMatchedSector_of_fixedSector_and_flow
    (hsector : HmsosFixedSectorLeaf) (hflow : HmsosMatchedBulkFlowLeaf)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ Cr s₀ : ℝ, 0 < Cr ∧ 0 < s₀ ∧
      ∃ MP : CoefficientRgMatchedFlowParameters, ∃ β₀ : ℝ, 0 < β₀ ∧
        ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ ((FH K hK).slice β).betaRange) →
          ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
            ∃ (ν : StationaryErgodicLozengeLaw) (w : LiquidHoneycombWeights)
              (D : AdaptedInfraredCutoffData) (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
              HmsosCanonicalMatchedSectorAt K hK hβ hθ MP ν w D O ∧
              (∀ i : Fin 3, lozengeOrientationDensity ν i = coefficientRgDensity θ₁ θ₂ i) ∧
              ∃ response : CoefficientRgBulkSourceResponseData ν, response.C ≤ Cr ∧ s₀ ≤ response.s₀ := by
  obtain ⟨Cr, s₀, hCr, hs₀, MP, _, hM⟩ :=
    hmsosCanonicalMatchedSector_of_fixedSector_and_flowWith hsector K hK (fun _ => True) fun W => by
      obtain ⟨MP, hMP⟩ := hflow K hK W
      exact ⟨MP, hMP, trivial⟩
  exact ⟨Cr, s₀, hCr, hs₀, MP, hM⟩

end TiltedIsing.Impl.Transfer

end
