-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawInput
public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawStationarity
import TiltedIsing.Impl.Transfer.CofinalCoefficientRgApplications
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgSectorLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The cofinal plane probability from the two physical inputs -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Filter Topology MeasureTheory
open Dimers (translatePlaneMatching)

noncomputable section

/-- A probability on plane matchings at a single HMSOS weight, before
packaging the positive-density and ergodicity fields of the carrier.
Its finite sources are identified with the physical bulk functional and
its orientation cylinders converge along every admitted cofinal sequence
(§5.5.1 [`sec:bulk-sources`]; Theorem 5.39 [`thm:canonical-local-limit`]). -/
@[expose] def HmsosCanonicalPlaneLimitAt
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
    (B : HmsosCanonicalAnalyticBulkResponse) (r C : Finset CoefficientRgEdge → ℝ)
    (Ncan : Finset CoefficientRgEdge → ℕ) : Prop :=
  ∃ (ν : ProbabilityMeasure PlaneHoneycombMatching)
    (hne : ∀ T ∈ F.tori, Nonempty (RGTorusPerfectEdgeMatching T)),
    (∀ d : HexCoord, (ν : Measure PlaneHoneycombMatching).map (translatePlaneMatching d) =
      (ν : Measure PlaneHoneycombMatching)) ∧
    (∀ E, ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r E →
      hmsosPlaneSourceMgf ν E A = Complex.exp ((B.sourceFunctional E).limit A)) ∧
    (∀ (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ F.tori),
      Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop →
      ∀ (S : Finset HexVertex) (η : S → Fin 3),
        Tendsto (fun k => coefficientRgCanonicalCylinderMass
          (coefficientRgCanonicalLaw F hβ hξ (T k) (hT k) w (hne _ (hT k))) S η) atTop
          (𝓝 ((ν : Measure PlaneHoneycombMatching).real {M | ∀ v : S, M.val v.val = η v}))) ∧
    ∀ (E : Finset CoefficientRgEdge) (T : RGTorusShape) (hT : T ∈ F.tori),
      Ncan E ≤ (T.scale : ℕ) → ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r E →
      ‖coefficientRgCanonicalSourceMgf F hβ hξ T hT w (hne _ hT) E A -
        Complex.exp ((B.sourceFunctional E).limit A)‖ ≤ C E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ)

/-- The positive finite-source comparison constructs the stationary
cofinal plane probability and identifies its analytic sources.
The law comparison uses the same dispersion and scalar, and the cutoffs
are shared on the compact weights (§5.5.1 [`sec:bulk-sources`]; Theorem 5.39 [`thm:canonical-local-limit`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem hmsosCanonicalPlaneLimit_of_inputs
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} (hKne : K.Nonempty)
    {W : CoefficientRgCompactLiquidWeightSet}
    (B : HmsosCanonicalPhysicalBulkFamily K hK W)
    (hfinite : HmsosCanonicalTwistedComparisonInput B) :
    ∃ (C : Finset CoefficientRgEdge → ℝ) (β₀ : ℝ) (_h₀ : B.β₀ ≤ β₀),
      (∀ E, 0 < C E) ∧ 0 < β₀ ∧
      ∀ (β : ℝ) (hβ₀ : β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange),
        ∃ Ncan : Finset CoefficientRgEdge → ℕ,
          ∀ ξ (hξ : ξ ∈ (FH K hK).parameterRange), ∀ w (hw : w ∈ W.weights),
            HmsosCanonicalPlaneLimitAt ((FH K hK).slice β) hβ
              (coefficientRgMemSliceParameterRange (FH K hK) hξ β) w
              (B.bulk β (_h₀.trans hβ₀) hβ ξ hξ w hw).response B.r C Ncan := by
  obtain ⟨Δ, c, C₀, C, β₁, hc, _, hC, hfinite⟩ := hfinite
  obtain ⟨⟨θ₁, θ₂⟩, hθ⟩ := hKne
  obtain ⟨β₂, hcof⟩ := eventually_atTop.mp (hmsosCoefficientRgFamily_cofinal_of_mem K hK hθ)
  refine ⟨fun E => 4 * C E / c, max (max B.β₀ β₁) β₂, (le_max_left _ _).trans (le_max_left _ _),
    fun E => div_pos (mul_pos (by norm_num) (hC E)) hc, ?_, ?_⟩
  · exact B.β₀_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  intro β hlarge hβ
  have hB : B.β₀ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hlarge)
  have h₁ : β₁ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hlarge)
  obtain ⟨_, U, hU, hscaleU⟩ := hcof β ((le_max_right _ _).trans hlarge)
  obtain ⟨N, hN⟩ := hfinite β hB h₁ hβ
  let Ncan (E : Finset CoefficientRgEdge) := max (N ∅) (N E)
  refine ⟨Ncan, ?_⟩
  intro ξ hξ w hw
  let F := (FH K hK).slice β
  let hξ' := coefficientRgMemSliceParameterRange (FH K hK) hξ β
  let R := B.bulk β hB hβ ξ hξ w hw
  obtain ⟨hden, htwist⟩ := hN ξ hξ w hw
  have hne (T : RGTorusShape) (hT : T ∈ F.tori) :
      Nonempty (RGTorusPerfectEdgeMatching T) := by
    obtain ⟨M, _⟩ := hmsosCoefficientRgSector_nonempty _ T hT
    exact ⟨M⟩
  have hi (T : RGTorusShape) (hT : T ∈ F.tori) :
      ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v) := by
    let p := hmsosRgShapePeriods T hT
    have h := quotientNeighbor_injective_positive p.1 p.2.1 p.2.2
    rw [← hmsosRgShapePeriods_lattice T hT] at h
    exact h
  let rate (E : Finset CoefficientRgEdge) (T : RGTorusShape) :=
    (4 * C E / c) * (T.scale : ℝ) ^ (-(1 / 2) : ℝ)
  have hr (E : Finset CoefficientRgEdge) (T : RGTorusShape) (hT : T ∈ F.tori)
      (ht : Ncan E ≤ (T.scale : ℕ)) (A : CoefficientRgFiniteSource E) (hA : ‖A‖ ≤ B.r E) :
      ‖coefficientRgCanonicalSourceMgf F hβ hξ' T hT w (hne T hT) E A -
        Complex.exp ((R.response.sourceFunctional E).limit A)‖ ≤ rate E T := by
    apply hmsosCanonicalSourceComparison_of_twisted F hβ hξ' T hT w (hne T hT) (hi T hT)
      R.dispersion (Δ β ξ w) E A _ (N₀ := N ∅) (NE := Ncan E)
      (max_le ((le_max_left _ _).trans ht) ht) hc
    · exact fun hz => (hden T hT hz).1
    · exact fun hz y hy hu => htwist E T hT hz A hA y hy hu
  have hr' (E : Finset CoefficientRgEdge) (T : RGTorusShape) (hT : T ∈ F.tori)
      (ht : Ncan E ≤ (T.scale : ℕ)) (A : CoefficientRgFiniteSource E) (hA : ‖A‖ ≤ B.r E) :
      ‖coefficientRgPMFSourceMgf (coefficientRgCanonicalLaw F hβ hξ' T hT w (hne T hT)) E A -
        Complex.exp ((R.response.sourceFunctional E).limit A)‖ ≤ rate E T := by
    rw [← coefficientRgCanonicalSourceMgf_eq_pmf]
    exact hr E T hT ht A hA
  obtain ⟨ν, φ, hφ, hlim, hcyl⟩ :=
    hmsosCanonicalCylinderLimit_of_sourceComparison F hβ hξ' w hne hi U hU hscaleU
      (fun E => (R.response.sourceFunctional E).limit) B.r (fun E => 4 * C E / c) B.r_pos Ncan hr'
  let V (k : ℕ) := U (φ k).succPNat
  let hV (k : ℕ) := hU (φ k).succPNat
  have hcof' : Tendsto (fun k : ℕ => k.succPNat) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b.val, fun k hk => hk.trans (Nat.le_succ k)⟩
  have hscaleV : Tendsto (fun k => ((V k).scale : ℕ)) atTop atTop :=
    hscaleU.comp (hcof'.comp hφ.tendsto_atTop)
  refine ⟨ν, hne, ?_, ?_, hcyl, hr⟩
  · exact hmsosCanonicalPlaneLimit_map_translate_of_tendsto F hβ hξ' w V hV
      (fun k => hne _ (hV k)) (fun k => hi _ (hV k)) ν hlim
  · intro E A hA
    have hs := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hscaleV
    have herr : Tendsto (fun k => rate E (V k)) atTop (𝓝 0) := by
      simpa only [rate, Real.rpow_eq_pow, Function.comp_apply, mul_zero] using
        (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hs).const_mul
          (4 * C E / c))
    apply hmsosPlaneSourceMgf_eq_exp_of_tendsto
      (fun k => coefficientRgCanonicalLaw F hβ hξ' (V k) (hV k) w (hne _ (hV k)))
      (fun k => hi _ (hV k)) ν hlim E A _ _ herr
    filter_upwards [hscaleV.eventually_ge_atTop (Ncan E)] with k hk
    exact hr' E _ (hV k) hk A hA

end
end TiltedIsing.Impl.Transfer

end
