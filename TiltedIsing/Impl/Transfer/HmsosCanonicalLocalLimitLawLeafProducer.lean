-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawPlaneLimit
public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawMeasurableMixing
import TiltedIsing.Impl.Transfer.CofinalCoefficientRgApplications
import TiltedIsing.Impl.Transfer.PeriodicPositiveDensityLaw

/-! # Packaging the cofinal probability on the canonical-law carrier -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge MeasureTheory Filter Topology
open Dimers (translatePlaneMatching)

/-- The finite-volume one-edge lower bound sufficient for the strict
orientation-density fields of the law carrier. The bound is stated
on the actual positive canonical probabilities. Its temperature threshold
precedes the family parameter and weight, and its size cutoff is uniform
on the compact liquid weights. -/
@[expose] def HmsosCanonicalOrientationLowerBound : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K), K.Nonempty →
    ∀ W : CoefficientRgCompactLiquidWeightSet, ∃ β₀ : ℝ,
      ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ ((FH K hK).slice β).betaRange) →
        ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
          ∀ ξ (hξ : ξ ∈ (FH K hK).parameterRange), ∀ w ∈ W.weights,
            let F := (FH K hK).slice β
            let hξ' := coefficientRgMemSliceParameterRange (FH K hK) hξ β
            ∀ (T : RGTorusShape) (hT : T ∈ F.tori), N ≤ (T.scale : ℕ) →
              ∀ (hne : Nonempty (RGTorusPerfectEdgeMatching T)) (i : Fin 3),
                δ ≤ coefficientRgCanonicalCylinderMass
                  (coefficientRgCanonicalLaw F hβ hξ' T hT w hne) {blackVertex 0} (fun _ => i)

/-- Law projection of Theorem 5.39 [`thm:canonical-local-limit`], conditional on the
physical bulk data and the same-normalization finite-source comparison.
The extra finite one-edge lower bound supplies the strict positivity
required by the carrier. The law, mixing and cumulant equality are
constructed from the comparisons. -/
theorem hmsosCanonicalLocalLimitLawLeaf_of_inputs_and_orientationBound
    (bulk : ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (_ : K.Nonempty)
      (W : CoefficientRgCompactLiquidWeightSet), HmsosCanonicalPhysicalBulkFamily K hK W)
    (finite : ∀ K hK hKne W, HmsosCanonicalTwistedComparisonInput (bulk K hK hKne W))
    (orientation : HmsosCanonicalOrientationLowerBound) :
    HmsosCanonicalLocalLimitLawLeaf := by
  classical
  intro K hK hKne W
  let B := bulk K hK hKne W
  obtain ⟨C, β₁, hβ₁, hC, hβ₁pos, limit⟩ :=
    hmsosCanonicalPlaneLimit_of_inputs hKne B (finite K hK hKne W)
  obtain ⟨β₂, horient⟩ := orientation K hK hKne W
  obtain ⟨⟨θ₁, θ₂⟩, hθ⟩ := hKne
  obtain ⟨β₃, hcof⟩ := eventually_atTop.mp (hmsosCoefficientRgFamily_cofinal_of_mem K hK hθ)
  let β₀ := max (max β₁ β₂) β₃
  have h₁ : β₁ ≤ β₀ := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : β₂ ≤ β₀ := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : β₃ ≤ β₀ := le_max_right _ _
  refine ⟨B.Cr, B.s₀, B.Cr_pos, B.s₀_pos, B.r, C, B.r_pos, hC,
    β₀, hβ₁pos.trans_le h₁, ?_⟩
  intro β hβlarge hβ
  obtain ⟨_, T₀, hT₀, hscale₀⟩ := hcof β (h₃.trans hβlarge)
  obtain ⟨Ncan, hNcan⟩ := limit β (h₁.trans hβlarge) hβ
  obtain ⟨Norient, δ, hδ, hp⟩ := horient β (h₂.trans hβlarge) hβ
  refine ⟨Ncan, ?_⟩
  intro ξ hξ w hw
  let A := (B.bulk β (hβ₁.trans (h₁.trans hβlarge)) hβ ξ hξ w hw).response
  obtain ⟨ν, hne, hstat, hg, hcyl, hrate⟩ := hNcan ξ hξ w hw
  let μ := (ν : Measure PlaneHoneycombMatching)
  letI : IsProbabilityMeasure μ := ν.prop
  have hgerm (E : Finset CoefficientRgEdge) : hmsosPlaneSourceMgf μ E =ᶠ[𝓝 0]
      fun X => Complex.exp ((A.sourceFunctional E).limit X) := by
    filter_upwards [Metric.ball_mem_nhds (0 : CoefficientRgFiniteSource E) (B.r_pos E)] with X hX
    rw [Metric.mem_ball, dist_zero_right] at hX
    exact hg E X hX.le
  have hm := hmsosCanonical_eventMixing_of_bulkSource μ hstat A hgerm
  have hdense (i : Fin 3) : 0 < μ.real {M | M.val (blackVertex 0) = i} := by
    have he : {M : PlaneHoneycombMatching |
        ∀ v : (↑({blackVertex 0} : Finset HexVertex) : Set HexVertex), M.val v.val = i} =
        {M | M.val (blackVertex 0) = i} := by
      ext M
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        exact h ⟨blackVertex 0, by simp⟩
      · intro h v
        have hv : v.val = blackVertex 0 := by simpa using v.property
        simpa only [hv] using h
    have hl := hcyl T₀ hT₀ hscale₀ {blackVertex 0} (fun _ => i)
    change Tendsto _ atTop (𝓝 (μ.real {M : PlaneHoneycombMatching |
      ∀ v : (↑({blackVertex 0} : Finset HexVertex) : Set HexVertex), M.val v.val = i})) at hl
    rw [he] at hl
    apply hδ.trans_le
    apply ge_of_tendsto hl
    filter_upwards [hscale₀.eventually_ge_atTop Norient] with k hk
    exact hp ξ hξ w hw (T₀ k) (hT₀ k) hk (hne _ (hT₀ k)) i
  let L : StationaryErgodicLozengeLaw :=
    { measure := μ
      probability := inferInstance
      stationary_integral := fun k g hg => by
        have hf := measurable_translatePlaneMatching (-k)
        have hgi : AEStronglyMeasurable g (μ.map (translatePlaneMatching (-k))) := by
          rw [hstat]
          exact hg.aestronglyMeasurable
        have hi := integral_map hf.aemeasurable hgi
        rw [hstat] at hi
        exact hi.symm
      stationary_set := fun k S hS => by
        rw [← Measure.map_apply (measurable_translatePlaneMatching (-k)) hS, hstat]
      ergodic := hmsosCanonical_ergodic_of_eventMixing μ hm
      density_positive := hdense }
  have hmix : HmsosMixingLozengeLaw L := hm
  let R := hmsosCanonicalBulkResponse_of_mgfGerm L A hgerm
  have hbulk := B.uniform β (hβ₁.trans (h₁.trans hβlarge)) hβ ξ hξ w hw
  refine ⟨L, hmix, ⟨T₀, hT₀, hscale₀, fun k => hne _ (hT₀ k), hcyl T₀ hT₀ hscale₀⟩,
    R, hbulk.1, hbulk.2.1, ?_⟩
  intro E
  refine ⟨hbulk.2.2 E, fun T hT hscale => ⟨fun k => hne _ (hT k), hcyl T hT hscale, ?_⟩⟩
  exact fun X hX k hk => hrate E (T k) (hT k) hk X hX

end TiltedIsing.Impl.Transfer

end
