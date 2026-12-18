-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFixedOutputLimit
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFreeLimit
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFreeSeparation

/-! # The fixed-output limit after subtracting the bare source -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge
open scoped Topology

/-- Removing the bare source before taking the fixed-output limit
subtracts exactly the corresponding planar term from the marked
connected series. The full and bare terms use the same chart phase
(the proof of Theorem 5.15 [`thm:torus-first-step`]; Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem torusFirstTrees_movingInteractionDefect_tendsto_of_fixedOutput
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ A.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop)
    (β : ℝ) (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel q x = dressedSourceFastSpatialMatrixElement F q x)
    (hsmall : 2*C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2*C.scale) k)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c ρ : ℝ) (hρ : 0 < ρ)
    (hfixed : TorusFirstTreesMovingMarkedFixedOutputAt A β ξ F K q c ρ)
    (E : TorusFirstTreesPlanarSourceEdge) {d : ℕ}
    (site : Fin d → HexCoord) (U : Finset (Fin (2*d)))
    (hinj : Function.Injective (torusFirstTreesMovingPhysicalOutput site))
    (root : HexVertex) (hroot : root ∈ U.image (torusFirstTreesMovingPhysicalOutput site))
    (y : TorusFirstTreesMovingTwist) :
    let e (n : ℕ) : {f : RGTorusEdgeOrbit (T n) // f ∈ Finset.univ} :=
      ⟨rgPlanarEdgeOrbit (T n) E.val, Finset.mem_univ _⟩
    let term (n : ℕ) := torusFirstTreesMovingMarkedTorusTerm K.weights y.val
      (movingFastCovarianceSymbol (sourceFastSetup F q)) (K.externalMultiplier q)
      (c / Real.sqrt C.scale) (c * Real.sqrt C.scale) (torusFirstTreesMovingPhysicalOutput site) U
      (fun v => torusFirstTreesPatchInputSign (torusFirstTreesInputPattern v) *
        torusFirstTreesMovingInputActivity A β ξ (hT n) v)
      (e n).val
    let planar := torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M c E site U
    (∀ᶠ n in atTop, Summable (term n)) →
    Tendsto (fun n => ∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput (T n) Finset.univ),
      if ∃ j P, i.2 j = Sum.inl P then term n i else 0) atTop
      (𝓝 ((∑' i, planar i) - planar ⟨0, fun _ => .inr E⟩)) := by
  intro e term planar hsum
  let bare (n : ℕ) : FirstTreeInputTupleIndex (TorusFirstTreesInput (T n) Finset.univ) :=
    ⟨0, fun _ => .inr (e n)⟩
  have hbare : Tendsto (fun n => term n (bare n)) atTop
      (𝓝 (planar ⟨0, fun _ => .inr E⟩)) :=
    (torusFirstTrees_movingFreeTerm_tendstoUniformly A T hT hscale β hβ ξ hξ
      F K q hfast hsmall hprofile L M c E site U root hroot).tendsto_at y
  have hfull := (hfixed T hT hscale L M E d site U hinj root hroot).2.tendsto_at y
  change Tendsto (fun n => ∑' i, (ρ : ℂ) * term n i) atTop (𝓝 (∑' i, (ρ : ℂ) * planar i)) at hfull
  simp_rw [tsum_mul_left] at hfull
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hfull' : Tendsto (fun n => ∑' i, term n i) atTop (𝓝 (∑' i, planar i)) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hρc, one_mul] using hfull.const_mul (ρ : ℂ)⁻¹
  refine (hfull'.sub hbare).congr' ?_
  filter_upwards [hsum] with n hn
  exact torusFirstTrees_movingMarkedTorusSum_sub_singleton K.weights y.val
    (movingFastCovarianceSymbol (sourceFastSetup F q)) (K.externalMultiplier q)
    (c / Real.sqrt C.scale) (c * Real.sqrt C.scale) (torusFirstTreesMovingPhysicalOutput site) U
    (fun v => torusFirstTreesPatchInputSign (torusFirstTreesInputPattern v) *
      torusFirstTreesMovingInputActivity A β ξ (hT n) v) (e n) hn

end TiltedIsing.Impl.RG
