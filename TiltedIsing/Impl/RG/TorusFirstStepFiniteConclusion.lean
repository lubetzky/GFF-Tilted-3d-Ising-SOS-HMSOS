-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepActualBerezinLog
public import TiltedIsing.Impl.RG.TorusFirstTreesUnrootedSeries
import Mathlib.Tactic

/-! # Absolute estimates and the first-integration identity at finite volume -/

@[expose] public section
open Classical Filter
open scoped Topology ENNReal NNReal

namespace TiltedIsing.Impl.RG
open Lozenge Grassmann Dimers
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The finite-volume clauses of the torus first step. The two slow-mode
identities use the original insertion and the same connected logarithm
as the spatial bounds. The scalar Taylor mass controls the actual
scalar at every source value in the polydisc (Theorem 5.15 [`thm:torus-first-step`]). -/
def TorusFirstStepFiniteConclusion
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy : y 0 = 1) (c a ρ : ℝ)
    (M δ : ℝ≥0∞) {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) : Prop :=
  let w := cut.cutoff.weights
  let base (p : TorusFirstTreesInput T F) :=
    torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
      torusFirstTreesInputBaseScalar D β ξ hT w y p
  let N := Nat.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let k := Fintype.card (TorusFirstTreesSlowModeIndex T cut.cutoff y)
  let rB := c / Real.sqrt cut.cutoff.d.1
  let rW := c * Real.sqrt cut.cutoff.d.1
  let χ := torusFirstStepConvolutionCutoff T cut.cutoff y
  let μ := torusFirstStepConvolutionSymbol T cut.cutoff y
  (∀ root, torusFirstTreesActualKernelTaylorMass cut y c a ρ out base root ≤
    M * (δ + ENNReal.ofReal ρ) ∧
    torusFirstTreesActualMarkedTaylorMass cut y c a ρ out base root ≤
    M * (δ + ENNReal.ofReal ρ)) ∧
  torusFirstTreesActualConstantTaylorMass cut y c ρ out base ≤
    M * (δ * N + ENNReal.ofReal ρ * F.card) ∧
  (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
    (∑' m : RGTorusEdgeOrbit T →₀ ℕ, ∑ U : Finset (Fin (2*d)), ENNReal.ofReal
      (torusFirstTreesSourceCoefficient i.2 m * ρ^(m.sum (fun _ j => j)) *
        ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out i.2 base U‖)) /
      ((i.1+1).factorial : ℝ≥0∞)) ≠ ⊤ ∧
  (∀ i, μ i = 0 →
    ∃ j : FirstStepConvolutionSlow χ, j.val = i ∧ χ i = 1 ∧
      firstStepConvolutionSlowKernel μ χ (Fintype.equivFin (FirstStepConvolutionSlow χ) j)
        (Fintype.equivFin (FirstStepConvolutionSlow χ) j) = 0) ∧
  ∀ source : RGTorusEdgeOrbit T → ℂ, (∀ e ∉ F, source e = 0) → (∀ e, ‖source e‖ ≤ ρ) →
    let X (p : TorusFirstTreesInput T F) := torusFirstTreesPhysicalSiteInput cut y rB rW out
      (torusFirstTreesInputPattern p) (base p * torusFirstTreesInputSourceFactor source p)
    let C := torusFirstTreesPhysicalSiteCovariance T cut.cutoff y
    let f := firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ p, X p)
    let W := ∑' j, firstSourceOrdinaryLogCoefficient f j
    let C₀ := (monomialBasis d).coord ∅ W
    let V := W - C₀ • 1
    let S := torusFirstStepSpatialOutputToRetained cut y rB rW out
    let Y := ExteriorAlgebra.map (torusFirstTreesActualConvolutionFieldLift cut.cutoff y)
      (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
        (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y source)))
    let Q := bilinearExp k (torusFirstTreesActualSlowModeKernel cut.cutoff y)
    firstStepGaussianConvolutionPartial n k (torusFirstTreesActualFastModeCovariance cut.cutoff y)
      Y = NormedSpace.exp ((C₀ • 1 + ExteriorAlgebra.map S V) : Algebra k) ∧
    rgBerezin D β hβ ξ hξ T hT w y hy source =
      ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ * firstStepConvolutionNormalization μ χ) *
        berezin k (NormedSpace.exp ((C₀ • 1 + ExteriorAlgebra.map S V) : Algebra k) * Q) ∧
    (monomialBasis d).coord ∅ V = 0 ∧
    ENNReal.ofReal ‖C₀‖ ≤ M * (δ * N + ENNReal.ofReal ρ * F.card) ∧
    ∀ U : Finset (Fin (2*d)),
      let term (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) :=
        torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base source U /
          ((i.1+1).factorial : ℂ)
      Summable (fun i => ‖term i‖) ∧ (monomialBasis d).coord U W = ∑' i, term i

set_option backward.isDefEq.respectTransparency false in
/-- The proved rooted and constant estimates yield the first integration
identity and all finite-volume bounds on the same source polydisc. -/
theorem torusFirstStep_finiteConclusion_of_nodeEstimates
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (c a ρ : ℝ) (hc : 0 < c) (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hsep : 6*cut.cutoff.d.1 <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (M δ : ℝ≥0∞) (hM : M ≠ ⊤) (hδ : δ ≠ ⊤)
    (F : Finset (RGTorusEdgeOrbit T)) {d : ℕ}
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hbound : let raw := torusFirstTreesInputBaseScalar (F := F) D β ξ hT cut.cutoff.weights y
      (∀ root, torusFirstTreesActualMarkedTaylorMass cut y c a ρ out raw root ≤
        M * (δ + ENNReal.ofReal ρ) ∧
        torusFirstTreesActualMarkedTaylorMass cut y c a ρ out raw root ≠ ⊤) ∧
      torusFirstTreesActualConstantTaylorMass cut y c ρ out raw ≤
        M * (δ * Nat.card (HexCoord ⧸ rgPeriodLattice T.basis) + ENNReal.ofReal ρ * F.card)) :
    TorusFirstStepFiniteConclusion D β hβ ξ hξ hT cut y hy c a ρ M δ (F := F) out := by
  unfold TorusFirstStepFiniteConclusion
  dsimp only
  let raw := torusFirstTreesInputBaseScalar (F := F) D β ξ hT cut.cutoff.weights y
  let base (p : TorusFirstTreesInput T F) :=
    torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) * raw p
  let cap := M * (δ * Nat.card (HexCoord ⧸ rgPeriodLattice T.basis) + ENNReal.ofReal ρ * F.card)
  have hb : cap ≠ ⊤ := by dsimp [cap]; finiteness
  have hkernel root := torusFirstTrees_kernelTaylorMass_le_marked cut y c a ρ out raw root
  have hconstant : torusFirstTreesActualConstantTaylorMass cut y c ρ out base ≤ cap := by
    simpa only [base,raw,cap,torusFirstTreesActualConstantTaylorMass,
      torusFirstTrees_patchInputSign_coordinate_norm] using hbound.2
  have hfinite := torusFirstTrees_actualTaylorMass_ne_top_of_rooted cut y c a ρ out raw ha hρ
    (ne_top_of_le_ne_top hb hbound.2)
    (fun root => ne_top_of_le_ne_top (hbound.1 root).2 (hkernel root))
  have hfinite' : (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
      (∑' m : RGTorusEdgeOrbit T →₀ ℕ, ∑ U : Finset (Fin (2*d)), ENNReal.ofReal
        (torusFirstTreesSourceCoefficient i.2 m * ρ^(m.sum (fun _ j => j)) *
          ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out i.2 base U‖)) /
        ((i.1+1).factorial : ℝ≥0∞)) ≠ ⊤ := by
    simpa only [base,raw,torusFirstTrees_patchInputSign_coordinate_norm] using hfinite
  refine ⟨?_,hconstant,hfinite',?_,?_⟩
  · intro root
    have hb := And.intro ((hkernel root).trans (hbound.1 root).1) (hbound.1 root).1
    simpa only [base,raw,torusFirstTreesActualKernelTaylorMass,torusFirstTreesActualMarkedTaylorMass,
      torusFirstTrees_patchInputSign_coordinate_norm] using hb
  · exact torusFirstStep_singularTwist_slowCoefficient_at_zero T cut.cutoff y hy hy₁ hy₂
  · intro source hsupport hsource
    have hnorm := torusFirstStep_actualNormalizedFastLog_of_absoluteTaylor D β ξ hT cut y c ρ
      hc.ne' hρ out hsep F source hsupport hsource hfinite'
    have hfull := torusFirstStep_rgBerezin_log_of_absoluteTaylor D β hβ ξ hξ hT cut y hy hy₁ hy₂
      c ρ hc.ne' hρ out hsep F source hsupport hsource hfinite'
    have hlog := torusFirstStep_spatialExpLog_of_absoluteTaylor cut y c ρ hρ out base source
      hsource hfinite'
    refine ⟨hnorm.1,hfull.1,hfull.2,?_,hlog.2.2⟩
    obtain ⟨hs,heq⟩ := hlog.2.2 ∅
    rw [heq]
    refine (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)).trans ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs]
    refine le_trans ?_ hconstant
    unfold torusFirstTreesActualConstantTaylorMass
    rw [torusFirstTrees_constantTaylorMass_eq cut y c ρ hρ out base]
    apply ENNReal.tsum_le_tsum
    intro i
    simp only [norm_div,Complex.norm_natCast]
    gcongr
    exact torusFirstTrees_actualSiteTupleCoefficient_norm_le_saturated cut y c ρ hρ out
      i.2 base source hsource ∅

end TiltedIsing.Impl.RG
