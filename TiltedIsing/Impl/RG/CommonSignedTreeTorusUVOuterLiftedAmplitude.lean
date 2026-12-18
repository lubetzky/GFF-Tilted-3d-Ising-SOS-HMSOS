-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterAllocations
public import TiltedIsing.Impl.RG.TorusFirstTreesCommonIndexLimit
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingPlanarMark
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingGauge
import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
import TiltedIsing.Impl.RG.TorusFirstTreesLiftComparison
import Mathlib.Tactic

/-! # Signed sourced amplitudes on an embedded outer lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

/-- The planar source factor obtained by pulling a quotient source back
to every original edge of the lifted input. A free input is still an
exponential increment at its own edge. -/
@[expose] noncomputable def physicalTorusOuterLiftedSourceFactor (T : RGTorusShape)
    (A : RGTorusEdgeOrbit T → ℂ) : TorusFirstTreesPlanarInput → ℂ
  | .inl P => rgPlanarPatternSourceMultiplier P (A ∘ rgPlanarEdgeOrbit T)
  | .inr e => Complex.exp (A (rgPlanarEdgeOrbit T e.val)) - 1

/-- The scalar and paired-edge gauges of a compatible projected input
give the signed planar amplitude at the same source. The interaction
branch uses the finite common-bulk equality at the specified lift.
Both branches retain the sign for reversing the fields in each pair.
See the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalTorusOuterAmplitude_mul_liftedGauges
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy₀ : y 0 = 1)
    (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {J : Finset (RGTorusEdgeOrbit T)} (A : RGTorusEdgeOrbit T → ℂ)
    (p : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (hp : ∀ P, p = .inl P →
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord))
    (q : TorusFirstTreesInput T J) (hq : q.map id Subtype.val = p.project T hi)
    (hsmall : p.isLeft → (rgTorusPatternSize (torusFirstTreesInputPattern q) : ℝ) <
      D.cstar * (T.scale : ℝ)) :
    physicalTorusOuterAmplitude D β ξ hT cut y A q *
        (∏ e ∈ p.edges, torusFirstTreesBlackSiteGauge y e.1.1 *
          torusFirstTreesWhiteSiteGauge y e.2.1) =
      (-1 : ℂ) ^ p.edges.card *
        (p.bareCoefficient D β ξ *
          (∏ e ∈ p.edges, rgPlanarBerezinEdgeCoefficient cut.cutoff.weights (fun _ => 1) e) *
          physicalTorusOuterLiftedSourceFactor T A p) := by
  cases p with
  | inl P =>
    cases q with
    | inr e => cases hq
    | inl R =>
      change Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset P : Set HexVertex) at hi
      have hR : R = torusFirstTrees_projectPlanarPattern T P hi := Sum.inl.inj hq
      subst R
      have hc := torusFirstTrees_projectedCoefficient_of_liftChart D T hT β hβ ξ hξ P
        hi (hp P rfl) (hsmall rfl)
      have hs := torusFirstTrees_projectedPattern_sourceMultiplier T P hi A
        (A ∘ rgPlanarEdgeOrbit T) (fun _ _ => rfl)
      have hg := torusFirstTrees_movingPlanarPattern_product_mul_siteGauges T
        cut.cutoff.weights y hy₀ hy₁ hy₂ P
      rw [Finset.prod_mul_distrib] at hg
      simp only [physicalTorusOuterAmplitude, torusFirstTreesInputPattern, torusFirstTreesPatchInputSign,
        torusFirstTreesInputBaseScalar, torusFirstTreesInputSourceFactor, rgTorusLabelledCoefficient,
        TorusFirstTreesPlanarInput.edges, TorusFirstTreesPlanarInput.bareCoefficient,
        physicalTorusOuterLiftedSourceFactor, Sum.elim_inl, hc, hs,
        torusFirstStep_projectPlanarPattern_size, rgPlanarPatternEdges_card]
      rw [torusFirstStep_projectPlanarPattern_edges,
        Finset.prod_image (torusFirstStep_planarEdgeOrbit_injOn T P hi)]
      rw [← hg]
      ring
  | inr e =>
    cases q with
    | inl P => cases hq
    | inr f =>
      have hf : f.val = rgPlanarEdgeOrbit T e.val := Sum.inr.inj hq
      let a := TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge e
      have he : torusFirstStepSourceEdge a = e.val :=
        TorusFirstTreesPlanarSourceEdge.toFirstSourceEdge_projects e
      have hg := torusFirstTrees_movingEdgeCoefficient_mul_siteGauges T
        cut.cutoff.weights y hy₀ hy₁ hy₂ a.1 a.2
      change rgBerezinEdgeCoefficient T cut.cutoff.weights y
        (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge a)) *
        (torusFirstTreesBlackSiteGauge y (torusFirstStepSourceEdge a).1.1 *
          torusFirstTreesWhiteSiteGauge y (torusFirstStepSourceEdge a).2.1) =
        rgPlanarBerezinEdgeCoefficient cut.cutoff.weights (fun _ => 1)
          (torusFirstStepSourceEdge a) at hg
      rw [he] at hg
      simp only [physicalTorusOuterAmplitude, torusFirstTreesInputPattern, torusFirstTreesPatchInputSign,
        torusFirstTreesInputBaseScalar, torusFirstTreesInputSourceFactor,
        TorusFirstTreesPlanarInput.edges, TorusFirstTreesPlanarInput.bareCoefficient,
        physicalTorusOuterLiftedSourceFactor, Sum.elim_inr, Finset.prod_singleton,
        Finset.card_singleton, pow_one, one_mul, hf]
      rw [show rgTorusPatternSize (torusFirstTreesFreeSourcePattern (rgPlanarEdgeOrbit T e.val)) = 1 by
        simp [rgTorusPatternSize, torusFirstTreesFreeSourcePattern]]
      rw [pow_one, ← hg]
      ring

end TiltedIsing.Impl.RG.Packet3

