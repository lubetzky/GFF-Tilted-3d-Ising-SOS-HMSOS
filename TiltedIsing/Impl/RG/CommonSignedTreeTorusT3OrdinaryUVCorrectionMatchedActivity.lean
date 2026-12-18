-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionMatchedPrimitive
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant
import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # The mixed ordinary tags on one finite primitive section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open scoped FirstSourceGaussianBanach

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- A common primitive window carries all its ordinary tags to the
unphased plane activity. The equality is in the site algebra, so it
also transports products involving different primitives or a repeated tag. -/
theorem physicalT3_matchedPrimitiveLift_map_taggedActivity_of_projection
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {J : Finset (RGTorusEdgeOrbit T)} (X : RGTorusEdgeOrbit T → ℂ)
    (A : Finset (TorusFirstTreesInput T J)) (P : Finset TorusFirstTreesPlanarInput)
    (e : ↥A ≃ ↥P) (tag : TorusFirstTreesInput T J → ι) (label : TorusFirstTreesPlanarInput → ι)
    (htag : ∀ a : A, tag a.val = label (e a).val)
    (hi : ∀ p : P, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.val.support : Set HexVertex))
    (hchart : ∀ p : P, ∀ r, p.val = .inl r →
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset r) : Set HexCoord))
    (hproj : ∀ a : A, a.val.map id Subtype.val = (e a).val.project T (hi (e a)))
    (hsmall : ∀ a : A, (e a).val.isLeft →
      (rgTorusPatternSize (torusFirstTreesInputPattern a.val) : ℝ) < D.cstar * (T.scale : ℝ))
    {n : ℕ} (o : Q[T] → HexCoord) (loc : HexVertex → Fin n)
    (ho : ∀ p : P, ∀ x ∈ p.val.support, o (x.1 : Q[T]) = x.1)
    (t : Option ι → ℂ) :
    ExteriorAlgebra.map (physicalT3MatchedPrimitiveLift y o loc)
      (physicalT3TaggedTorusSiteActivity D β ξ hT cut y X A tag t) =
      ∑ p : P, t (some (label p.val)) •
        vacuumPlanarWindowInput loc (physicalTorusOuterPlanarAmplitude D β ξ T cut X) p.val := by
  unfold physicalT3TaggedTorusSiteActivity
  simp only [map_sum, map_smul]
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rw [htag a]
  exact congrArg (t (some (label (e a).val)) • ·)
    (physicalT3_matchedPrimitiveLift_map_input D β hβ ξ hξ hT cut y hy₀ hy₁ hy₂ X a.val
      (e a).val (hi (e a)) (hchart (e a)) (hproj a) (hsmall a) o loc (ho (e a)))

/-- Restricting the same Gaussian and the same receiving map to the
lifted primitive section amounts to a pullback of the site covariance.
This identity applies to every exterior input on the quotient section. -/
theorem physicalT3_matchedPrimitiveLift_sectionMoment {T : RGTorusShape} {n d : ℕ}
    (y : Fin 3 → ℂ) (o : Q[T] → HexCoord) (loc : HexVertex → Fin n)
    (C : Matrix (Fin n) (Fin n) ℂ) (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (Z : Algebra (Fintype.card Q[T])) :
    let L := physicalT3MatchedPrimitiveLift y o loc
    let s i := o (rgBerezinCoordinateIndex T i)
    let covariance : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ :=
      fun i j => torusFirstTreesWhiteSiteGauge y (s i) *
        C (loc (whiteVertex (s i))) (loc (blackVertex (s j))) *
          torusFirstTreesBlackSiteGauge y (s j)
    finiteVolumeShellMoment covariance LinearMap.id (emit.comp L) Z =
      finiteVolumeShellMoment C LinearMap.id emit (ExteriorAlgebra.map L Z) := by
  intro L s covariance
  let B (i : Fin (Fintype.card Q[T])) (j : Fin n) :=
    if j = loc (whiteVertex (s i)) then torusFirstTreesWhiteSiteGauge y (s i) else 0
  let W (i : Fin (Fintype.card Q[T])) (j : Fin n) :=
    if j = loc (blackVertex (s i)) then torusFirstTreesBlackSiteGauge y (s i) else 0
  have hL : L = firstStepGaussianLinearGeneratorMap B W := rfl
  have hCov : (Matrix.of (fun i j => ∑ a, ∑ b, B i a * C a b * W j b)) = covariance := by
    ext i j
    simp [Matrix.of_apply, B, W, covariance, ite_mul, mul_ite]
  have hMap : (L.prodMap (LinearMap.id (R := ℂ) (M := GeneratorSpace d))).comp
      (LinearMap.id.prod (emit.comp L)) = (LinearMap.id.prod emit).comp L := by
    ext x <;> rfl
  unfold finiteVolumeShellMoment
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← hMap,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, hL,
    externalCovarianceFunctional_colourLinear_naturality C B W LinearMap.id,
    hCov, ExteriorAlgebra.map_id, AlgHom.id_apply]

end TiltedIsing.Impl.RG.Packet3
