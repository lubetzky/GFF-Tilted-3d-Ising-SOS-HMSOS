-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPrimitiveLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldMaskedPrincipalExit

/-! # Primitive mask transport using a common site section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- A common site section gives a colour-preserving delta map for the
original native generators. The white Gaussian rows carry the physical
black-site gauge, and the black Gaussian rows carry the white-site
gauge, as in the native primitive word. -/
theorem physicalT3_uvMaskedPrincipal_log_eq_plane_add_exit_of_section
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (U : Finset (UVNativeFieldEndpoint T)) (e : Fin 2 → CoefficientRgEdge)
    (patch : Finset HexVertex) (keep : TorusFirstTreesPlanarInput → Prop) [DecidablePred keep]
    (site : X[T] → HexCoord)
    (hsite : ∀ p, keep p → ∀ x ∈ p.support, site (↑x.1 : X[T]) = x.1)
    {n m : ℕ} (loc : HexVertex → Fin n) (C : Matrix (Fin n) (Fin n) ℂ)
    (L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m) (k : ℕ) :
    let I := ↥(vacuumPlanarWindowInputs patch)
    let M := ExteriorAlgebra.map (LinearMap.id.prod L)
    let Y (p : I) := vacuumPlanarWindowInput loc
      (vacuumPlanarWindowAmplitude F β ξ (P.K i).weights e 0) p.val
    let log (Z : Algebra n) := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries ((externalCovarianceFunctional C).comp M.toLinearMap) Z) k
    let atSite := site ∘ rgBerezinCoordinateIndex T
    let B (j : Fin (Fintype.card X[T])) (a : Fin n) :=
      if a = loc (whiteVertex (atSite j)) then torusFirstTreesWhiteSiteGauge y (atSite j) else 0
    let W₀ (j : Fin (Fintype.card X[T])) (a : Fin n) :=
      if a = loc (blackVertex (atSite j)) then torusFirstTreesBlackSiteGauge y (atSite j) else 0
    let f := firstStepGaussianLinearGeneratorMap B W₀
    let principal := Matrix.of fun j l =>
      torusFirstTreesWhiteSiteGauge y (atSite j) *
        C (loc (whiteVertex (atSite j))) (loc (blackVertex (atSite l))) *
        torusFirstTreesBlackSiteGauge y (atSite l)
    let exit := -(∑ p ∈ Finset.univ.filter (fun p : Fin k → I => ¬ ∀ v, keep (p v).val),
        ((k.factorial : ℂ)⁻¹) • gaussianCovarianceJointCumulant C (fun v => M (Y (p v))))
    ∀ matchOwner : ↥U ≃ {p : I // keep p.val},
      (∀ p : U, ∃ hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          ((matchOwner p).val.val.support : Set HexVertex),
        p.val.map id Subtype.val = (matchOwner p).val.val.project T hi) →
      (∀ p : U, ∀ Q, (matchOwner p).val.val = .inl Q →
        Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
          (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset Q) : Set HexCoord) ∧
        (rgTorusPatternSize (torusFirstTreesInputPattern p.val) : ℝ) < F.cstar * (T.scale : ℝ)) →
      physicalT3OuterLogOrderAtInputs F β ξ hT (P.cut i) y
        (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) U principal (L.comp f) k =
      log (∑ p : I, Y p) + exit := by
  intro I M Y log atSite B W₀ f principal exit matchOwner hproj hsmall
  have hPrincipal : principal = Matrix.of (fun j l => ∑ a, ∑ b, B j a * C a b * W₀ l b) := by
    ext j l
    have hw (a : Fin n) :
        (∑ b : Fin n, B j a * C a b * W₀ l b) =
        B j a * C a (loc (blackVertex (atSite l))) *
          torusFirstTreesBlackSiteGauge y (atSite l) := by
      simp only [W₀, mul_ite, mul_zero, Fintype.sum_ite_eq']
    simp only [principal, Matrix.of_apply, hw]
    simp only [B, ite_mul, zero_mul, Fintype.sum_ite_eq']
  rw [hPrincipal]
  refine physicalT3_uvMaskedPrincipal_log_eq_plane_add_exit_of_primitiveLift
    F β ξ hT (P.cut i) y U (P.K i).weights e patch keep loc C B W₀ L k matchOwner ?_
  intro q
  let p := (matchOwner q).val.val
  obtain ⟨hi, hq⟩ := hproj q
  have hkeep : keep p := (matchOwner q).property
  refine physicalT3_uvPrimitiveInput_map_eq_planar_on_member
    F β hβ ξ hξ P i hT y hy₀ hy₁ hy₂ e p hi (fun Q h => (hsmall q Q h).1)
    q.val hq ?_ loc f ?_ ?_
  · intro hp
    obtain ⟨Q, hQ⟩ := Sum.isLeft_iff.mp hp
    exact (hsmall q Q hQ).2
  · intro x hx hc
    have hAt : atSite ((rgBerezinCoordinateIndex T).symm (↑x.1 : X[T])) = x.1 := by
      simp only [atSite, Function.comp_apply, Equiv.apply_symm_apply, hsite p hkeep x hx]
    have he : blackVertex x.1 = x := Prod.ext rfl hc.symm
    simp only [f, firstStepGaussianLinearGeneratorMap_white, W₀, hAt, he, ite_smul, zero_smul]
    rw [Fintype.sum_ite_eq']
  · intro x hx hc
    have hAt : atSite ((rgBerezinCoordinateIndex T).symm (↑x.1 : X[T])) = x.1 := by
      simp only [atSite, Function.comp_apply, Equiv.apply_symm_apply, hsite p hkeep x hx]
    have he : whiteVertex x.1 = x := Prod.ext rfl hc.symm
    simp only [f, firstStepGaussianLinearGeneratorMap_black, B, hAt, he, ite_smul, zero_smul]
    rw [Fintype.sum_ite_eq']

end TiltedIsing.Impl.RG.Packet3
