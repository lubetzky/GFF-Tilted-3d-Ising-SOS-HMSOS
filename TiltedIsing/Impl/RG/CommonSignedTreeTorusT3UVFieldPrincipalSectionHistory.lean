-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPrimitiveSection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPrincipalHistoryReadback

/-! # Ordered principal readback against the independent planar section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Test the common-section principal readback at an ordered receiving word.
The native owners and emitting slots carry the original connected history
signs. The independent planar omission retains its minus sign under the
same linear test. -/
theorem physicalT3_uvMaskedPrincipal_word_eq_plane_add_exit_of_section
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
    (L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    {V : Finset Pt} {d : ℕ} (ix : Fin m ≃ JetLeg × V) (word : Fin d → JetLeg × V)
    (slot : Fin (2*m)) (k : ℕ) :
    let I := ↥(vacuumPlanarWindowInputs patch)
    let M := ExteriorAlgebra.map (LinearMap.id.prod L)
    let Y (p : I) := vacuumPlanarWindowInput loc
      (vacuumPlanarWindowAmplitude F β ξ (P.K i).weights e 0) p.val
    let log (Z : Algebra n) := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries ((externalCovarianceFunctional C).comp M.toLinearMap) Z) (k+1)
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
    let exit := -(∑ p ∈ Finset.univ.filter (fun p : Fin (k+1) → I => ¬ ∀ v, keep (p v).val),
        (((k+1).factorial : ℂ)⁻¹) • gaussianCovarianceJointCumulant C (fun v => M (Y (p v))))
    let H := UVNativeFieldHistory T k
    let : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
    let test := (uvFieldSectionCoefficientTest word).comp
      (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))).toLinearMap
    let receive (p : Fin (Fintype.card X[T]) × Fin 2) (u : JetLeg × V) :=
      (L.comp f) (physicalTorusOuterWordVector p) (uvResidualSectionSlot ix u)
    ∀ matchOwner : ↥U ≃ {p : I // keep p.val},
      (∀ p : U, ∃ hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          ((matchOwner p).val.val.support : Set HexVertex),
        p.val.map id Subtype.val = (matchOwner p).val.val.project T hi) →
      (∀ p : U, ∀ Q, (matchOwner p).val.val = .inl Q →
        Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
          (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset Q) : Set HexCoord) ∧
        (rgTorusPatternSize (torusFirstTreesInputPattern p.val) : ℝ) < F.cstar * (T.scale : ℝ)) →
      (∑ h ∈ Finset.univ.filter (fun h : H => ∀ v, h.val.1 v ∈ U),
        ∑ σ : Equiv.Perm (Fin d), (σ.sign : ℂ) *
          uvFieldPrincipalHistoryRow F β ξ hT (P.cut i) y principal receive h (word ∘ σ)) =
      test (log (∑ p : I, Y p)) + test exit := by
  intro I M Y log atSite B W₀ f principal exit H hFintype test receive matchOwner hproj hsmall
  let : Fintype H := hFintype
  have hPlane := physicalT3_uvMaskedPrincipal_log_eq_plane_add_exit_of_section
    F β hβ ξ hξ P i hT y hy₀ hy₁ hy₂ U e patch keep site hsite loc C L (k+1)
    matchOwner hproj hsmall
  have hWord := physicalT3_uvMaskedPrincipal_word_eq_historyRows
    F β ξ hT (P.cut i) y U ix principal (L.comp f) slot k word
  exact hWord.symm.trans ((congrArg test hPlane).trans (map_add test _ _))

end TiltedIsing.Impl.RG.Packet3
