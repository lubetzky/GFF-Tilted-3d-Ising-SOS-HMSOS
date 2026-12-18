-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarAmplitude
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumNativeImages
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredJetTransport
import Mathlib.Tactic

/-! # Principal vacuum contractions on the allocated planar fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

/-- At either absorbed covariance, a principal regular vacuum contraction
is the allocated planar contraction on the very same ordered history.
The gauges are distributed over the whole tree and the grouped residual
minor before they are absorbed into the planar endpoint amplitudes.
The scalar factor can include both factorials of the allocated row.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumAllocatedPrincipal_eq_planar_of_incidence
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) {y : Fin 3 → ℂ}
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData) (j : Fin 2)
    {J : Finset (RGTorusEdgeOrbit T)} {E : Finset CoefficientRgEdge}
    {k q : ℕ} (P : Fin k → TorusFirstTreesPlanarInput) (p : Fin k → TorusFirstTreesInput T J)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hchart : ∀ v Q, P v = .inl Q → Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset Q) : Set HexCoord))
    (hq : ∀ v, (p v).map id Subtype.val = (P v).project T (hi v))
    (hsmall : ∀ v, (P v).isLeft → (rgTorusPatternSize (torusFirstTreesInputPattern (p v)) : ℝ) <
      D.cstar * (T.scale : ℝ))
    (vs : Fin k → List (E × CoefficientRgEdge))
    (hf : ∀ v, ∀ e ∈ vs v,
      rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.1.val) ∈ torusFirstTreesInputSourceEdges (p v) ↔
        torusFirstStepSourceEdge e.2 ∈ (P v).edges)
    (tree : Finset (ForestPair (Fin k))) (b w : Fin q → Fin k)
    (h : ContractionHistory q tree.toList.length) (sign : ℂ) (left right : Fin q → HexCoord)
    (hg : (∏ v, ∏ e ∈ (P v).edges, torusFirstTreesBlackSiteGauge y e.1.1 *
        torusFirstTreesWhiteSiteGauge y e.2.1) =
      (∏ a, torusFirstTreesWhiteSiteGauge y (left a)) *
        ∏ d, torusFirstTreesBlackSiteGauge y (right d)) :
    let C₀ : Matrix (Fin q) (Fin q) ℂ := fun a d => physicalVacuumNativeSiteImage S O j (left a) (right d) 0
    let R := torusFirstStepModeCoordinates
    let C : Matrix (Fin q) (Fin q) ℂ := fun a d =>
      physicalVacuumNativeLatticeRow S.family S.member O j (R (left a) - R (right d))
    let amp (v : Fin k) := sourceDirectionalDerivative ((vs v).map (fun e => Pi.single e.1 1))
      (fun X : CoefficientRgFiniteSource E => physicalTorusOuterAmplitude D β ξ hT cut y
        (torusFirstStepProjectSources T E X) (p v)) 0
    let planar v := vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights (P v) ((vs v).map Prod.snd)
    outerBBFProduct tree b w h sign amp C₀ = outerBBFProduct tree b w h sign planar C := by
  intro C₀ R C amp planar
  let u (a : Fin q) := torusFirstTreesWhiteSiteGauge y (left a)
  let v (a : Fin q) := torusFirstTreesBlackSiteGauge y (right a)
  have hC : C₀ = fun a d => u a * v d * C a d := by
    funext a d
    simp only [C₀, physicalVacuumNativeSiteImage, ZeroMemClass.coe_zero, AddChar.map_zero_eq_one,
      add_zero, one_mul, u, v, C, R]
  have hgauged := sourceShellHistoryValue_row_column tree b w h C u v
  rw [← hC] at hgauged
  change contractionCovarianceProduct C₀ h * outerResidualIntegral tree b w h C₀ =
    ((∏ a, u a) * ∏ d, v d) *
      (contractionCovarianceProduct C h * outerResidualIntegral tree b w h C) at hgauged
  have hprod : (∏ l, amp l) * ((∏ a, u a) * ∏ d, v d) = ∏ l, planar l := by
    rw [← hg, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ =>
      physicalTorusOuterAmplitude_directional_mul_siteGauges_of_incidence D β hβ ξ hξ hT cut y
        hy₀ hy₁ hy₂ (p l) (P l) (hi l) (hchart l) (hq l) (hsmall l) (vs l) (hf l)
  unfold outerBBFProduct
  calc
    _ = sign * (∏ l, amp l) *
        (contractionCovarianceProduct C₀ h * outerResidualIntegral tree b w h C₀) := by ring
    _ = _ := by
      rw [hgauged, ← hprod]
      ring

end TiltedIsing.Impl.RG.Packet3

