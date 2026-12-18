-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterLiftedAmplitude
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterSignedImages
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredJetTransport
import TiltedIsing.Impl.RG.FirstTreesRoleSupport
import Mathlib.Tactic

/-! # Principal outer contractions in the lifted planar gauge -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory Grassmann Lozenge Transfer

/-- Unphased scalar of the lifted paired endpoint, with the same
ordering sign and the pulled-back source at its original edges. -/
@[expose] noncomputable def physicalTorusOuterPlanarAmplitude
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (T : RGTorusShape) (cut : TorusFirstStepCutoff)
    (A : RGTorusEdgeOrbit T → ℂ) (p : TorusFirstTreesPlanarInput) : ℂ :=
  (-1 : ℂ) ^ p.edges.card *
    (p.bareCoefficient D β ξ *
      (∏ e ∈ p.edges, rgPlanarBerezinEdgeCoefficient cut.cutoff.weights (fun _ => 1) e) *
      physicalTorusOuterLiftedSourceFactor T A p)

/-- The balanced role assignment distributes the product of all slot
gauges exactly once to the selected fast rows, fast columns and
external slots. Coincident sites still give separate factors. -/
theorem outerOccurrenceGauge_prod_eq_roleBlocks
    {N : ℕ} (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (g : Fin N → ℂ) :
    (∏ j, g j) =
      ((∏ i, g (firstTreeRoleBlackSlot role h i)) *
        ∏ i, g (firstTreeRoleWhiteSlot role h i)) *
      ∏ i, g (firstTreeRoleExternalSlot role h i) := by
  let a := firstTreeBalancedRoleEnum role h
  rw [← a.prod_comp g, Fin.prod_univ_add, Fin.prod_univ_add]
  rfl

/-- Removing the local gauges from the principal covariance leaves the
signed planar contraction at the same BBF history. The input amplitude
is converted by the finite common-bulk identity, and the gauges of the
uncontracted slots are paid by the outgoing entries. The grouped minor
is unchanged as a cofactor integral. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalTorusOuterBBF_principal_eq_planar_of_liftedGauges
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (cut : TorusFirstStepCutoff) {y : Fin 3 → ℂ}
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (S : LastModeMovingCoordinates T y)
    {J : Finset (RGTorusEdgeOrbit T)} (A : RGTorusEdgeOrbit T → ℂ)
    {k q n : ℕ} (p : Fin k → TorusFirstTreesPlanarInput)
    (i : Fin k → TorusFirstTreesInput T J)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (hp : ∀ v P, p v = .inl P →
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord))
    (hq : ∀ v, (i v).map id Subtype.val = (p v).project T (hi v))
    (hsmall : ∀ v, (p v).isLeft → (rgTorusPatternSize (torusFirstTreesInputPattern (i v)) : ℝ) <
      D.cstar * (T.scale : ℝ))
    (tree : Finset (ForestPair (Fin k))) (b w : Fin q → Fin k)
    (h : ContractionHistory q tree.toList.length) (sign : ℂ)
    (left right : Fin q → HexCoord)
    (extGauge ext : Fin n → ℂ)
    (hg : (∏ v, ∏ e ∈ (p v).edges, torusFirstTreesBlackSiteGauge y e.1.1 *
        torusFirstTreesWhiteSiteGauge y e.2.1) =
      ((∏ a, torusFirstTreesWhiteSiteGauge y (left a)) *
        ∏ a, torusFirstTreesBlackSiteGauge y (right a)) * ∏ j, extGauge j) :
    let C₀ : Matrix (Fin q) (Fin q) ℂ := fun a d => physicalTorusOuterFastImage S (left a) (right d) 0
    let R := torusFirstStepModeCoordinates
    let C : Matrix (Fin q) (Fin q) ℂ := fun a d =>
      dressedSourceFastSpatialMatrixElement S.family S.member (R (left a) - R (right d))
    outerBBFProduct tree b w h sign
      (Fin.append (fun v => physicalTorusOuterAmplitude D β ξ hT cut y A (i v))
        (fun l => extGauge l * ext l)) C₀ =
    outerBBFProduct tree b w h sign
      (Fin.append (physicalTorusOuterPlanarAmplitude D β ξ T cut A ∘ p) ext) C := by
  intro C₀ R C
  let u (a : Fin q) := torusFirstTreesWhiteSiteGauge y (left a)
  let v (a : Fin q) := torusFirstTreesBlackSiteGauge y (right a)
  have hC : C₀ = fun a d => u a * v d * C a d := by
    funext a d
    simp only [C₀, physicalTorusOuterFastImage, ZeroMemClass.coe_zero, AddChar.map_zero_eq_one,
      add_zero, one_mul, u, v, C, R]
  have hgauged := sourceShellHistoryValue_row_column tree b w h C u v
  rw [← hC] at hgauged
  change contractionCovarianceProduct C₀ h * outerResidualIntegral tree b w h C₀ =
    ((∏ a, u a) * ∏ d, v d) *
      (contractionCovarianceProduct C h * outerResidualIntegral tree b w h C) at hgauged
  have he (l : Fin k) := physicalTorusOuterAmplitude_mul_liftedGauges D β hβ ξ hξ hT
    cut y hy₀ hy₁ hy₂ A (p l) (hi l) (hp l) (i l) (hq l) (hsmall l)
  have hprod := Finset.prod_congr (s₁ := (Finset.univ : Finset (Fin k))) rfl (fun l _ => he l)
  rw [Finset.prod_mul_distrib, hg] at hprod
  change (∏ l, physicalTorusOuterAmplitude D β ξ hT cut y A (i l)) *
      (((∏ a, u a) * ∏ d, v d) * ∏ j, extGauge j) =
    ∏ l, physicalTorusOuterPlanarAmplitude D β ξ T cut A (p l) at hprod
  simp only [outerBBFProduct, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Finset.prod_mul_distrib, Function.comp_apply]
  -- Group the full covariance product and the forest integral before cancelling the gauges.
  calc
    _ = (sign * ((∏ l, physicalTorusOuterAmplitude D β ξ hT cut y A (i l)) *
        ((∏ j, extGauge j) * ∏ j, ext j))) *
        (contractionCovarianceProduct C₀ h * outerResidualIntegral tree b w h C₀) := by ring
    _ = _ := by
      rw [hgauged, ← hprod]
      ring

end TiltedIsing.Impl.RG.Packet3

